"use strict";

// DCG オンライン対戦用 軽量 WebSocket 中継・マッチングサーバー（外部npm依存なし・単一ファイル）
// 責務：部屋コード管理・ランダムマッチング（ランク／フリー）・メッセージ中継・勝敗合意検証・再接続猶予のみ。
// ゲームロジックは一切持たず、ホスト権威型（片方のクライアントが GameEngine を実行）を維持する。

const http = require("http");
const crypto = require("crypto");

// ============================================================================
// 環境変数設定
// ============================================================================
const PORT = parseInt(process.env.PORT || "8080", 10);
const HOST = process.env.HOST || "0.0.0.0";
const RECONNECT_GRACE_SEC = Math.max(1, parseInt(process.env.RECONNECT_GRACE_SEC || "30", 10));
const IDLE_TIMEOUT_SEC = Math.max(5, parseInt(process.env.IDLE_TIMEOUT_SEC || "60", 10));
const IDLE_WARNING_REMAINING_SEC = Math.max(1, parseInt(process.env.IDLE_WARNING_REMAINING_SEC || "30", 10));
const TURN_LIMIT_SEC = Math.max(10, parseInt(process.env.TURN_LIMIT_SEC || "180", 10));
const ROOM_IDLE_TIMEOUT_SEC = Math.max(30, parseInt(process.env.ROOM_IDLE_TIMEOUT_SEC || "600", 10));
const HEARTBEAT_TIMEOUT_SEC = Math.max(10, parseInt(process.env.HEARTBEAT_TIMEOUT_SEC || "35", 10));
const ALLOW_SELF_MATCH = process.env.ALLOW_SELF_MATCH === "1";

const PROTOCOL_VERSION = 1;
const MAX_FRAME_BYTES = 2 * 1024 * 1024; // 2 MB（StateSync JSON 転送用）
const MAX_MSGS_PER_SEC = 80;
const WS_GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11";
const ROOM_CODE_ALPHABET = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"; // 0/O/1/I を除外
const ROOM_CODE_LEN = 6;

// ============================================================================
// 最小限・完全準拠 RFC 6455 WebSocket 実装（外部パッケージ不要）
// ============================================================================
class SimpleWebSocket {
  constructor(socket, remoteAddress) {
    this.id = crypto.randomBytes(8).toString("hex");
    this.socket = socket;
    this.remoteAddress = remoteAddress || "";
    this.open = true;
    this.rxBuffer = Buffer.alloc(0);
    this.fragOpcode = 0;
    this.fragChunks = [];
    this.fragTotalLen = 0;
    this.lastActivityAt = Date.now();
    this.rateWindowSec = 0;
    this.rateCount = 0;

    // プレイヤー・所属状態
    this.playerId = "";
    this.playerName = "デュエリスト";
    this.rating = 1000;
    this.tier = 0;
    this.deckName = "";
    this.roomCode = "";
    this.role = ""; // "host" | "guest"
    this.queueEntry = null;

    this.onMessage = null;
    this.onClose = null;

    socket.setNoDelay(true);
    socket.on("data", (chunk) => this._handleData(chunk));
    socket.on("error", () => this._emitClose("socket_error"));
    socket.on("close", () => this._emitClose("socket_close"));
  }

  sendEnvelope(type, payloadObj) {
    if (!this.open) return false;
    const payloadStr =
      typeof payloadObj === "string"
        ? payloadObj
        : JSON.stringify(payloadObj || {});
    const envelope = JSON.stringify({ type, payload: payloadStr });
    return this.sendText(envelope);
  }

  sendText(text) {
    if (!this.open) return false;
    const data = Buffer.from(text, "utf8");
    if (data.length > MAX_FRAME_BYTES) return false;
    return this._writeFrame(0x1, data);
  }

  sendPong(payloadBuf) {
    if (!this.open) return false;
    const data = payloadBuf && payloadBuf.length <= 125 ? payloadBuf : Buffer.alloc(0);
    return this._writeFrame(0xa, data);
  }

  close(code = 1000, reason = "") {
    if (!this.open) return;
    const reasonBuf = Buffer.from(String(reason).slice(0, 100), "utf8");
    const body = Buffer.alloc(2 + reasonBuf.length);
    body.writeUInt16BE(code, 0);
    reasonBuf.copy(body, 2);
    this._writeFrame(0x8, body);
    this.open = false;
    try {
      this.socket.end();
    } catch (_) {}
    this._emitClose("server_close");
  }

  _writeFrame(opcode, payloadBuf) {
    if (!this.open || this.socket.destroyed) return false;
    const len = payloadBuf.length;
    let header;
    if (len < 126) {
      header = Buffer.alloc(2);
      header[0] = 0x80 | (opcode & 0x0f);
      header[1] = len;
    } else if (len <= 0xffff) {
      header = Buffer.alloc(4);
      header[0] = 0x80 | (opcode & 0x0f);
      header[1] = 126;
      header.writeUInt16BE(len, 2);
    } else {
      header = Buffer.alloc(10);
      header[0] = 0x80 | (opcode & 0x0f);
      header[1] = 127;
      header.writeUInt32BE(0, 2);
      header.writeUInt32BE(len >>> 0, 6);
    }
    try {
      this.socket.write(Buffer.concat([header, payloadBuf]));
      return true;
    } catch (_) {
      this._emitClose("write_error");
      return false;
    }
  }

  _handleData(chunk) {
    if (!this.open) return;
    this.lastActivityAt = Date.now();
    this.rxBuffer =
      this.rxBuffer.length === 0 ? chunk : Buffer.concat([this.rxBuffer, chunk]);

    // 過大バッファ保護
    if (this.rxBuffer.length > MAX_FRAME_BYTES + 4096) {
      this.close(1009, "Message too big");
      return;
    }

    while (this.open && this.rxBuffer.length >= 2) {
      const b0 = this.rxBuffer[0];
      const b1 = this.rxBuffer[1];
      const fin = (b0 & 0x80) !== 0;
      const opcode = b0 & 0x0f;
      const masked = (b1 & 0x80) !== 0;
      let payloadLen = b1 & 0x7f;
      let offset = 2;

      if (payloadLen === 126) {
        if (this.rxBuffer.length < 4) return;
        payloadLen = this.rxBuffer.readUInt16BE(2);
        offset = 4;
      } else if (payloadLen === 127) {
        if (this.rxBuffer.length < 10) return;
        const hi = this.rxBuffer.readUInt32BE(2);
        const lo = this.rxBuffer.readUInt32BE(6);
        if (hi > 0 || lo > MAX_FRAME_BYTES) {
          this.close(1009, "Frame too large");
          return;
        }
        payloadLen = lo;
        offset = 10;
      }

      if (payloadLen > MAX_FRAME_BYTES) {
        this.close(1009, "Frame too large");
        return;
      }

      const maskBytes = masked ? 4 : 0;
      const frameLen = offset + maskBytes + payloadLen;
      if (this.rxBuffer.length < frameLen) return;

      let payload;
      if (masked) {
        const mask = this.rxBuffer.subarray(offset, offset + 4);
        payload = Buffer.allocUnsafe(payloadLen);
        const dataStart = offset + 4;
        for (let i = 0; i < payloadLen; i++) {
          payload[i] = this.rxBuffer[dataStart + i] ^ mask[i & 3];
        }
      } else {
        payload = Buffer.from(
          this.rxBuffer.subarray(offset, offset + payloadLen)
        );
      }

      this.rxBuffer =
        frameLen === this.rxBuffer.length
          ? Buffer.alloc(0)
          : this.rxBuffer.subarray(frameLen);

      // 制御フレーム処理
      if (opcode === 0x8) {
        this.close(1000, "peer_close");
        return;
      }
      if (opcode === 0x9) {
        this.sendPong(payload);
        continue;
      }
      if (opcode === 0xa) {
        continue;
      }

      // データフレーム（単一 or 分割再結合）
      if (opcode === 0x1 || opcode === 0x2) {
        if (fin) {
          this._deliverCompletePayload(opcode, payload);
        } else {
          this.fragOpcode = opcode;
          this.fragChunks = [payload];
          this.fragTotalLen = payload.length;
        }
      } else if (opcode === 0x0) {
        if (!this.fragOpcode) {
          this.close(1002, "Unexpected continuation");
          return;
        }
        this.fragTotalLen += payload.length;
        if (this.fragTotalLen > MAX_FRAME_BYTES) {
          this.close(1009, "Fragmented message too large");
          return;
        }
        this.fragChunks.push(payload);
        if (fin) {
          const full = Buffer.concat(this.fragChunks, this.fragTotalLen);
          const op = this.fragOpcode;
          this.fragOpcode = 0;
          this.fragChunks = [];
          this.fragTotalLen = 0;
          this._deliverCompletePayload(op, full);
        }
      }
    }
  }

  _deliverCompletePayload(opcode, payloadBuf) {
    if (opcode !== 0x1) return; // JSON テキストフレームのみ受付
    const sec = Math.floor(Date.now() / 1000);
    if (sec !== this.rateWindowSec) {
      this.rateWindowSec = sec;
      this.rateCount = 0;
    }
    this.rateCount++;
    if (this.rateCount > MAX_MSGS_PER_SEC) {
      this.sendEnvelope("Error", {
        code: "RATE_LIMIT",
        message: "短時間に大量のメッセージが送信されたため制限されました。",
      });
      return;
    }
    if (this.onMessage) {
      this.onMessage(payloadBuf.toString("utf8"));
    }
  }

  _emitClose(reason) {
    if (this._closeEmitted) return;
    this._closeEmitted = true;
    this.open = false;
    if (this.onClose) this.onClose(reason);
  }
}

// ============================================================================
// リレー・部屋管理・マッチング状態
// ============================================================================
const startedAt = Date.now();
const clients = new Map(); // id -> SimpleWebSocket
const rooms = new Map(); // roomCode -> Room
const rankedQueue = []; // QueueEntry[]
const freeQueue = []; // QueueEntry[]

function generateRoomCode() {
  for (let attempt = 0; attempt < 50; attempt++) {
    let code = "";
    const bytes = crypto.randomBytes(ROOM_CODE_LEN);
    for (let i = 0; i < ROOM_CODE_LEN; i++) {
      code += ROOM_CODE_ALPHABET[bytes[i] % ROOM_CODE_ALPHABET.length];
    }
    if (!rooms.has(code)) return code;
  }
  return crypto.randomBytes(4).toString("hex").toUpperCase();
}

function generateToken() {
  return crypto.randomBytes(16).toString("hex");
}

function computeRankedBand(elapsedSec) {
  if (elapsedSec < 10) return 100;
  if (elapsedSec < 20) return 200;
  if (elapsedSec < 35) return 350;
  if (elapsedSec < 50) return 550;
  return 9999; // 50秒以上待機で全レート帯とマッチ許可
}

function sanitizeName(name, fallback) {
  const s = String(name || "").trim().slice(0, 24);
  return s || fallback;
}

function sanitizeInt(v, fallback) {
  const n = parseInt(v, 10);
  return Number.isFinite(n) ? n : fallback;
}

function getTierFromRating(rating) {
  if (rating >= 2000) return 5;
  if (rating >= 1700) return 4;
  if (rating >= 1450) return 3;
  if (rating >= 1250) return 2;
  if (rating >= 1100) return 1;
  return 0;
}

function sendError(ws, code, message) {
  ws.sendEnvelope("Error", { code: code || "ERROR", message: message || "エラーが発生しました。" });
}

function removeFromQueues(ws, notifyCancel = false) {
  if (!ws || !ws.queueEntry) return;
  const entry = ws.queueEntry;
  ws.queueEntry = null;
  const arr = entry.queueType === "ranked" ? rankedQueue : freeQueue;
  const idx = arr.indexOf(entry);
  if (idx >= 0) arr.splice(idx, 1);
  if (notifyCancel && ws.open) {
    ws.sendEnvelope("QueueCancelled", { queueType: entry.queueType });
  }
}

function createRoomSlot(ws, playerIdx, playerId, playerName, rating, tier, deckName) {
  return {
    ws,
    playerIdx,
    role: playerIdx === 0 ? "host" : "guest",
    playerId: playerId || ws.id,
    playerName: sanitizeName(playerName, playerIdx === 0 ? "ホスト" : "ゲスト"),
    rating: sanitizeInt(rating, 1000),
    tier: sanitizeInt(tier, getTierFromRating(sanitizeInt(rating, 1000))),
    deckName: String(deckName || "").slice(0, 32),
    reconnectToken: generateToken(),
    connected: true,
    graceTimer: null,
    resultReport: null,
  };
}

function destroyRoom(roomCode) {
  const room = rooms.get(roomCode);
  if (!room) return;
  rooms.delete(roomCode);
  for (const slot of [room.host, room.guest]) {
    if (!slot) continue;
    if (slot.graceTimer) {
      clearTimeout(slot.graceTimer);
      slot.graceTimer = null;
    }
    if (slot.ws && slot.ws.roomCode === roomCode) {
      slot.ws.roomCode = "";
      slot.ws.role = "";
    }
  }
}

function notifyMatchFound(room) {
  const h = room.host;
  const g = room.guest;
  if (!h || !g) return;

  room.status = "matched";
  room.lastActivityAt = Date.now();

  if (h.ws && h.ws.open) {
    h.ws.sendEnvelope("MatchFound", {
      roomCode: room.code,
      matchId: room.matchId,
      role: "host",
      assignedPlayer: 0,
      isRanked: room.isRanked,
      matchType: room.matchType,
      firstChoice: room.firstChoice,
      reconnectToken: h.reconnectToken,
      opponentName: g.playerName,
      opponentRating: g.rating,
      opponentTier: g.tier,
      opponentDeckName: g.deckName,
    });
  }

  if (g.ws && g.ws.open) {
    g.ws.sendEnvelope("MatchFound", {
      roomCode: room.code,
      matchId: room.matchId,
      role: "guest",
      assignedPlayer: 1,
      isRanked: room.isRanked,
      matchType: room.matchType,
      firstChoice: room.firstChoice,
      reconnectToken: g.reconnectToken,
      opponentName: h.playerName,
      opponentRating: h.rating,
      opponentTier: h.tier,
      opponentDeckName: h.deckName,
    });
  }
}

function detachClientFromRoom(ws, explicitLeave, leaveReason) {
  if (!ws || !ws.roomCode) return;
  const code = ws.roomCode;
  const room = rooms.get(code);
  ws.roomCode = "";
  ws.role = "";
  if (!room) return;

  const isHost = room.host && room.host.ws === ws;
  const isGuest = room.guest && room.guest.ws === ws;
  if (!isHost && !isGuest) return;

  const mySlot = isHost ? room.host : room.guest;
  const peerSlot = isHost ? room.guest : room.host;
  mySlot.ws = null;
  mySlot.connected = false;

  // 相手がまだいない待機部屋なら即破棄
  if (room.status === "waiting" || !peerSlot) {
    destroyRoom(code);
    return;
  }

  // すでに勝敗合意済みなら静かに終了通知のみ
  if (room.resultConfirmed) {
    if (peerSlot.ws && peerSlot.ws.open) {
      peerSlot.ws.sendEnvelope("PeerLeft", {
        roomCode: code,
        isForfeit: false,
        reason: leaveReason || "相手が退出しました。",
      });
    }
    if (!peerSlot.connected) destroyRoom(code);
    return;
  }

  // 明示的な退出（キャンセル／降参後の退室など）なら猶予なしで即通知
  if (explicitLeave) {
    if (peerSlot.ws && peerSlot.ws.open) {
      peerSlot.ws.sendEnvelope("PeerLeft", {
        roomCode: code,
        isForfeit: true,
        winner: peerSlot.playerIdx,
        reason: leaveReason || "相手が対戦から退出しました。",
      });
    }
    destroyRoom(code);
    return;
  }

  // 相手も同時に切断していれば即破棄
  if (!peerSlot.connected) {
    destroyRoom(code);
    return;
  }

  // すでに相手側が勝敗報告を送っていた場合（試合終了直後のクライアント切断対策）：短時間で確定
  if (peerSlot.resultReport && !mySlot.resultReport) {
    if (mySlot.graceTimer) clearTimeout(mySlot.graceTimer);
    mySlot.graceTimer = setTimeout(() => {
      if (!rooms.has(code) || room.resultConfirmed || mySlot.connected) return;
      room.resultConfirmed = true;
      if (peerSlot.ws && peerSlot.ws.open) {
        peerSlot.ws.sendEnvelope("MatchResultConfirmed", {
          roomCode: code,
          agreed: true,
          winner: peerSlot.resultReport.winner,
          isDraw: peerSlot.resultReport.isDraw,
          winReason: peerSlot.resultReport.winReason || "決着",
          byForfeit: false,
          reason: "相手が結果送信前に切断したため、記録済みの結果で確定しました。",
        });
      }
      destroyRoom(code);
    }, Math.min(3000, RECONNECT_GRACE_SEC * 1000));
    return;
  }

  // 対戦中の予期せぬ切断 → 再接続猶予期間を開始
  if (peerSlot.ws && peerSlot.ws.open) {
    peerSlot.ws.sendEnvelope("PeerDisconnectedTemp", {
      roomCode: code,
      graceSeconds: RECONNECT_GRACE_SEC,
      message: `相手の通信が不安定です。再接続を待っています（最大${RECONNECT_GRACE_SEC}秒）…`,
    });
  }

  if (mySlot.graceTimer) clearTimeout(mySlot.graceTimer);
  mySlot.graceTimer = setTimeout(() => {
    if (!rooms.has(code) || mySlot.connected || room.resultConfirmed) return;
    room.resultConfirmed = true;
    if (peerSlot.ws && peerSlot.ws.open) {
      peerSlot.ws.sendEnvelope("PeerForfeited", {
        roomCode: code,
        winner: peerSlot.playerIdx,
        isRanked: room.isRanked,
        reason: `相手が切断し${RECONNECT_GRACE_SEC}秒以内に再接続できなかったため、不戦勝となります。`,
      });
    }
    destroyRoom(code);
  }, RECONNECT_GRACE_SEC * 1000);
}

// ============================================================================
// クライアントメッセージ処理
// ============================================================================
function handleClientMessage(ws, rawText) {
  let env;
  try {
    env = JSON.parse(rawText);
  } catch (_) {
    sendError(ws, "BAD_JSON", "メッセージ形式が不正です。");
    return;
  }
  if (!env || typeof env.type !== "string") {
    sendError(ws, "BAD_ENVELOPE", "エンベロープ形式が不正です。");
    return;
  }

  let data = {};
  if (typeof env.payload === "string" && env.payload.length > 0) {
    try {
      data = JSON.parse(env.payload);
    } catch (_) {
      data = {};
    }
  } else if (env.payload && typeof env.payload === "object") {
    data = env.payload;
  }

  switch (env.type) {
    case "Ping": {
      ws.sendEnvelope("Pong", {
        timestampMs: data.timestampMs || 0,
        serverTimeMs: Date.now(),
      });
      break;
    }

    case "Register": {
      if (data.protocolVersion && data.protocolVersion !== PROTOCOL_VERSION) {
        sendError(
          ws,
          "PROTOCOL_MISMATCH",
          `クライアントのプロトコルバージョン（v${data.protocolVersion}）がサーバー（v${PROTOCOL_VERSION}）と一致しません。`
        );
        return;
      }
      ws.playerId = String(data.playerId || ws.id).slice(0, 48);
      ws.playerName = sanitizeName(data.playerName, "デュエリスト");
      ws.rating = sanitizeInt(data.rating, 1000);
      ws.tier = sanitizeInt(data.tier, getTierFromRating(ws.rating));
      ws.sendEnvelope("Registered", {
        clientId: ws.id,
        protocolVersion: PROTOCOL_VERSION,
        reconnectGraceSec: RECONNECT_GRACE_SEC,
        onlinePlayers: clients.size,
      });
      break;
    }

    case "CreateRoom": {
      removeFromQueues(ws, false);
      if (ws.roomCode) detachClientFromRoom(ws, true, "新しい部屋を作成しました。");

      ws.playerId = String(data.playerId || ws.playerId || ws.id).slice(0, 48);
      ws.playerName = sanitizeName(data.playerName || ws.playerName, "ホスト");
      ws.rating = sanitizeInt(data.rating, ws.rating);
      ws.tier = sanitizeInt(data.tier, getTierFromRating(ws.rating));
      ws.deckName = String(data.deckName || "").slice(0, 32);

      const code = generateRoomCode();
      const firstChoice = Math.min(2, Math.max(0, sanitizeInt(data.firstChoice, 2)));
      const hostSlot = createRoomSlot(ws, 0, ws.playerId, ws.playerName, ws.rating, ws.tier, ws.deckName);

      const room = {
        code,
        matchId: crypto.randomBytes(8).toString("hex"),
        matchType: "room",
        isRanked: false, // 部屋コード対戦は談合防止のため常にレート変動なし
        firstChoice,
        status: "waiting",
        createdAt: Date.now(),
        lastActivityAt: Date.now(),
        host: hostSlot,
        guest: null,
        resultConfirmed: false,
        awaitingPlayer: -1,
        awaitingSince: 0,
        idleWarned: false,
        turnPlayer: -1,
        turnNumber: -1,
        turnStartedAt: 0,
        turnTimeoutSent: false,
      };
      rooms.set(code, room);
      ws.roomCode = code;
      ws.role = "host";

      ws.sendEnvelope("RoomCreated", {
        roomCode: code,
        matchId: room.matchId,
        reconnectToken: hostSlot.reconnectToken,
        expiresInSec: ROOM_IDLE_TIMEOUT_SEC,
      });
      break;
    }

    case "JoinRoom": {
      removeFromQueues(ws, false);
      if (ws.roomCode) detachClientFromRoom(ws, true, "別の部屋へ移動しました。");

      const code = String(data.roomCode || "").trim().toUpperCase();
      if (!code) {
        sendError(ws, "INVALID_CODE", "部屋コードを入力してください。");
        return;
      }
      const room = rooms.get(code);
      if (!room) {
        sendError(ws, "ROOM_NOT_FOUND", `部屋コード「${code}」が見つかりません。コードを確認してください。`);
        return;
      }
      if (room.status !== "waiting" || room.guest) {
        sendError(ws, "ROOM_FULL", `部屋「${code}」は満員または対戦中です。`);
        return;
      }
      if (room.host && room.host.ws === ws) {
        sendError(ws, "SELF_JOIN", "自分が作成した部屋には参加できません。");
        return;
      }

      ws.playerId = String(data.playerId || ws.playerId || ws.id).slice(0, 48);
      ws.playerName = sanitizeName(data.playerName || ws.playerName, "ゲスト");
      ws.rating = sanitizeInt(data.rating, ws.rating);
      ws.tier = sanitizeInt(data.tier, getTierFromRating(ws.rating));
      ws.deckName = String(data.deckName || "").slice(0, 32);

      room.guest = createRoomSlot(ws, 1, ws.playerId, ws.playerName, ws.rating, ws.tier, ws.deckName);
      ws.roomCode = code;
      ws.role = "guest";

      notifyMatchFound(room);
      break;
    }

    case "JoinQueue": {
      if (ws.roomCode) detachClientFromRoom(ws, true, "マッチング待機へ移行しました。");
      removeFromQueues(ws, false);

      const queueType = data.queueType === "ranked" ? "ranked" : "free";
      ws.playerId = String(data.playerId || ws.playerId || ws.id).slice(0, 48);
      ws.playerName = sanitizeName(data.playerName || ws.playerName, "デュエリスト");
      ws.rating = sanitizeInt(data.rating, ws.rating);
      ws.tier = sanitizeInt(data.tier, getTierFromRating(ws.rating));
      ws.deckName = String(data.deckName || "").slice(0, 32);

      const entry = {
        ws,
        queueType,
        playerId: ws.playerId,
        playerName: ws.playerName,
        rating: ws.rating,
        tier: ws.tier,
        deckName: ws.deckName,
        joinedAt: Date.now(),
        lastStatusSentAt: Date.now(),
      };
      ws.queueEntry = entry;
      const arr = queueType === "ranked" ? rankedQueue : freeQueue;
      arr.push(entry);

      ws.sendEnvelope("QueueStatus", {
        queueType,
        elapsedSec: 0,
        currentBand: queueType === "ranked" ? computeRankedBand(0) : 9999,
        queuedCount: arr.length,
      });

      // 即時マッチング判定を試行
      runMatchmakingTick();
      break;
    }

    case "LeaveQueue": {
      removeFromQueues(ws, true);
      break;
    }

    case "LeaveRoom": {
      detachClientFromRoom(ws, true, String(data.reason || "退出しました。"));
      break;
    }

    case "Relay": {
      const code = ws.roomCode || String(data.roomCode || "").trim().toUpperCase();
      const room = rooms.get(code);
      if (!room) {
        sendError(ws, "ROOM_NOT_FOUND", "接続先の部屋が終了しています。");
        return;
      }
      const isHost = room.host && room.host.ws === ws;
      const isGuest = room.guest && room.guest.ws === ws;
      if (!isHost && !isGuest) {
        sendError(ws, "NOT_IN_ROOM", "この部屋の参加者ではありません。");
        return;
      }
      room.lastActivityAt = Date.now();
      const peerSlot = isHost ? room.guest : room.host;
      if (!peerSlot || !peerSlot.connected || !peerSlot.ws || !peerSlot.ws.open) {
        // 相手が一時切断中なら再接続待ち（エラーで即死させない）
        return;
      }
      peerSlot.ws.sendEnvelope("Relayed", {
        roomCode: code,
        fromRole: isHost ? "host" : "guest",
        fromPlayerIdx: isHost ? 0 : 1,
        innerType: String(data.innerType || ""),
        innerPayload: typeof data.innerPayload === "string"
          ? data.innerPayload
          : JSON.stringify(data.innerPayload || {}),
      });
      break;
    }

    case "MatchActivity": {
      const code = ws.roomCode || String(data.roomCode || "").trim().toUpperCase();
      const room = rooms.get(code);
      if (!room || room.resultConfirmed || room.status !== "matched") return;
      const isHost = room.host && room.host.ws === ws;
      const isGuest = room.guest && room.guest.ws === ws;
      if (!isHost && !isGuest) return;
      const senderIdx = isHost ? 0 : 1;
      const now = Date.now();
      room.lastActivityAt = now;
      if (isHost) {
        const turnPlayer = sanitizeInt(data.turnPlayer, -2);
        const turnNumber = sanitizeInt(data.turnNumber, -1);
        if ((turnPlayer === 0 || turnPlayer === 1)
          && (turnPlayer !== room.turnPlayer || (turnNumber >= 0 && turnNumber !== room.turnNumber))) {
          room.turnPlayer = turnPlayer;
          room.turnNumber = turnNumber;
          room.turnStartedAt = now;
          room.turnTimeoutSent = false;
        }
        const awaiting = sanitizeInt(data.awaitingPlayer, -2);
        if (awaiting === -1 || awaiting === 0 || awaiting === 1) {
          if (awaiting !== room.awaitingPlayer) {
            room.awaitingPlayer = awaiting;
            room.awaitingSince = now;
            room.idleWarned = false;
          }
        }
      }
      const actionBy = sanitizeInt(data.actionBy, -1);
      if (actionBy === senderIdx && room.awaitingPlayer === senderIdx) {
        room.awaitingSince = now;
        room.idleWarned = false;
      }
      break;
    }

    case "MatchResultReport": {
      const code = ws.roomCode || String(data.roomCode || "").trim().toUpperCase();
      const room = rooms.get(code);
      if (!room || room.resultConfirmed) return;

      const isHost = room.host && room.host.ws === ws;
      const isGuest = room.guest && room.guest.ws === ws;
      if (!isHost && !isGuest) return;

      const mySlot = isHost ? room.host : room.guest;
      const peerSlot = isHost ? room.guest : room.host;
      mySlot.resultReport = {
        winner: sanitizeInt(data.winner, -1),
        isDraw: Boolean(data.isDraw),
        winReason: String(data.winReason || "").slice(0, 120),
      };

      if (peerSlot && peerSlot.resultReport) {
        room.resultConfirmed = true;
        const agreed =
          mySlot.resultReport.winner === peerSlot.resultReport.winner &&
          mySlot.resultReport.isDraw === peerSlot.resultReport.isDraw;

        const payload = agreed
          ? {
              roomCode: code,
              agreed: true,
              winner: room.host.resultReport.winner,
              isDraw: room.host.resultReport.isDraw,
              winReason: room.host.resultReport.winReason || peerSlot.resultReport.winReason,
              byForfeit: false,
              reason: "両者の対戦結果が一致し、確定しました。",
            }
          : {
              roomCode: code,
              agreed: false,
              winner: -1,
              isDraw: false,
              winReason: "",
              byForfeit: false,
              reason: "両クライアントの勝敗結果が一致しませんでした（チート対策によりレート変動は無効となります）。",
            };

        if (room.host && room.host.ws && room.host.ws.open) {
          room.host.ws.sendEnvelope("MatchResultConfirmed", payload);
        }
        if (room.guest && room.guest.ws && room.guest.ws.open) {
          room.guest.ws.sendEnvelope("MatchResultConfirmed", payload);
        }
      }
      break;
    }

    case "ResumeSession": {
      const code = String(data.roomCode || "").trim().toUpperCase();
      const token = String(data.reconnectToken || "").trim();
      const room = rooms.get(code);
      if (!room || !token) {
        sendError(ws, "RESUME_FAILED", "再接続先の対戦セッションはすでに終了しています。");
        return;
      }

      let targetSlot = null;
      let peerSlot = null;
      if (room.host && room.host.reconnectToken === token) {
        targetSlot = room.host;
        peerSlot = room.guest;
      } else if (room.guest && room.guest.reconnectToken === token) {
        targetSlot = room.guest;
        peerSlot = room.host;
      }

      if (!targetSlot) {
        sendError(ws, "RESUME_INVALID_TOKEN", "再接続トークンが無効です。");
        return;
      }

      if (targetSlot.graceTimer) {
        clearTimeout(targetSlot.graceTimer);
        targetSlot.graceTimer = null;
      }
      if (targetSlot.ws && targetSlot.ws !== ws && targetSlot.ws.open) {
        targetSlot.ws.roomCode = "";
        targetSlot.ws.close(1000, "replaced_by_reconnect");
      }

      targetSlot.ws = ws;
      targetSlot.connected = true;
      ws.roomCode = code;
      ws.role = targetSlot.role;
      ws.playerId = targetSlot.playerId;
      ws.playerName = targetSlot.playerName;
      ws.rating = targetSlot.rating;
      ws.tier = targetSlot.tier;
      room.lastActivityAt = Date.now();

      const resumedPayload = {
        roomCode: code,
        resumedRole: targetSlot.role,
        message: "再接続が完了しました。対戦を再開します。",
      };
      ws.sendEnvelope("SessionResumed", resumedPayload);
      if (peerSlot && peerSlot.connected && peerSlot.ws && peerSlot.ws.open) {
        peerSlot.ws.sendEnvelope("SessionResumed", resumedPayload);
      }
      break;
    }

    default:
      sendError(ws, "UNKNOWN_TYPE", `未対応のメッセージ種別です: ${env.type}`);
      break;
  }
}

// ============================================================================
// 定期マッチング＆ハウスキーピング（1秒間隔）
// ============================================================================
function canPairEntries(a, b) {
  if (!a || !b || !a.ws || !b.ws) return false;
  if (!a.ws.open || !b.ws.open) return false;
  if (a.ws === b.ws) return false;
  if (!ALLOW_SELF_MATCH && a.playerId && b.playerId && a.playerId === b.playerId) return false;
  return true;
}

function createMatchedRoom(entryHost, entryGuest, queueType) {
  removeFromQueues(entryHost.ws, false);
  removeFromQueues(entryGuest.ws, false);

  const code = generateRoomCode();
  const hostSlot = createRoomSlot(
    entryHost.ws,
    0,
    entryHost.playerId,
    entryHost.playerName,
    entryHost.rating,
    entryHost.tier,
    entryHost.deckName
  );
  const guestSlot = createRoomSlot(
    entryGuest.ws,
    1,
    entryGuest.playerId,
    entryGuest.playerName,
    entryGuest.rating,
    entryGuest.tier,
    entryGuest.deckName
  );

  const room = {
    code,
    matchId: crypto.randomBytes(8).toString("hex"),
    matchType: queueType,
    isRanked: queueType === "ranked",
    firstChoice: 2, // ランダムマッチングは先攻後攻ランダム
    status: "matched",
    createdAt: Date.now(),
    lastActivityAt: Date.now(),
    host: hostSlot,
    guest: guestSlot,
    resultConfirmed: false,
    awaitingPlayer: -1,
    awaitingSince: 0,
    idleWarned: false,
    turnPlayer: -1,
    turnNumber: -1,
    turnStartedAt: 0,
    turnTimeoutSent: false,
  };
  rooms.set(code, room);
  entryHost.ws.roomCode = code;
  entryHost.ws.role = "host";
  entryGuest.ws.roomCode = code;
  entryGuest.ws.role = "guest";

  notifyMatchFound(room);
}

function runMatchmakingTick() {
  const now = Date.now();

  // 切断済みエントリを除去
  for (const q of [rankedQueue, freeQueue]) {
    for (let i = q.length - 1; i >= 0; i--) {
      if (!q[i].ws || !q[i].ws.open) {
        if (q[i].ws) q[i].ws.queueEntry = null;
        q.splice(i, 1);
      }
    }
  }

  // 1) ランクマッチキュー：待機時間で広がるレート帯（±100 → ±200 → ±350 → ±550 → 無制限）
  let matchedAny = true;
  while (matchedAny && rankedQueue.length >= 2) {
    matchedAny = false;
    let bestPair = null;
    let bestDiff = Infinity;

    for (let i = 0; i < rankedQueue.length; i++) {
      const a = rankedQueue[i];
      const bandA = computeRankedBand((now - a.joinedAt) / 1000);
      for (let j = i + 1; j < rankedQueue.length; j++) {
        const b = rankedQueue[j];
        if (!canPairEntries(a, b)) continue;
        const bandB = computeRankedBand((now - b.joinedAt) / 1000);
        const allowedBand = Math.max(bandA, bandB);
        const diff = Math.abs(a.rating - b.rating);
        if (diff <= allowedBand && diff < bestDiff) {
          bestDiff = diff;
          bestPair = [a, b];
        }
      }
    }

    if (bestPair) {
      createMatchedRoom(bestPair[0], bestPair[1], "ranked");
      matchedAny = true;
    }
  }

  // 2) フリー対戦キュー：レート制限なしで先着順マッチ
  matchedAny = true;
  while (matchedAny && freeQueue.length >= 2) {
    matchedAny = false;
    for (let i = 0; i < freeQueue.length; i++) {
      for (let j = i + 1; j < freeQueue.length; j++) {
        if (canPairEntries(freeQueue[i], freeQueue[j])) {
          createMatchedRoom(freeQueue[i], freeQueue[j], "free");
          matchedAny = true;
          break;
        }
      }
      if (matchedAny) break;
    }
  }

  // 待機中プレイヤーへ経過時間・検索幅を定期通知（2秒ごと）
  for (const q of [rankedQueue, freeQueue]) {
    for (const entry of q) {
      if (now - entry.lastStatusSentAt >= 2000) {
        entry.lastStatusSentAt = now;
        const elapsedSec = Math.floor((now - entry.joinedAt) / 1000);
        entry.ws.sendEnvelope("QueueStatus", {
          queueType: entry.queueType,
          elapsedSec,
          currentBand: entry.queueType === "ranked" ? computeRankedBand(elapsedSec) : 9999,
          queuedCount: q.length,
        });
      }
    }
  }
}

function runMatchTimerTick() {
  const now = Date.now();
  for (const [code, room] of rooms) {
    if (room.status !== "matched" || room.resultConfirmed) continue;
    // 無操作タイムアウト（操作待ちプレイヤーが IDLE_TIMEOUT_SEC 操作しなければ敗北）
    if ((room.awaitingPlayer === 0 || room.awaitingPlayer === 1) && room.awaitingSince > 0) {
      const idleSlot = room.awaitingPlayer === 0 ? room.host : room.guest;
      const peerSlot = room.awaitingPlayer === 0 ? room.guest : room.host;
      // 切断中は再接続猶予側で処理する
      if (idleSlot && idleSlot.connected) {
        const elapsedSec = (now - room.awaitingSince) / 1000;
        const remainingSec = Math.ceil(IDLE_TIMEOUT_SEC - elapsedSec);
        if (!room.idleWarned && remainingSec <= IDLE_WARNING_REMAINING_SEC && remainingSec > 0) {
          room.idleWarned = true;
          if (idleSlot.ws && idleSlot.ws.open) {
            idleSlot.ws.sendEnvelope("IdleWarning", {
              roomCode: code,
              player: room.awaitingPlayer,
              remainingSec,
              message: `一定時間操作がないため敗北になります（残り${remainingSec}秒）`,
            });
          }
        }
        if (elapsedSec >= IDLE_TIMEOUT_SEC) {
          room.resultConfirmed = true;
          const payload = {
            roomCode: code,
            winner: peerSlot ? peerSlot.playerIdx : 1 - room.awaitingPlayer,
            loser: room.awaitingPlayer,
            isRanked: room.isRanked,
            reason: `${IDLE_TIMEOUT_SEC}秒間操作がなかったため敗北しました。`,
          };
          for (const slot of [room.host, room.guest]) {
            if (slot && slot.ws && slot.ws.open) slot.ws.sendEnvelope("MatchTimeout", payload);
          }
          destroyRoom(code);
          continue;
        }
      }
    }
    // ターン時間制限（超過したらホストへ自動ターン終了を指示）
    if ((room.turnPlayer === 0 || room.turnPlayer === 1) && room.turnStartedAt > 0 && !room.turnTimeoutSent) {
      if ((now - room.turnStartedAt) / 1000 >= TURN_LIMIT_SEC) {
        room.turnTimeoutSent = true;
        const payload = {
          roomCode: code,
          turnPlayer: room.turnPlayer,
          turnNumber: room.turnNumber,
          reason: `1ターンが${TURN_LIMIT_SEC}秒を超えたため、自動でターン終了します。`,
        };
        for (const slot of [room.host, room.guest]) {
          if (slot && slot.ws && slot.ws.open) slot.ws.sendEnvelope("TurnTimeout", payload);
        }
      }
    }
  }
}

function runHousekeepingTick() {
  const now = Date.now();
  // 無応答ソケットの切断検知
  for (const [, ws] of clients) {
    if (now - ws.lastActivityAt > HEARTBEAT_TIMEOUT_SEC * 1000) {
      ws.close(1001, "heartbeat_timeout");
    }
  }
  // 放置部屋のクリーンアップ
  for (const [code, room] of rooms) {
    if (now - room.lastActivityAt > ROOM_IDLE_TIMEOUT_SEC * 1000) {
      if (room.host && room.host.ws && room.host.ws.open) {
        room.host.ws.sendEnvelope("Error", {
          code: "ROOM_EXPIRED",
          message: "一定時間操作がなかったため部屋が閉じられました。",
        });
      }
      destroyRoom(code);
    }
  }
}

// ============================================================================
// HTTP + WebSocket サーバー起動
// ============================================================================
const server = http.createServer((req, res) => {
  res.setHeader("Access-Control-Allow-Origin", "*");
  res.setHeader("Content-Type", "application/json; charset=utf-8");

  if (req.url === "/health" || req.url === "/") {
    res.writeHead(200);
    res.end(
      JSON.stringify({
        service: "dcg-relay-server",
        status: "ok",
        protocolVersion: PROTOCOL_VERSION,
        uptimeSec: Math.floor((Date.now() - startedAt) / 1000),
        connectedClients: clients.size,
        activeRooms: rooms.size,
        rankedQueue: rankedQueue.length,
        freeQueue: freeQueue.length,
      })
    );
    return;
  }

  res.writeHead(404);
  res.end(JSON.stringify({ error: "not_found" }));
});

server.on("upgrade", (req, socket) => {
  const upgrade = String(req.headers.upgrade || "").toLowerCase();
  const key = req.headers["sec-websocket-key"];
  if (upgrade !== "websocket" || !key) {
    socket.write("HTTP/1.1 400 Bad Request\r\n\r\n");
    socket.destroy();
    return;
  }

  const accept = crypto
    .createHash("sha1")
    .update(key + WS_GUID)
    .digest("base64");

  socket.write(
    "HTTP/1.1 101 Switching Protocols\r\n" +
      "Upgrade: websocket\r\n" +
      "Connection: Upgrade\r\n" +
      `Sec-WebSocket-Accept: ${accept}\r\n` +
      "\r\n"
  );

  const ws = new SimpleWebSocket(socket, req.socket.remoteAddress);
  clients.set(ws.id, ws);

  ws.onMessage = (text) => handleClientMessage(ws, text);
  ws.onClose = () => {
    clients.delete(ws.id);
    removeFromQueues(ws, false);
    detachClientFromRoom(ws, false, "");
  };
});

const mmTimer = setInterval(runMatchmakingTick, 1000);
const hkTimer = setInterval(runHousekeepingTick, 10000);
const matchTimer = setInterval(runMatchTimerTick, 1000);

server.listen(PORT, HOST, () => {
  console.log(
    `[DCG Relay] listening on ws://${HOST}:${PORT} (health: http://${HOST}:${PORT}/health, grace=${RECONNECT_GRACE_SEC}s, idle=${IDLE_TIMEOUT_SEC}s, turnLimit=${TURN_LIMIT_SEC}s, selfMatch=${ALLOW_SELF_MATCH})`
  );
});

process.on("SIGTERM", () => {
  clearInterval(mmTimer);
  clearInterval(hkTimer);
  clearInterval(matchTimer);
  for (const [, ws] of clients) ws.close(1001, "server_shutdown");
  server.close(() => process.exit(0));
});
