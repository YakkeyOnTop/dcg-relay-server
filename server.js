"use strict";

// DCG オンライン対戦用 軽量 WebSocket 中継・マッチングサーバー（外部npm依存なし・単一ファイル）
// 責務：部屋コード管理・ランダムマッチング（ランク／フリー）・メッセージ中継・勝敗合意検証・再接続猶予のみ。
// ゲームロジックは一切持たず、ホスト権威型（片方のクライアントが GameEngine を実行）を維持する。

const http = require("http");
const crypto = require("crypto");

// ============================================================================
// 環境変数設定
// ============================================================================
function envInt(name, fallback, min) {
  const n = parseInt(process.env[name] || "", 10);
  return Number.isFinite(n) ? Math.max(min, n) : fallback;
}
const PORT = envInt("PORT", 8080, 1);
const HOST = process.env.HOST || "0.0.0.0";
const RECONNECT_GRACE_SEC = envInt("RECONNECT_GRACE_SEC", 30, 1);
const IDLE_TIMEOUT_SEC = envInt("IDLE_TIMEOUT_SEC", 60, 5);
const IDLE_WARNING_REMAINING_SEC = envInt("IDLE_WARNING_REMAINING_SEC", 10, 1);
const TURN_LIMIT_SEC = envInt("TURN_LIMIT_SEC", 180, 10);
const ROOM_IDLE_TIMEOUT_SEC = envInt("ROOM_IDLE_TIMEOUT_SEC", 600, 30);
const HEARTBEAT_TIMEOUT_SEC = envInt("HEARTBEAT_TIMEOUT_SEC", 35, 10);
const ALLOW_SELF_MATCH = process.env.ALLOW_SELF_MATCH === "1";
// 未適用ランク結果をSupabaseへ永続化するための任意設定（未設定なら中継サーバーのメモリ保持のみ）。
// RELAY_SHARED_SECRET は Edge Function 側の同名シークレットと一致させること。
const SUPABASE_FUNCTIONS_URL = String(process.env.SUPABASE_FUNCTIONS_URL || "").replace(/\/+$/, "");
const RELAY_SHARED_SECRET = String(process.env.RELAY_SHARED_SECRET || "");
const PENDING_RANK_TTL_MS = envInt("PENDING_RANK_TTL_SEC", 7 * 24 * 3600, 60) * 1000;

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
      // エラー通知自体で増幅しないよう、超過した最初の1件だけ通知する
      if (this.rateCount === MAX_MSGS_PER_SEC + 1) this.sendEnvelope("Error", {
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
// 未適用ランク結果: playerId -> Map(matchId -> result)
// 切断した敗者がタブを閉じても、次回 Register 時に渡してレートへ反映させるための記録。
// クライアントが適用後に AckPendingRankResults を送ると削除される（適用済みIDはクライアント側にも保存され二重適用を防ぐ）。
const pendingRankResults = new Map();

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
    disconnectedAt: 0,
    graceExpired: false,
    resultReport: null,
    ready: false, // ルーム部屋での準備完了（ルームマッチのみ）
  };
}

// ルーム部屋の制限時間設定。0 = 無制限。それ以外は範囲内に丸める。
function sanitizeTimerSec(v, fallback, min, max) {
  const n = parseInt(v, 10);
  if (!Number.isFinite(n)) return fallback;
  if (n === 0) return 0;
  return Math.min(max, Math.max(min, n));
}

function roomPlayerPayload(slot) {
  if (!slot) return null;
  return {
    playerName: slot.playerName,
    rating: slot.rating,
    tier: slot.tier,
    deckName: slot.deckName,
    ready: Boolean(slot.ready),
    connected: Boolean(slot.connected),
  };
}

// ルーム部屋の現在状態を両者へ送る（設定・準備完了・相手の入退室を同期する）。
// yourReconnectToken は受信者本人の分だけ入れる。
function broadcastRoomState(room) {
  if (!room) return;
  for (const slot of [room.host, room.guest]) {
    if (!slot || !slot.connected || !slot.ws || !slot.ws.open) continue;
    slot.ws.sendEnvelope("RoomState", {
      roomCode: room.code,
      status: room.status, // "waiting" | "lobby" | "matched"
      matchType: room.matchType,
      firstChoice: room.firstChoice,
      idleTimeoutSec: room.idleTimeoutSec,
      turnLimitSec: room.turnLimitSec,
      yourRole: slot.role,
      yourReconnectToken: slot.reconnectToken,
      host: roomPlayerPayload(room.host),
      guest: roomPlayerPayload(room.guest),
    });
  }
}

// 対戦終了後にルーム部屋へ戻すための初期化（準備完了・勝敗報告・時計をリセット）。
function resetRoomToLobby(room) {
  room.status = room.guest ? "lobby" : "waiting";
  room.matchId = crypto.randomBytes(8).toString("hex"); // 次の対戦用に採番し直す
  room.resultConfirmed = false;
  room.awaitingPlayer = -1;
  room.awaitingSince = 0;
  room.idleWarned = false;
  room.turnPlayer = -1;
  room.turnNumber = -1;
  room.turnStartedAt = 0;
  room.turnTimeoutSent = false;
  room.clockPaused = false;
  room.lastActivityAt = Date.now();
  for (const slot of [room.host, room.guest]) {
    if (!slot) continue;
    slot.ready = false;
    slot.resultReport = null;
  }
}

// ルームマッチの決着後処理。両者いれば部屋に戻し、ゲストだけ欠けたらホストは参加待ちへ。
// ホストが欠けた／ランク・フリー対戦は従来通り部屋を破棄する。
function finishMatchToLobbyOrDestroy(room, code) {
  if (!room || room.matchType !== "room") {
    destroyRoom(code);
    return;
  }
  const host = room.host;
  const guest = room.guest;
  if (host && host.connected && guest && guest.connected) {
    resetRoomToLobby(room);
    broadcastRoomState(room);
    return;
  }
  if (host && host.connected && (!guest || !guest.connected)) {
    if (guest && guest.graceTimer) clearTimeout(guest.graceTimer);
    room.guest = null;
    resetRoomToLobby(room);
    broadcastRoomState(room);
    return;
  }
  if (guest && guest.connected && guest.ws && guest.ws.open) {
    guest.ws.sendEnvelope("PeerLeft", {
      roomCode: code,
      isForfeit: false,
      reason: "ホストが部屋を閉じました。",
    });
  }
  destroyRoom(code);
}

function destroyRoom(roomCode) {
  const room = rooms.get(roomCode);
  if (!room) return;
  rooms.delete(roomCode);
  if (room.resultConfirmTimer) {
    clearTimeout(room.resultConfirmTimer);
    room.resultConfirmTimer = null;
  }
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


function recordPendingRankResults(room, winnerIdx, isDraw, reason, bothLose = false) {
  if (!room || !room.isRanked || !room.host || !room.guest) return;
  const slots = [room.host, room.guest];
  for (const slot of slots) {
    const peer = slot === room.host ? room.guest : room.host;
    const result = {
      matchId: room.matchId,
      playerId: slot.playerId,
      playerWon: !bothLose && !isDraw && slot.playerIdx === winnerIdx,
      isDraw: Boolean(isDraw),
      opponentName: peer.playerName,
      opponentRating: peer.rating,
      opponentTier: peer.tier,
      reason: String(reason || "").slice(0, 160),
      createdAt: Date.now(),
    };
    if (!pendingRankResults.has(slot.playerId)) pendingRankResults.set(slot.playerId, new Map());
    pendingRankResults.get(slot.playerId).set(room.matchId, result);
    // 接続中の相手にはその場でも渡す（試合中ならクライアント側で決着表示時に適用される）
    if (slot.connected && slot.ws && slot.ws.open) {
      slot.ws.sendEnvelope("PendingRankResults", { results: [result] });
    }
  }
  reportPendingRankResultsToSupabase(room, winnerIdx, isDraw, reason, bothLose);
}

// Supabase Edge Function へ未適用結果を永続化する（任意設定・失敗しても対戦は止めない）。
function reportPendingRankResultsToSupabase(room, winnerIdx, isDraw, reason, bothLose) {
  if (!SUPABASE_FUNCTIONS_URL || !RELAY_SHARED_SECRET) return;
  const slots = [room.host, room.guest];
  const results = slots.map((slot) => {
    const peer = slot === room.host ? room.guest : room.host;
    return {
      match_id: room.matchId,
      legacy_player_id: slot.playerId,
      player_won: !bothLose && !isDraw && slot.playerIdx === winnerIdx,
      is_draw: Boolean(isDraw),
      opponent_name: peer.playerName,
      opponent_rating: peer.rating,
      reason: String(reason || "").slice(0, 160),
    };
  });
  try {
    fetch(SUPABASE_FUNCTIONS_URL + "/v1/rank/pending-report", {
      method: "POST",
      headers: { "Content-Type": "application/json", "x-relay-secret": RELAY_SHARED_SECRET },
      body: JSON.stringify({ results }),
    }).catch(() => {});
  } catch (_) {}
}

function sendPendingRankResults(ws) {
  const map = pendingRankResults.get(ws.playerId);
  const now = Date.now();
  const results = [];
  if (map) {
    for (const [matchId, r] of map) {
      if (now - r.createdAt > PENDING_RANK_TTL_MS) map.delete(matchId);
      else results.push(r);
    }
    if (map.size === 0) pendingRankResults.delete(ws.playerId);
  }
  // 空でも必ず送る（クライアントがキュー参加前に未適用結果の適用完了を待てるように）
  ws.sendEnvelope("PendingRankResults", { results });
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
      idleTimeoutSec: room.idleTimeoutSec,
      turnLimitSec: room.turnLimitSec,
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
      idleTimeoutSec: room.idleTimeoutSec,
      turnLimitSec: room.turnLimitSec,
      reconnectToken: g.reconnectToken,
      opponentName: h.playerName,
      opponentRating: h.rating,
      opponentTier: h.tier,
      opponentDeckName: h.deckName,
    });
  }
}

// 勝敗報告が片方だけ届いた状態で確定させる（報告者の結果を採用）。
// 相手が短時間で再接続して報告すれば、通常の両者合意が先に成立する。
function scheduleResultConfirm(room, code, reporterSlot, peerSlot) {
  if (!reporterSlot || !reporterSlot.resultReport) return;
  if (room.resultConfirmTimer) clearTimeout(room.resultConfirmTimer);
  room.resultConfirmTimer = setTimeout(() => {
    if (!rooms.has(code) || room.resultConfirmed) return;
    room.resultConfirmed = true;
    recordPendingRankResults(room, reporterSlot.resultReport.winner, reporterSlot.resultReport.isDraw, reporterSlot.resultReport.winReason || "決着");
    const payload = {
      roomCode: code,
      matchId: room.matchId,
      agreed: true,
      winner: reporterSlot.resultReport.winner,
      isDraw: reporterSlot.resultReport.isDraw,
      winReason: reporterSlot.resultReport.winReason || "決着",
      byForfeit: false,
      reason: "相手が結果送信前に切断したため、記録済みの結果で確定しました。",
    };
    for (const sl of [room.host, room.guest]) {
      if (sl && sl.ws && sl.ws.open) sl.ws.sendEnvelope("MatchResultConfirmed", payload);
    }
    finishMatchToLobbyOrDestroy(room, code);
  }, Math.min(3000, RECONNECT_GRACE_SEC * 1000));
}

function confirmResultFromReport(room, code, reporterSlot) {
  if (room.resultConfirmed || !reporterSlot || !reporterSlot.resultReport) return;
  room.resultConfirmed = true;
  recordPendingRankResults(room, reporterSlot.resultReport.winner, reporterSlot.resultReport.isDraw, reporterSlot.resultReport.winReason || "決着");
  const payload = {
    roomCode: code,
    matchId: room.matchId,
    agreed: true,
    winner: reporterSlot.resultReport.winner,
    isDraw: reporterSlot.resultReport.isDraw,
    winReason: reporterSlot.resultReport.winReason || "決着",
    byForfeit: false,
    reason: "記録済みの対戦結果で確定しました。",
  };
  for (const sl of [room.host, room.guest]) {
    if (sl && sl.ws && sl.ws.open) sl.ws.sendEnvelope("MatchResultConfirmed", payload);
  }
  finishMatchToLobbyOrDestroy(room, code);
}

// 再接続猶予が切れたスロットの処理。相手も切断中なら部屋を即破棄せず、
// 相手の猶予も切れるか、相手が復帰した時点で不戦勝を確定する（両者同時切断対策）。
function handleGraceExpired(room, code, mySlot, peerSlot) {
  if (!rooms.has(code) || mySlot.connected) return;
  // ルーム部屋（対戦前）での切断猶予切れ：ゲストなら部屋から外し、ホストなら部屋を閉じる
  if (room.status === "lobby" || room.status === "waiting") {
    if (mySlot === room.guest) {
      room.guest = null;
      resetRoomToLobby(room);
      broadcastRoomState(room);
    } else if (peerSlot && peerSlot.connected) {
      if (peerSlot.ws && peerSlot.ws.open) {
        peerSlot.ws.sendEnvelope("PeerLeft", {
          roomCode: code,
          isForfeit: false,
          reason: "ホストが切断し再接続しなかったため、部屋が閉じられました。",
        });
      }
      destroyRoom(code);
    } else {
      mySlot.graceExpired = true;
      if (!peerSlot || peerSlot.graceExpired) destroyRoom(code);
    }
    return;
  }
  if (room.resultConfirmed) return;
  const reporter = mySlot.resultReport ? mySlot : (peerSlot && peerSlot.resultReport ? peerSlot : null);
  if (reporter) {
    confirmResultFromReport(room, code, reporter);
    return;
  }
  if (peerSlot && peerSlot.connected && peerSlot.ws && peerSlot.ws.open) {
    room.resultConfirmed = true;
    recordPendingRankResults(room, peerSlot.playerIdx, false, "相手の切断による不戦勝");
    peerSlot.ws.sendEnvelope("PeerForfeited", {
      roomCode: code,
      matchId: room.matchId,
      winner: peerSlot.playerIdx,
      isRanked: room.isRanked,
      reason: `相手が切断し${RECONNECT_GRACE_SEC}秒以内に再接続できなかったため、不戦勝となります。`,
    });
    finishMatchToLobbyOrDestroy(room, code);
    return;
  }
  mySlot.graceExpired = true;
  if (peerSlot && peerSlot.graceExpired) {
    // 両者とも復帰しなかった場合は両者敗北として記録する（切断でレートを守れないように）
    room.resultConfirmed = true;
    recordPendingRankResults(room, -1, false, "両者とも切断し再接続しなかったため敗北", true);
    destroyRoom(code);
  }
}

function startGraceTimer(room, code, mySlot, peerSlot) {
  if (mySlot.graceTimer) clearTimeout(mySlot.graceTimer);
  mySlot.graceExpired = false;
  mySlot.graceTimer = setTimeout(
    () => handleGraceExpired(room, code, mySlot, peerSlot),
    RECONNECT_GRACE_SEC * 1000
  );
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
  mySlot.disconnectedAt = Date.now();

  // 相手がまだいない待機部屋（ホストのみ）なら即破棄
  if (room.status === "waiting" || !peerSlot) {
    destroyRoom(code);
    return;
  }

  // ルーム部屋（対戦前）の入退室・切断
  if (room.status === "lobby") {
    if (explicitLeave) {
      if (isGuest) {
        // ゲストが抜けたらホストは同じコードで参加待ちに戻る
        room.guest = null;
        resetRoomToLobby(room);
        broadcastRoomState(room);
      } else {
        if (peerSlot.connected && peerSlot.ws && peerSlot.ws.open) {
          peerSlot.ws.sendEnvelope("PeerLeft", {
            roomCode: code,
            isForfeit: false,
            reason: "ホストが部屋を閉じました。",
          });
        }
        destroyRoom(code);
      }
      return;
    }
    // 予期せぬ切断は再接続猶予を置き、相手には切断中として状態を送る
    mySlot.ready = false;
    room.lastActivityAt = Date.now();
    broadcastRoomState(room);
    startGraceTimer(room, code, mySlot, peerSlot);
    return;
  }

  // すでに勝敗合意済み（決着画面表示中など）
  if (room.resultConfirmed) {
    if (room.matchType === "room") {
      // 部屋へ戻る前に片方が抜けた場合：ゲスト退室ならホストは参加待ちへ、
      // ホスト退室なら部屋を閉じてゲストへ通知する
      if (isGuest && peerSlot.connected) {
        room.guest = null;
        resetRoomToLobby(room);
        broadcastRoomState(room);
      } else {
        if (peerSlot.connected && peerSlot.ws && peerSlot.ws.open) {
          peerSlot.ws.sendEnvelope("PeerLeft", {
            roomCode: code,
            isForfeit: false,
            reason: leaveReason || "相手が退出しました。",
          });
        }
        destroyRoom(code);
      }
      return;
    }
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

  // どちらかが勝敗報告済みなら、不戦勝に上書きせず記録済みの結果で確定する。
  // （決着直後に片方が先に退室／切断しても、相手のランク確定が宙に浮かないため）
  const reporter = mySlot.resultReport ? mySlot : (peerSlot.resultReport ? peerSlot : null);
  if (reporter) {
    if (explicitLeave) {
      confirmResultFromReport(room, code, reporter);
    } else {
      // 相手が再接続して報告する猶予を少しだけ残して確定する
      scheduleResultConfirm(room, code, reporter, peerSlot);
    }
    return;
  }

  // 明示的な退出（キャンセル／降参後の退室など）なら猶予なしで即通知
  if (explicitLeave) {
    room.resultConfirmed = true;
    recordPendingRankResults(room, peerSlot.playerIdx, false, leaveReason || "相手が対戦から退出しました。");
    if (peerSlot.ws && peerSlot.ws.open) {
      peerSlot.ws.sendEnvelope("PeerLeft", {
        roomCode: code,
        matchId: room.matchId,
        isForfeit: true,
        winner: peerSlot.playerIdx,
        reason: leaveReason || "相手が対戦から退出しました。",
      });
    }
    finishMatchToLobbyOrDestroy(room, code);
    return;
  }

  // 対戦中の予期せぬ切断 → 再接続猶予期間を開始。
  // 相手も切断中の場合も即破棄せず、各自の猶予で判定する（両者同時切断でも復帰可能に）。
  if (peerSlot.connected && peerSlot.ws && peerSlot.ws.open) {
    peerSlot.ws.sendEnvelope("PeerDisconnectedTemp", {
      roomCode: code,
      graceSeconds: RECONNECT_GRACE_SEC,
      message: `相手の通信が不安定です。再接続を待っています（最大${RECONNECT_GRACE_SEC}秒）…`,
    });
  }
  startGraceTimer(room, code, mySlot, peerSlot);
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
      sendPendingRankResults(ws);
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
      const idleTimeoutSec = sanitizeTimerSec(data.idleTimeoutSec, IDLE_TIMEOUT_SEC, 10, 3600);
      const turnLimitSec = sanitizeTimerSec(data.turnLimitSec, TURN_LIMIT_SEC, 10, 3600);
      const hostSlot = createRoomSlot(ws, 0, ws.playerId, ws.playerName, ws.rating, ws.tier, ws.deckName);

      const room = {
        code,
        matchId: crypto.randomBytes(8).toString("hex"),
        matchType: "room",
        isRanked: false, // 部屋コード対戦は談合防止のため常にレート変動なし
        firstChoice,
        idleTimeoutSec,
        turnLimitSec,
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
        clockPaused: false,
      };
      rooms.set(code, room);
      ws.roomCode = code;
      ws.role = "host";

      ws.sendEnvelope("RoomCreated", {
        roomCode: code,
        matchId: room.matchId,
        reconnectToken: hostSlot.reconnectToken,
        expiresInSec: ROOM_IDLE_TIMEOUT_SEC,
        firstChoice: room.firstChoice,
        idleTimeoutSec: room.idleTimeoutSec,
        turnLimitSec: room.turnLimitSec,
      });
      // コード発行と同時にルーム部屋へ入る（参加待ち状態をそのまま表示する）
      broadcastRoomState(room);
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
      room.status = "lobby";
      room.lastActivityAt = Date.now();
      if (room.host) room.host.ready = false;

      // 参加した側も同じルーム部屋へ。両者「準備完了」で対戦開始する。
      broadcastRoomState(room);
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

    case "RoomSettingsUpdate": {
      // 先攻後攻・制限時間の設定はホストのみ、対戦前（ルーム部屋）だけ変更できる
      const code = ws.roomCode;
      const room = rooms.get(code);
      if (!room || room.matchType !== "room") return;
      if (!room.host || room.host.ws !== ws) return;
      if (room.status !== "waiting" && room.status !== "lobby") return;
      room.firstChoice = Math.min(2, Math.max(0, sanitizeInt(data.firstChoice, room.firstChoice)));
      room.idleTimeoutSec = sanitizeTimerSec(data.idleTimeoutSec, room.idleTimeoutSec, 10, 3600);
      room.turnLimitSec = sanitizeTimerSec(data.turnLimitSec, room.turnLimitSec, 10, 3600);
      // 設定が変わったら両者の準備完了を解除する（変更に気づかず開始しないため）
      if (room.host) room.host.ready = false;
      if (room.guest) room.guest.ready = false;
      room.lastActivityAt = Date.now();
      broadcastRoomState(room);
      break;
    }

    case "RoomReady": {
      // ルーム部屋での準備完了トグル＋使用デッキ名の更新。両者完了で対戦開始。
      const code = ws.roomCode;
      const room = rooms.get(code);
      if (!room || room.matchType !== "room") return;
      const isHost = room.host && room.host.ws === ws;
      const isGuest = room.guest && room.guest.ws === ws;
      if (!isHost && !isGuest) return;
      if (room.status !== "lobby") return;
      const mySlot = isHost ? room.host : room.guest;
      if (typeof data.deckName === "string" && data.deckName.length > 0) {
        mySlot.deckName = data.deckName.slice(0, 32);
        ws.deckName = mySlot.deckName;
      }
      mySlot.ready = Boolean(data.ready);
      room.lastActivityAt = Date.now();
      if (room.host && room.guest && room.host.ready && room.guest.ready
        && room.host.connected && room.guest.connected) {
        // 新しい対戦として時計・勝敗報告を初期化して開始する（何度でも再戦できる）
        room.matchId = crypto.randomBytes(8).toString("hex");
        room.resultConfirmed = false;
        room.host.resultReport = null;
        room.guest.resultReport = null;
        room.host.ready = false;
        room.guest.ready = false;
        room.awaitingPlayer = -1;
        room.awaitingSince = 0;
        room.idleWarned = false;
        room.turnPlayer = -1;
        room.turnNumber = -1;
        room.turnStartedAt = 0;
        room.turnTimeoutSent = false;
        room.clockPaused = false;
        notifyMatchFound(room); // status を "matched" にして両者へ通知
      } else {
        broadcastRoomState(room);
      }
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

    case "AckPendingRankResults": {
      const map = pendingRankResults.get(ws.playerId);
      if (map && Array.isArray(data.matchIds)) {
        for (const id of data.matchIds) map.delete(String(id));
        if (map.size === 0) pendingRankResults.delete(ws.playerId);
      }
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
        if (typeof data.clockPaused === "boolean") room.clockPaused = data.clockPaused;
        const awaiting = sanitizeInt(data.awaitingPlayer, -2);
        if (awaiting === -1 || awaiting === 0 || awaiting === 1) {
          if (awaiting !== room.awaitingPlayer) {
            room.awaitingPlayer = awaiting;
            room.awaitingSince = now;
            room.idleWarned = false;
          }
          if (awaiting === -1) {
            // 操作待ちなし＝決着済み。ターン制限も止める（決着後の TurnTimeout 誤送防止）
            room.turnPlayer = -1;
            room.turnStartedAt = 0;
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

      if (peerSlot && !peerSlot.connected && !peerSlot.resultReport) {
        // 相手が結果送信前に切断中：猶予切れの不戦勝で上書きせず、記録済み結果で確定する
        scheduleResultConfirm(room, code, mySlot, peerSlot);
      } else if (peerSlot && peerSlot.resultReport) {
        room.resultConfirmed = true;
        const agreed =
          mySlot.resultReport.winner === peerSlot.resultReport.winner &&
          mySlot.resultReport.isDraw === peerSlot.resultReport.isDraw;

        if (agreed) {
          recordPendingRankResults(room, room.host.resultReport.winner, room.host.resultReport.isDraw,
            room.host.resultReport.winReason || peerSlot.resultReport.winReason || "決着");
        }
        const payload = agreed
          ? {
              roomCode: code,
              matchId: room.matchId,
              agreed: true,
              winner: room.host.resultReport.winner,
              isDraw: room.host.resultReport.isDraw,
              winReason: room.host.resultReport.winReason || peerSlot.resultReport.winReason,
              byForfeit: false,
              reason: "両者の対戦結果が一致し、確定しました。",
            }
          : {
              roomCode: code,
              matchId: room.matchId,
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
        // ルームマッチは決着後に同じ部屋へ戻って再戦できる
        finishMatchToLobbyOrDestroy(room, code);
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

      // 別部屋／キューに残ったまま復帰すると二重所属になるため先に離脱する
      removeFromQueues(ws, false);
      if (ws.roomCode && ws.roomCode !== code) {
        detachClientFromRoom(ws, true, "再接続のため移動しました。");
      }
      if (!rooms.has(code)) {
        sendError(ws, "RESUME_FAILED", "再接続先の対戦セッションはすでに終了しています。");
        return;
      }

      if (targetSlot.graceTimer) {
        clearTimeout(targetSlot.graceTimer);
        targetSlot.graceTimer = null;
      }
      if (targetSlot.ws && targetSlot.ws !== ws && targetSlot.ws.open) {
        // 置き換えられた旧接続が自動再接続で奪い返し合わないよう、理由を通知してから閉じる
        targetSlot.ws.roomCode = "";
        targetSlot.ws.role = "";
        targetSlot.ws.sendEnvelope("Error", {
          code: "SESSION_REPLACED",
          message: "別の接続から再接続されたため、この接続は終了しました。",
        });
        targetSlot.ws.close(1000, "replaced_by_reconnect");
      }

      const nowMs = Date.now();
      const dcDurationMs = targetSlot.disconnectedAt > 0 ? Math.max(0, nowMs - targetSlot.disconnectedAt) : 0;
      targetSlot.ws = ws;
      targetSlot.connected = true;
      targetSlot.disconnectedAt = 0;
      targetSlot.graceExpired = false;
      // 切断中はタイマーを一時停止していた分だけ開始時刻をずらす（復帰直後の即敗北防止）
      if (dcDurationMs > 0) {
        if (room.awaitingSince > 0) {
          room.awaitingSince = Math.min(nowMs, room.awaitingSince + dcDurationMs);
          room.idleWarned = false;
        }
        if (room.turnStartedAt > 0) {
          room.turnStartedAt = Math.min(nowMs, room.turnStartedAt + dcDurationMs);
          if (room.turnLimitSec > 0 && (nowMs - room.turnStartedAt) / 1000 < room.turnLimitSec) room.turnTimeoutSent = false;
        }
      }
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
      // ルーム部屋での再接続は現在の部屋状態を送り直す
      if (room.matchType === "room" && room.status !== "matched") {
        broadcastRoomState(room);
      }
      // 両者切断中に相手の猶予だけ先に切れていた場合は、復帰した側の不戦勝で確定する
      if (peerSlot && !peerSlot.connected && peerSlot.graceExpired && !room.resultConfirmed) {
        handleGraceExpired(room, code, peerSlot, targetSlot);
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
    idleTimeoutSec: IDLE_TIMEOUT_SEC,
    turnLimitSec: TURN_LIMIT_SEC,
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
    clockPaused: false,
  };
  rooms.set(code, room);
  entryHost.ws.roomCode = code;
  entryHost.ws.role = "host";
  entryGuest.ws.roomCode = code;
  entryGuest.ws.role = "guest";

  notifyMatchFound(room);
}


// 同じランク帯（ティア）に待機中の相手が1人もいないランクキュー参加者は、
// 30秒待たせず速やかにbot戦へ切り替えるようクライアントへ通知し、キューから外す。
// 参加直後に即判定すると先着者が必ず単独判定になり人間同士が永久にマッチしないため、
// 同ティアの相手が参加してくる猶予として短い待ち時間だけ置く。
const RANKED_BOT_FALLBACK_GRACE_MS = 3000;
function dispatchRankedBotFallbacks() {
  const now = Date.now();
  for (let i = rankedQueue.length - 1; i >= 0; i--) {
    const entry = rankedQueue[i];
    if (!entry.ws || !entry.ws.open) continue;
    if (now - entry.joinedAt < RANKED_BOT_FALLBACK_GRACE_MS) continue;
    const myTier = getTierFromRating(entry.rating);
    const hasSameTierPeer = rankedQueue.some((other) =>
      other !== entry && other.ws && other.ws.open
      && getTierFromRating(other.rating) === myTier
      && canPairEntries(entry, other));
    if (hasSameTierPeer) continue;
    rankedQueue.splice(i, 1);
    entry.ws.queueEntry = null;
    entry.ws.sendEnvelope("RankedBotFallback", {
      queueType: "ranked",
      tier: myTier,
      reason: "no_same_tier_waiting",
    });
  }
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

  // 1.5) 同ティア待機者がいない参加者は即bot戦へ
  dispatchRankedBotFallbacks();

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

let lastMatchTimerTickAt = Date.now();
function runMatchTimerTick() {
  const now = Date.now();
  const tickDeltaMs = Math.max(0, now - lastMatchTimerTickAt);
  lastMatchTimerTickAt = now;
  for (const [code, room] of rooms) {
    if (room.status !== "matched" || room.resultConfirmed) continue;
    // どちらかが切断中（再接続猶予中）は無操作・ターン制限を一時停止する。
    // 切断中の相手を勝者にする MatchTimeout や、復帰直後の即敗北を防ぐため。
    if ((room.host && !room.host.connected) || (room.guest && !room.guest.connected)) continue;
    // 演出中（ホスト報告）はサーバー時計も止める（表示上残りがあるのに敗北しないため）
    if (room.clockPaused) {
      if (room.awaitingSince > 0) room.awaitingSince += tickDeltaMs;
      if (room.turnStartedAt > 0) room.turnStartedAt += tickDeltaMs;
      continue;
    }
    // 勝敗報告が届いていれば決着済みとしてタイマーを止める
    if ((room.host && room.host.resultReport) || (room.guest && room.guest.resultReport)) continue;
    // 無操作タイムアウト（操作待ちプレイヤーが制限時間操作しなければ敗北。0=無制限）
    const idleLimitSec = room.idleTimeoutSec != null ? room.idleTimeoutSec : IDLE_TIMEOUT_SEC;
    if (idleLimitSec > 0 && (room.awaitingPlayer === 0 || room.awaitingPlayer === 1) && room.awaitingSince > 0) {
      const idleSlot = room.awaitingPlayer === 0 ? room.host : room.guest;
      const peerSlot = room.awaitingPlayer === 0 ? room.guest : room.host;
      // 切断中は再接続猶予側で処理する
      if (idleSlot && idleSlot.connected) {
        const elapsedSec = (now - room.awaitingSince) / 1000;
        const remainingSec = Math.ceil(idleLimitSec - elapsedSec);
        if (!room.idleWarned && remainingSec <= Math.min(IDLE_WARNING_REMAINING_SEC, idleLimitSec - 1) && remainingSec > 0) {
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
        if (elapsedSec >= idleLimitSec) {
          room.resultConfirmed = true;
          recordPendingRankResults(room, peerSlot ? peerSlot.playerIdx : 1 - room.awaitingPlayer, false,
            `${idleLimitSec}秒間操作がなかったため敗北しました。`);
          const payload = {
            roomCode: code,
            matchId: room.matchId,
            winner: peerSlot ? peerSlot.playerIdx : 1 - room.awaitingPlayer,
            loser: room.awaitingPlayer,
            isRanked: room.isRanked,
            reason: `${idleLimitSec}秒間操作がなかったため敗北しました。`,
          };
          for (const slot of [room.host, room.guest]) {
            if (slot && slot.ws && slot.ws.open) slot.ws.sendEnvelope("MatchTimeout", payload);
          }
          finishMatchToLobbyOrDestroy(room, code);
          continue;
        }
      }
    }
    // ターン時間制限（超過したらホストへ自動ターン終了を指示。0=無制限）
    const turnLimitSec = room.turnLimitSec != null ? room.turnLimitSec : TURN_LIMIT_SEC;
    if (turnLimitSec > 0 && (room.turnPlayer === 0 || room.turnPlayer === 1) && room.turnStartedAt > 0 && !room.turnTimeoutSent) {
      if ((now - room.turnStartedAt) / 1000 >= turnLimitSec) {
        room.turnTimeoutSent = true;
        const payload = {
          roomCode: code,
          turnPlayer: room.turnPlayer,
          turnNumber: room.turnNumber,
          reason: `1ターンが${turnLimitSec}秒を超えたため、自動でターン終了します。`,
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
      for (const slot of [room.host, room.guest]) {
        if (slot && slot.ws && slot.ws.open) {
          slot.ws.sendEnvelope("Error", {
            code: "ROOM_EXPIRED",
            message: "一定時間操作がなかったため部屋が閉じられました。",
          });
        }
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
        pendingRankPlayers: pendingRankResults.size,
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
// 警告（残り30秒）とタイムアウト判定の遅れを抑えるため250ms間隔で判定する
const matchTimer = setInterval(runMatchTimerTick, 250);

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
