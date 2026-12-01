// 재연 ♥ 서현 — 도쿄 여행 플래너 & 데이트 기록 앱 메인 로직

(function () {
  "use strict";

  const STORAGE_KEY = "js_couple_travel_log_v1";

  const DAY_META = {
    1: { label: "Day 1 · 12월 2일 (수)", sub: "인천 출국 → 나리타 → 스카이라이너 → 신주쿠 체크인 → 도쿄도청사 야경", color: "#2B4C7E" },
    2: { label: "Day 2 · 12월 3일 (목)", sub: "해리포터(09:00) → 카메스시 → 시부야 꼼데·파르코 → 신주쿠 돈키호테", color: "#2E7D5B" },
    3: { label: "Day 3 · 12월 4일 (금)", sub: "체크아웃 → N'EX 9호(08:05) → 나리타 T3 → 인천 귀국", color: "#C97A1A" }
  };

  const CAT_ICONS = {
    gyukatsu: "🥩",
    yakiniku: "🔥",
    ramen: "🍜",
    sushi: "🍣",
    izakaya: "🍶",
    dining: "🍕",
    cafe: "☕"
  };

  const AREA_DEFAULT_COORDS = {
    shinjuku: [35.6948, 139.7025],
    toshimaen: [35.7435, 139.6485],
    ikebukuro: [35.7290, 139.7115],
    shibuya: [35.6590, 139.7015],
    ginza: [35.6705, 139.7635],
    etc: [35.7105, 139.7740]
  };

  const AREA_LABELS = {
    shinjuku: "신주쿠 (호텔 주변)",
    toshimaen: "도시마엔 (해리포터)",
    ikebukuro: "이케부쿠로",
    shibuya: "시부야 · 하라주쿠",
    ginza: "긴자 · 도쿄역",
    etc: "기타 (우에노·아사쿠사 등)"
  };

  const CAT_LABELS = {
    gyukatsu: "규카츠",
    yakiniku: "야키니쿠",
    ramen: "라멘/츠케멘",
    sushi: "스시",
    izakaya: "이자카야/바",
    dining: "양식/피자",
    cafe: "카페/바"
  };

  // ================= STATE =================
  const VAULT_SESSION_KEY = "js_couple_vault_pin_session";
  const VAULT_DEVICE_KEY = "js_couple_vault_pin_device";

  let state = loadState();
  let unlockedVault = null; // Decrypted ticket codes in memory only (never saved to localStorage)
  let currentTab = "tokyo";
  let selectedDay = "all"; // "all" | 1 | 2 | 3
  let showMapRestaurants = true;
  let focusedStopId = null;

  let restFilters = { area: "all", cat: "all", query: "", savedOnly: false, userListOnly: false };
  let ticketDayFilter = "all";
  let dateLogFilters = { cat: "all", query: "" };

  // Leaflet references
  let map = null;
  let routeLayer = null;
  let stopMarkersLayer = null;
  let restMarkersLayer = null;
  let stopMarkerById = {};
  let restMarkerById = {};

  function cloneDefaultData() {
    return JSON.parse(JSON.stringify(window.APP_DATA));
  }

  function loadState() {
    try {
      const raw = localStorage.getItem(STORAGE_KEY);
      if (raw) {
        const parsed = JSON.parse(raw);
        if (parsed && parsed.itinerary && parsed.restaurants && parsed.tickets) {
          // Ensure encrypted vault is always synced from latest APP_DATA & no plaintext codes remain cached
          parsed.encryptedTicketVault = window.APP_DATA.encryptedTicketVault;
          parsed.tickets = window.APP_DATA.tickets.map((t) => ({ ...t, codes: [] }));
          // If APP_DATA has a newer dataVersion (e.g. updated itinerary/restaurants), sync them while preserving user logs & checklist
          const latestVer = window.APP_DATA.dataVersion || 1;
          if ((parsed.dataVersion || 1) < latestVer) {
            const customStops = parsed.itinerary.filter((s) => String(s.id || "").startsWith("stop-"));
            const customRests = parsed.restaurants.filter((r) => String(r.id || "").startsWith("r-custom-"));
            parsed.itinerary = JSON.parse(JSON.stringify(window.APP_DATA.itinerary)).concat(customStops);
            parsed.restaurants = customRests.concat(JSON.parse(JSON.stringify(window.APP_DATA.restaurants)));
            parsed.dataVersion = latestVer;
          }
          return parsed;
        }
      }
    } catch (e) {
      console.warn("Failed to load localStorage state:", e);
    }
    return cloneDefaultData();
  }

  function saveState() {
    try {
      localStorage.setItem(STORAGE_KEY, JSON.stringify(state));
    } catch (e) {
      showToast("저장 공간이 부족합니다. 사진 크기를 줄이거나 백업해 주세요.");
    }
  }

  // ================= CRYPTO VAULT (PBKDF2-HMAC-SHA256 + CTR-EtM) =================
  function b64ToBytes(b64) {
    const bin = atob(b64);
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }

  function concatBytes(...arrays) {
    const total = arrays.reduce((acc, a) => acc + a.length, 0);
    const out = new Uint8Array(total);
    let offset = 0;
    for (const a of arrays) {
      out.set(a, offset);
      offset += a.length;
    }
    return out;
  }

  function constantTimeEqual(a, b) {
    if (a.length !== b.length) return false;
    let diff = 0;
    for (let i = 0; i < a.length; i++) diff |= a[i] ^ b[i];
    return diff === 0;
  }

  // Pure-JS FIPS 180-4 SHA-256 fallback (for file:/// where crypto.subtle may be unavailable)
  const SHA256_K = new Uint32Array([
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
  ]);

  function sha256Sync(msg) {
    const len = msg.length;
    const bitLenHi = Math.floor((len * 8) / 0x100000000);
    const bitLenLo = (len * 8) >>> 0;
    const padLen = ((len + 9 + 63) & ~63);
    const buf = new Uint8Array(padLen);
    buf.set(msg);
    buf[len] = 0x80;
    const view = new DataView(buf.buffer);
    view.setUint32(padLen - 8, bitLenHi, false);
    view.setUint32(padLen - 4, bitLenLo, false);

    let h0 = 0x6a09e667, h1 = 0xbb67ae85, h2 = 0x3c6ef372, h3 = 0xa54ff53a;
    let h4 = 0x510e527f, h5 = 0x9b05688c, h6 = 0x1f83d9ab, h7 = 0x5be0cd19;
    const w = new Uint32Array(64);

    for (let i = 0; i < padLen; i += 64) {
      for (let t = 0; t < 16; t++) w[t] = view.getUint32(i + t * 4, false);
      for (let t = 16; t < 64; t++) {
        const s0 = ((w[t - 15] >>> 7) | (w[t - 15] << 25)) ^ ((w[t - 15] >>> 18) | (w[t - 15] << 14)) ^ (w[t - 15] >>> 3);
        const s1 = ((w[t - 2] >>> 17) | (w[t - 2] << 15)) ^ ((w[t - 2] >>> 19) | (w[t - 2] << 13)) ^ (w[t - 2] >>> 10);
        w[t] = (w[t - 16] + s0 + w[t - 7] + s1) >>> 0;
      }
      let a = h0, b = h1, c = h2, d = h3, e = h4, f = h5, g = h6, h = h7;
      for (let t = 0; t < 64; t++) {
        const S1 = ((e >>> 6) | (e << 26)) ^ ((e >>> 11) | (e << 21)) ^ ((e >>> 25) | (e << 7));
        const ch = (e & f) ^ (~e & g);
        const temp1 = (h + S1 + ch + SHA256_K[t] + w[t]) >>> 0;
        const S0 = ((a >>> 2) | (a << 30)) ^ ((a >>> 13) | (a << 19)) ^ ((a >>> 22) | (a << 10));
        const maj = (a & b) ^ (a & c) ^ (b & c);
        const temp2 = (S0 + maj) >>> 0;
        h = g; g = f; f = e; e = (d + temp1) >>> 0;
        d = c; c = b; b = a; a = (temp1 + temp2) >>> 0;
      }
      h0 = (h0 + a) >>> 0; h1 = (h1 + b) >>> 0; h2 = (h2 + c) >>> 0; h3 = (h3 + d) >>> 0;
      h4 = (h4 + e) >>> 0; h5 = (h5 + f) >>> 0; h6 = (h6 + g) >>> 0; h7 = (h7 + h) >>> 0;
    }
    const out = new Uint8Array(32);
    const ov = new DataView(out.buffer);
    ov.setUint32(0, h0, false); ov.setUint32(4, h1, false); ov.setUint32(8, h2, false); ov.setUint32(12, h3, false);
    ov.setUint32(16, h4, false); ov.setUint32(20, h5, false); ov.setUint32(24, h6, false); ov.setUint32(28, h7, false);
    return out;
  }

  function hmacSha256Sync(keyBytes, msgBytes) {
    const blockSize = 64;
    let key = keyBytes.length > blockSize ? sha256Sync(keyBytes) : keyBytes;
    const oPad = new Uint8Array(blockSize);
    const iPad = new Uint8Array(blockSize);
    oPad.fill(0x5c);
    iPad.fill(0x36);
    for (let i = 0; i < key.length; i++) {
      oPad[i] ^= key[i];
      iPad[i] ^= key[i];
    }
    return sha256Sync(concatBytes(oPad, sha256Sync(concatBytes(iPad, msgBytes))));
  }

  function pbkdf2Sha256Sync(passBytes, saltBytes, iterations, dkLen) {
    const blocks = Math.ceil(dkLen / 32);
    const out = new Uint8Array(blocks * 32);
    for (let b = 1; b <= blocks; b++) {
      const idx = new Uint8Array(4);
      new DataView(idx.buffer).setUint32(0, b, false);
      let u = hmacSha256Sync(passBytes, concatBytes(saltBytes, idx));
      const t = new Uint8Array(u);
      for (let i = 1; i < iterations; i++) {
        u = hmacSha256Sync(passBytes, u);
        for (let j = 0; j < 32; j++) t[j] ^= u[j];
      }
      out.set(t, (b - 1) * 32);
    }
    return out.slice(0, dkLen);
  }

  async function deriveKeys(password, salt, iterations) {
    const passBytes = new TextEncoder().encode(password);
    if (window.crypto && window.crypto.subtle) {
      try {
        const baseKey = await window.crypto.subtle.importKey("raw", passBytes, "PBKDF2", false, ["deriveBits"]);
        const bits = await window.crypto.subtle.deriveBits(
          { name: "PBKDF2", salt, iterations, hash: "SHA-256" },
          baseKey,
          512
        );
        const derived = new Uint8Array(bits);
        return { encKey: derived.slice(0, 32), macKey: derived.slice(32, 64) };
      } catch (_) {
        // Fall through to pure JS
      }
    }
    const derived = pbkdf2Sha256Sync(passBytes, salt, iterations, 64);
    return { encKey: derived.slice(0, 32), macKey: derived.slice(32, 64) };
  }

  async function hmacSha256(keyBytes, msgBytes) {
    if (window.crypto && window.crypto.subtle) {
      try {
        const k = await window.crypto.subtle.importKey("raw", keyBytes, { name: "HMAC", hash: "SHA-256" }, false, ["sign"]);
        const sig = await window.crypto.subtle.sign("HMAC", k, msgBytes);
        return new Uint8Array(sig);
      } catch (_) {
        // Fall through to pure JS
      }
    }
    return hmacSha256Sync(keyBytes, msgBytes);
  }

  async function decryptTicketVault(blob, password) {
    const salt = b64ToBytes(blob.salt);
    const nonce = b64ToBytes(blob.nonce);
    const ct = b64ToBytes(blob.ct);
    const tag = b64ToBytes(blob.tag);
    const { encKey, macKey } = await deriveKeys(password, salt, blob.iterations);

    const expectedTag = await hmacSha256(macKey, concatBytes(salt, nonce, ct));
    if (!constantTimeEqual(expectedTag, tag)) {
      throw new Error("INVALID_PASSWORD");
    }

    const pt = new Uint8Array(ct.length);
    let counter = 0;
    let pos = 0;
    while (pos < ct.length) {
      const ctrBytes = new Uint8Array(4);
      new DataView(ctrBytes.buffer).setUint32(0, counter, false);
      const block = await hmacSha256(encKey, concatBytes(nonce, ctrBytes));
      const take = Math.min(block.length, ct.length - pos);
      for (let i = 0; i < take; i++) pt[pos + i] = ct[pos + i] ^ block[i];
      pos += take;
      counter++;
    }
    return JSON.parse(new TextDecoder().decode(pt));
  }

  function updateVaultBannerUI() {
    const banner = document.getElementById("vaultBanner");
    const icon = document.getElementById("vaultStatusIcon");
    const title = document.getElementById("vaultStatusTitle");
    const desc = document.getElementById("vaultStatusDesc");
    const form = document.getElementById("vaultUnlockForm");
    const lockBtn = document.getElementById("vaultLockBtn");
    if (!banner) return;

    if (unlockedVault) {
      banner.classList.add("unlocked");
      icon.textContent = "🔓";
      title.textContent = "예약 티켓 지갑 잠금 해제됨 (재연 ♥ 서현)";
      desc.textContent = "모든 항공권 PNR · 호텔 예약번호 · 해리포터 바우처 · N'EX 수취코드를 원클릭 복사할 수 있습니다.";
      form.style.display = "none";
      lockBtn.style.display = "inline-flex";
    } else {
      banner.classList.remove("unlocked");
      icon.textContent = "🔒";
      title.textContent = "예약번호 · PNR · 바우처 번호가 암호화 잠금 상태입니다";
      desc.textContent = "공개 웹 배포 시 개인정보 보호를 위해 커플 비밀번호를 입력해야 예약번호가 표시됩니다.";
      form.style.display = "flex";
      lockBtn.style.display = "none";
    }
  }

  async function tryUnlockVault(pin, rememberDevice = false, silent = false) {
    const vaultBlob = state.encryptedTicketVault || window.APP_DATA.encryptedTicketVault;
    if (!vaultBlob) return false;
    try {
      const decrypted = await decryptTicketVault(vaultBlob, pin.trim());
      unlockedVault = decrypted;
      try {
        sessionStorage.setItem(VAULT_SESSION_KEY, pin.trim());
        if (rememberDevice) {
          localStorage.setItem(VAULT_DEVICE_KEY, pin.trim());
        } else {
          localStorage.removeItem(VAULT_DEVICE_KEY);
        }
      } catch (_) {}
      updateVaultBannerUI();
      renderTickets();
      if (!silent) showToast("🔓 예약번호 잠금이 해제되었습니다!");
      return true;
    } catch (e) {
      if (!silent) showToast("❌ 비밀번호가 일치하지 않습니다. 다시 확인해 주세요.");
      return false;
    }
  }

  function lockVault() {
    unlockedVault = null;
    try {
      sessionStorage.removeItem(VAULT_SESSION_KEY);
      localStorage.removeItem(VAULT_DEVICE_KEY);
    } catch (_) {}
    updateVaultBannerUI();
    renderTickets();
    showToast("🔒 예약번호를 다시 잠갔습니다.");
  }

  // ================= UTILITIES =================
  function escapeHtml(str) {
    if (str == null) return "";
    return String(str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;")
      .replace(/'/g, "&#39;");
  }

  function googleMapsUrl(query, lat, lng, directUrl) {
    if (directUrl && directUrl.trim()) return directUrl.trim();
    const q = query && query.trim() ? query.trim() : `${lat},${lng}`;
    return `https://www.google.com/maps/search/?api=1&query=${encodeURIComponent(q)}`;
  }

  function showToast(msg) {
    const el = document.getElementById("toast");
    el.textContent = msg;
    el.classList.add("show");
    clearTimeout(showToast._timer);
    showToast._timer = setTimeout(() => el.classList.remove("show"), 2600);
  }

  async function copyToClipboard(text, label) {
    try {
      if (navigator.clipboard && window.isSecureContext) {
        await navigator.clipboard.writeText(text);
      } else {
        const ta = document.createElement("textarea");
        ta.value = text;
        ta.style.position = "fixed";
        ta.style.opacity = "0";
        document.body.appendChild(ta);
        ta.select();
        document.execCommand("copy");
        document.body.removeChild(ta);
      }
      showToast(`📋 ${label} 복사됨: ${text}`);
    } catch (e) {
      showToast("복사에 실패했습니다. 직접 선택해 복사해 주세요.");
    }
  }

  function updateDDayBadge() {
    const badge = document.getElementById("ddayBadge");
    if (!badge) return;
    const now = new Date();
    const today = new Date(now.getFullYear(), now.getMonth(), now.getDate());
    const start = new Date(2026, 11, 2); // 2026-12-02
    const end = new Date(2026, 11, 4);   // 2026-12-04
    const diffDays = Math.round((start - today) / (1000 * 60 * 60 * 24));

    if (diffDays > 0) {
      badge.textContent = `D-${diffDays}`;
    } else if (today >= start && today <= end) {
      const dayNum = Math.round((today - start) / (1000 * 60 * 60 * 24)) + 1;
      badge.textContent = `여행 DAY ${dayNum} 진행중!`;
    } else {
      badge.textContent = "여행 완료 ♥";
    }
  }

  function updateNavBadges() {
    const rc = document.getElementById("navRestCount");
    const lc = document.getElementById("navLogCount");
    if (rc) rc.textContent = state.restaurants.length;
    if (lc) lc.textContent = state.dateLogs.length;
  }

  // ================= TAB NAVIGATION =================
  function switchTab(tabName) {
    currentTab = tabName;
    document.querySelectorAll(".nav-btn").forEach((btn) => {
      btn.classList.toggle("active", btn.dataset.tab === tabName);
    });
    document.querySelectorAll(".tab-panel").forEach((panel) => {
      panel.classList.toggle("active", panel.id === `tab-${tabName}`);
    });
    if (tabName === "tokyo" && map) {
      setTimeout(() => map.invalidateSize(), 60);
    }
    window.scrollTo({ top: 0, behavior: "smooth" });
  }

  // ================= MAP INITIALIZATION & RENDER =================
  function initMap() {
    const mapEl = document.getElementById("tokyoMap");
    if (!mapEl || typeof L === "undefined") return;

    map = L.map("tokyoMap", {
      center: [35.702, 139.704],
      zoom: 12,
      zoomControl: true
    });

    // API 키 & Referer 제한이 전혀 없는 100% 무료 지도 타일 (로컬 file:/// 및 웹 서버 모두 정상 작동)
    const esriStreet = L.tileLayer("https://server.arcgisonline.com/ArcGIS/rest/services/World_Street_Map/MapServer/tile/{z}/{y}/{x}", {
      attribution: 'Tiles &copy; Esri &mdash; Esri Japan, METI, OpenStreetMap',
      maxZoom: 19
    });

    const gsiPale = L.tileLayer("https://cyberjapandata.gsi.go.jp/xyz/pale/{z}/{x}/{y}.png", {
      attribution: '<a href="https://maps.gsi.go.jp/development/ichiran.html" target="_blank">国土地理院 (GSI Japan)</a>',
      maxZoom: 18
    });

    const gsiStd = L.tileLayer("https://cyberjapandata.gsi.go.jp/xyz/std/{z}/{x}/{y}.png", {
      attribution: '<a href="https://maps.gsi.go.jp/development/ichiran.html" target="_blank">国土地理院 (GSI Japan)</a>',
      maxZoom: 18
    });

    const esriSatellite = L.tileLayer("https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}", {
      attribution: 'Tiles &copy; Esri',
      maxZoom: 18
    });

    esriStreet.addTo(map);

    L.control.layers(
      {
        "🗺️ 기본 거리 지도 (Esri)": esriStreet,
        "🗾 도쿄 깔끔 지도 (일본 지리원)": gsiPale,
        "🗾 일본 상세 지도 (일본 지리원)": gsiStd,
        "🛰️ 위성 지도 (Esri)": esriSatellite
      },
      null,
      { position: "topright", collapsed: true }
    ).addTo(map);

    routeLayer = L.layerGroup().addTo(map);
    stopMarkersLayer = L.layerGroup().addTo(map);
    restMarkersLayer = L.layerGroup().addTo(map);

    renderMap();
  }

  function getFilteredStops() {
    const stops = [...state.itinerary].sort((a, b) => {
      if (a.day !== b.day) return a.day - b.day;
      return a.time.localeCompare(b.time);
    });
    if (selectedDay === "all") return stops;
    return stops.filter((s) => s.day === Number(selectedDay));
  }

  function renderMap(shouldFit = true) {
    if (!map) return;
    routeLayer.clearLayers();
    stopMarkersLayer.clearLayers();
    restMarkersLayer.clearLayers();
    stopMarkerById = {};
    restMarkerById = {};

    const stops = getFilteredStops();
    const boundsPoints = [];

    // 1. Always render Hotel Anchor Pin
    const hotel = state.trips[0].hotel;
    const hotelIcon = L.divIcon({
      className: "",
      html: `<div class="hotel-pin" title="${escapeHtml(hotel.name)}">🏨</div>`,
      iconSize: [38, 38],
      iconAnchor: [19, 19]
    });

    L.marker([hotel.lat, hotel.lng], { icon: hotelIcon, zIndexOffset: 900 })
      .bindPopup(`
        <div class="map-popup">
          <span class="map-popup-tag">🏨 거점 숙소 (2박)</span>
          <h4>${escapeHtml(hotel.name)}</h4>
          <p>${escapeHtml(hotel.address)}<br/>히가시신주쿠역(오에도선) 도보 4분!</p>
          <div class="map-popup-actions">
            <a class="popup-btn primary" href="${googleMapsUrl(hotel.nameEn, hotel.lat, hotel.lng)}" target="_blank" rel="noopener">구글 지도 열기</a>
          </div>
        </div>
      `)
      .addTo(stopMarkersLayer);

    // 2. Group stops by day & draw polylines + numbered markers
    const byDay = { 1: [], 2: [], 3: [] };
    stops.forEach((s) => {
      if (byDay[s.day]) byDay[s.day].push(s);
    });

    [1, 2, 3].forEach((d) => {
      const dayStops = byDay[d];
      if (!dayStops.length) return;

      const latlngs = dayStops.map((s) => [s.lat, s.lng]);
      if (latlngs.length > 1) {
        L.polyline(latlngs, {
          color: DAY_META[d].color,
          weight: 4,
          opacity: 0.78,
          dashArray: d === 1 || d === 3 ? "8 6" : null
        }).addTo(routeLayer);
      }

      dayStops.forEach((stop, idx) => {
        boundsPoints.push([stop.lat, stop.lng]);
        const icon = L.divIcon({
          className: "",
          html: `<div class="custom-pin day-${d}">${idx + 1}</div>`,
          iconSize: [30, 30],
          iconAnchor: [15, 15]
        });

        const popupHtml = `
          <div class="map-popup">
            <span class="map-popup-tag">Day ${stop.day} · ${escapeHtml(stop.time)}</span>
            <h4>${escapeHtml(stop.title)}</h4>
            <p>${escapeHtml(stop.locationName)}<br/>${escapeHtml(stop.notes || "")}</p>
            <div class="map-popup-actions">
              <a class="popup-btn primary" href="${googleMapsUrl(stop.locationName, stop.lat, stop.lng, stop.mapUrl)}" target="_blank" rel="noopener">구글 지도</a>
              ${stop.ticketRef ? `<button class="popup-btn" onclick="window.__jumpToTicket('${stop.ticketRef}')">🎫 티켓</button>` : ""}
            </div>
          </div>
        `;

        const marker = L.marker([stop.lat, stop.lng], { icon, zIndexOffset: 500 + idx })
          .bindPopup(popupHtml)
          .on("click", () => highlightTimelineStop(stop.id))
          .addTo(stopMarkersLayer);

        stopMarkerById[stop.id] = marker;
      });
    });

    // 3. Render Nearby Restaurants overlay pins
    if (showMapRestaurants) {
      const visibleRestaurants = getRestaurantsForMap();
      visibleRestaurants.forEach((r) => {
        const emoji = CAT_ICONS[r.category] || "🍽️";
        const icon = L.divIcon({
          className: "",
          html: `<div class="food-pin ${r.saved ? "saved" : ""}" title="${escapeHtml(r.name)}">${emoji}</div>`,
          iconSize: [28, 28],
          iconAnchor: [14, 14]
        });

        const popupHtml = `
          <div class="map-popup">
            <span class="map-popup-tag">${emoji} ${escapeHtml(r.categoryLabel)} · ${escapeHtml(r.price)}</span>
            <h4>${escapeHtml(r.name)}</h4>
            <p><strong>${escapeHtml(r.distanceNote)}</strong><br/>추천: ${escapeHtml(r.signature)}</p>
            <div class="map-popup-actions">
              <a class="popup-btn" href="${googleMapsUrl(r.nameJp || r.name, r.lat, r.lng, r.mapUrl)}" target="_blank" rel="noopener">구글 지도</a>
              <button class="popup-btn primary" onclick="window.__addRestaurantToPlan('${r.id}')">+ 일정 추가</button>
            </div>
          </div>
        `;

        const marker = L.marker([r.lat, r.lng], { icon, zIndexOffset: 200 })
          .bindPopup(popupHtml)
          .addTo(restMarkersLayer);

        restMarkerById[r.id] = marker;
      });
    }

    if (shouldFit && boundsPoints.length) {
      // For city view on "all" or Day 1/3, fit cleanly around stops (if airport included, use city focus on day 2, full route on day 1/3)
      if (selectedDay === "all") {
        // Focus neatly on Tokyo central route + Toshimaen so the city detail & restaurants are immediately readable!
        const cityStops = boundsPoints.filter((pt) => pt[1] < 140.0);
        if (cityStops.length > 1) {
          map.fitBounds(L.latLngBounds(cityStops).pad(0.18));
        } else {
          map.fitBounds(L.latLngBounds(boundsPoints).pad(0.15));
        }
      } else {
        map.fitBounds(L.latLngBounds(boundsPoints).pad(0.2));
      }
    }
  }

  function getRestaurantsForMap() {
    if (selectedDay === "1" || selectedDay === 1) {
      return state.restaurants.filter((r) => r.area === "shinjuku");
    }
    if (selectedDay === "2" || selectedDay === 2) {
      return state.restaurants.filter((r) => ["toshimaen", "ikebukuro", "shibuya"].includes(r.area));
    }
    if (selectedDay === "3" || selectedDay === 3) {
      return state.restaurants.filter((r) => r.area === "shinjuku");
    }
    return state.restaurants;
  }

  function focusOnStop(stopId) {
    const stop = state.itinerary.find((s) => s.id === stopId);
    if (!stop) return;
    highlightTimelineStop(stopId);
    if (map && stopMarkerById[stopId]) {
      map.flyTo([stop.lat, stop.lng], 15, { duration: 0.7 });
      setTimeout(() => stopMarkerById[stopId].openPopup(), 450);
    }
  }

  function highlightTimelineStop(stopId) {
    focusedStopId = stopId;
    document.querySelectorAll(".stop-card").forEach((el) => {
      el.classList.toggle("active-focus", el.dataset.stopId === stopId);
    });
  }

  function focusRestaurantOnMap(restId) {
    const rest = state.restaurants.find((r) => r.id === restId);
    if (!rest) return;

    if (currentTab !== "tokyo") {
      switchTab("tokyo");
    }
    if (!showMapRestaurants) {
      showMapRestaurants = true;
      document.getElementById("toggleMapRestaurants").checked = true;
    }
    if (selectedDay !== "all") {
      selectedDay = "all";
      syncDayPills();
      renderTimeline();
      renderNearbyQuickList();
    }
    renderMap(false);

    setTimeout(() => {
      if (map && restMarkerById[restId]) {
        map.invalidateSize();
        map.flyTo([rest.lat, rest.lng], 16, { duration: 0.75 });
        setTimeout(() => restMarkerById[restId].openPopup(), 450);
      }
    }, 120);
  }

  // ================= NEARBY QUICK LIST UNDER MAP =================
  function renderNearbyQuickList() {
    const listEl = document.getElementById("nearbyQuickList");
    const titleEl = document.getElementById("nearbySectionTitle");
    const descEl = document.getElementById("nearbySectionDesc");
    if (!listEl) return;

    let picks = [];
    const prioritizeMine = (arr) =>
      [...arr].sort((a, b) => (b.fromUserList ? 2 : 0) + (b.saved ? 1 : 0) - ((a.fromUserList ? 2 : 0) + (a.saved ? 1 : 0)));

    if (selectedDay === 1 || selectedDay === "1") {
      titleEl.textContent = "🍜 Day 1 · 신주쿠 호텔 & 도쿄도청사 근처 맛집";
      descEl.textContent = "내 구글리스트 신주쿠 맛집(텐푸라·야키토리·이자카야·몬자·라멘)이 우선 표시됩니다";
      picks = prioritizeMine(state.restaurants.filter((r) => r.area === "shinjuku")).slice(0, 6);
    } else if (selectedDay === 2 || selectedDay === "2") {
      titleEl.textContent = "🍜 Day 2 · 카메스시(도시마엔) & 시부야 파르코 근처 맛집";
      descEl.textContent = "해리포터 직후 카메스시 + 시부야 쇼핑 동선 주변 내 구글리스트 맛집";
      picks = prioritizeMine(state.restaurants.filter((r) => ["toshimaen", "shibuya", "ikebukuro"].includes(r.area))).slice(0, 6);
    } else if (selectedDay === 3 || selectedDay === "3") {
      titleEl.textContent = "🍜 Day 3 · 신주쿠 출발 전 / 마지막 밤 추천";
      descEl.textContent = "아침 08:05 N'EX 탑승 전 간단 조식 또는 호텔 주변 스팟";
      picks = prioritizeMine(state.restaurants.filter((r) => r.area === "shinjuku")).slice(0, 4);
    } else {
      titleEl.textContent = "🍜 내 구글리스트 & 동선별 핵심 추천 맛집";
      descEl.textContent = "카드를 클릭하면 위 지도에서 위치가 바로 표시됩니다";
      picks = prioritizeMine(state.restaurants).slice(0, 6);
    }

    listEl.innerHTML = picks
      .map((r) => {
        const emoji = CAT_ICONS[r.category] || "🍽️";
        return `
          <div class="nearby-mini-card" data-focus-rest="${r.id}">
            <div>
              <div class="nearby-mini-top">
                <h4 class="nearby-mini-name">${emoji} ${escapeHtml(r.name)}</h4>
                <span class="pill-tag">${escapeHtml(r.price)}</span>
              </div>
              <div class="nearby-mini-meta">${escapeHtml(r.distanceNote)} · ★ ${r.rating}</div>
              <p class="nearby-mini-sig">${escapeHtml(r.signature)}</p>
            </div>
            <div class="nearby-mini-footer">
              <span class="pill-tag area">${escapeHtml(r.categoryLabel)}</span>
              <button class="stop-action-btn" data-quick-add-rest="${r.id}">+ 일정추가</button>
            </div>
          </div>
        `;
      })
      .join("");
  }

  // ================= ITINERARY TIMELINE =================
  function renderTimeline() {
    const container = document.getElementById("itineraryTimeline");
    if (!container) return;

    const stops = getFilteredStops();
    const daysToRender = selectedDay === "all" ? [1, 2, 3] : [Number(selectedDay)];

    let html = "";
    daysToRender.forEach((day) => {
      const dayStops = stops.filter((s) => s.day === day);
      const meta = DAY_META[day];
      html += `
        <div class="day-section-header day-${day}">
          <span>${meta.label}</span>
          <span style="font-size:12px; font-weight:500; opacity:0.85;">${dayStops.length}개 일정</span>
        </div>
      `;

      if (!dayStops.length) {
        html += `<p style="font-size:13px; color:var(--ink-muted); padding:8px 4px 16px;">등록된 일정이 없습니다. 위 '+ 일정 추가' 버튼으로 추가해보세요.</p>`;
        return;
      }

      dayStops.forEach((stop, idx) => {
        const isConfirmed = ["예약확정", "체크인", "바우처교환", "사전발권필수", "방문예정", "쇼핑예정"].includes(stop.badge);
        const timeRange = stop.endTime ? `${stop.time} – ${stop.endTime}` : stop.time;
        html += `
          <div class="stop-wrapper">
            <div class="stop-node day-${day}">${idx + 1}</div>
            <div class="stop-card ${stop.done ? "done" : ""} ${focusedStopId === stop.id ? "active-focus" : ""}" data-stop-id="${stop.id}">
              <div class="stop-top">
                <div>
                  <div class="stop-time-row">
                    <span class="stop-time">${escapeHtml(timeRange)}</span>
                    ${stop.badge ? `<span class="stop-badge ${isConfirmed ? "confirmed" : ""}">${escapeHtml(stop.badge)}</span>` : ""}
                  </div>
                  <h4 class="stop-title">${escapeHtml(stop.title)}</h4>
                  <div class="stop-loc">📍 ${escapeHtml(stop.locationName)}</div>
                </div>
                <input type="checkbox" class="stop-done-chk" data-toggle-done="${stop.id}" ${stop.done ? "checked" : ""} title="방문 완료 체크" style="width:18px; height:18px; accent-color:var(--accent-coral); cursor:pointer;" />
              </div>

              ${stop.notes ? `<div class="stop-notes">${escapeHtml(stop.notes)}</div>` : ""}

              <div class="stop-actions">
                <a class="stop-action-btn" href="${googleMapsUrl(stop.locationName, stop.lat, stop.lng, stop.mapUrl)}" target="_blank" rel="noopener" onclick="event.stopPropagation()">🗺️ 구글맵</a>
                ${stop.ticketRef ? `<button class="stop-action-btn ticket-link" data-jump-ticket="${stop.ticketRef}">🎫 티켓 보기</button>` : ""}
                <button class="stop-action-btn log-link" data-log-from-stop="${stop.id}">💕 추억 기록</button>
                <button class="stop-action-btn" data-edit-stop="${stop.id}">✏️ 수정</button>
                ${!stop.locked ? `<button class="stop-action-btn" data-del-stop="${stop.id}">🗑️ 삭제</button>` : ""}
              </div>
            </div>
            ${stop.transitToNext ? `<div class="transit-connector">🚆 ${escapeHtml(stop.transitToNext)}</div>` : ""}
          </div>
        `;
      });
    });

    container.innerHTML = html;
  }

  // ================= RESTAURANTS TAB =================
  function renderRestaurants() {
    const grid = document.getElementById("restaurantGrid");
    if (!grid) return;

    const q = restFilters.query.trim().toLowerCase();
    const list = state.restaurants.filter((r) => {
      if (restFilters.area !== "all" && r.area !== restFilters.area) return false;
      if (restFilters.cat !== "all" && r.category !== restFilters.cat) return false;
      if (restFilters.savedOnly && !r.saved) return false;
      if (restFilters.userListOnly && !r.fromUserList) return false;
      if (q) {
        const hay = `${r.name} ${r.nameJp || ""} ${r.signature} ${r.tip} ${r.areaLabel} ${r.categoryLabel}`.toLowerCase();
        if (!hay.includes(q)) return false;
      }
      return true;
    });

    if (!list.length) {
      grid.innerHTML = `<div class="card" style="padding:36px; text-align:center; grid-column:1/-1; color:var(--ink-muted);">조건에 맞는 맛집이 없습니다. 필터를 변경하거나 새 맛집을 추가해보세요!</div>`;
      return;
    }

    grid.innerHTML = list
      .map((r) => {
        const emoji = CAT_ICONS[r.category] || "🍽️";
        return `
          <article class="rest-card">
            <div>
              <div class="rest-top">
                <div>
                  <div class="rest-badges">
                    ${r.fromUserList ? `<span class="pill-tag" style="background:var(--accent-coral-soft); color:var(--accent-coral);">📌 내 구글리스트</span>` : ""}
                    <span class="pill-tag area">${escapeHtml(r.areaLabel)}</span>
                    <span class="pill-tag cat">${emoji} ${escapeHtml(r.categoryLabel)}</span>
                    <span class="pill-tag">Day ${r.recommendedDay} 추천</span>
                  </div>
                  <h3 class="rest-name">${escapeHtml(r.name)}</h3>
                  ${r.nameJp ? `<div class="rest-name-jp">${escapeHtml(r.nameJp)}</div>` : ""}
                </div>
                <button class="heart-btn ${r.saved ? "saved" : ""}" data-toggle-save="${r.id}" title="맛집 찜하기">
                  ${r.saved ? "❤️" : "🤍"}
                </button>
              </div>

              <div class="rest-meta-grid" style="margin-top:10px;">
                <span>⭐ <strong>${r.rating}</strong></span>
                <span>💴 ${escapeHtml(r.price)}</span>
                <span>🕒 ${escapeHtml(r.hours)}</span>
              </div>

              <div class="rest-signature" style="margin-top:10px;">
                <strong>대표 메뉴:</strong> ${escapeHtml(r.signature)}
              </div>

              <p class="rest-tip" style="margin-top:8px;">💡 ${escapeHtml(r.tip)}</p>
            </div>

            <div class="rest-actions">
              <button class="btn-outline" data-map-rest="${r.id}">🗺️ 지도 보기</button>
              <a class="btn-outline" href="${googleMapsUrl(r.nameJp || r.name, r.lat, r.lng, r.mapUrl)}" target="_blank" rel="noopener">구글 지도</a>
              <button class="primary-btn small" data-add-rest-to-plan="${r.id}">+ 일정 추가</button>
            </div>
          </article>
        `;
      })
      .join("");
  }

  // ================= TICKETS & CHECKLIST TAB =================
  function renderTickets() {
    const grid = document.getElementById("ticketsGrid");
    if (!grid) return;

    const list = state.tickets.filter((t) => {
      if (ticketDayFilter === "all") return true;
      return t.day === Number(ticketDayFilter);
    });

    grid.innerHTML = list
      .map((t) => {
        const secretEntry = unlockedVault && unlockedVault[t.id] ? unlockedVault[t.id] : null;
        const codesHtml = secretEntry
          ? secretEntry.codes
              .map(
                (c) => `
                <div class="code-copy-row">
                  <div>
                    <div class="code-label">${escapeHtml(c.label)}</div>
                    <div class="code-val">${escapeHtml(c.value)}</div>
                  </div>
                  <button class="copy-btn" data-copy-val="${escapeHtml(c.value)}" data-copy-label="${escapeHtml(c.label)}">복사</button>
                </div>
              `
              )
              .join("")
          : `
            <div class="locked-code-box">
              <span>🔒 예약번호 · PNR · 바우처 번호 암호화 보호 중</span>
              <button class="copy-btn" data-focus-vault="1">해제하기</button>
            </div>
          `;

        const detailsHtml = t.details
          .map(
            (d) => `
            <div class="ticket-detail-item">
              <span>${escapeHtml(d.label)}</span>
              <span>${escapeHtml(d.value)}</span>
            </div>
          `
          )
          .join("");

        return `
          <article class="ticket-card" id="ticket-card-${t.id}">
            <div class="ticket-head type-${t.type}">
              <div>
                <div class="ticket-provider">${escapeHtml(t.provider)}</div>
                <h3 class="ticket-title">${escapeHtml(t.title)}</h3>
                <p class="ticket-sub">${escapeHtml(t.subtitle)}</p>
              </div>
              <span class="ticket-day-tag">DAY ${t.day}</span>
            </div>
            <div class="ticket-body">
              <div class="ticket-datetime">
                <span>📅 ${escapeHtml(t.date)}</span>
                <span class="mono">${escapeHtml(t.time)}</span>
              </div>
              <div class="ticket-codes">${codesHtml}</div>
              <div class="ticket-details-list">${detailsHtml}</div>
              ${t.alert ? `<div class="ticket-alert ${t.alertLevel || "info"}">📌 ${escapeHtml(t.alert)}</div>` : ""}
            </div>
          </article>
        `;
      })
      .join("");
  }

  function jumpToTicket(ticketId) {
    ticketDayFilter = "all";
    document.querySelectorAll("#ticketDayFilters .filter-chip").forEach((c) => {
      c.classList.toggle("active", c.dataset.tday === "all");
    });
    renderTickets();
    switchTab("tickets");
    setTimeout(() => {
      const card = document.getElementById(`ticket-card-${ticketId}`);
      if (card) {
        card.scrollIntoView({ behavior: "smooth", block: "center" });
        card.classList.add("highlight-pulse");
        setTimeout(() => card.classList.remove("highlight-pulse"), 2200);
      }
    }, 180);
  }

  function renderChecklist() {
    const ul = document.getElementById("checklistList");
    const prog = document.getElementById("checklistProgress");
    const bar = document.getElementById("checklistBarFill");
    if (!ul) return;

    const total = state.checklist.length;
    const done = state.checklist.filter((c) => c.done).length;
    prog.textContent = `${done} / ${total}`;
    bar.style.width = total ? `${Math.round((done / total) * 100)}%` : "0%";

    ul.innerHTML = state.checklist
      .map(
        (item) => `
        <li class="checklist-item ${item.done ? "done" : ""}">
          <label class="chk-label">
            <input type="checkbox" data-toggle-chk="${item.id}" ${item.done ? "checked" : ""} />
            <span class="pill-tag">${escapeHtml(item.category || "체크")}</span>
            <span class="chk-text">${escapeHtml(item.text)}</span>
          </label>
          <button class="chk-del" data-del-chk="${item.id}" title="삭제">&times;</button>
        </li>
      `
      )
      .join("");
  }

  // ================= DATE LOG ARCHIVE =================
  function renderDateLogs() {
    const grid = document.getElementById("dateLogGrid");
    if (!grid) return;

    // Summary stats
    const total = state.dateLogs.length;
    const revisit = state.dateLogs.filter((l) => l.revisit).length;
    const avg = total
      ? (state.dateLogs.reduce((acc, l) => acc + Number(l.rating || 5), 0) / total).toFixed(1)
      : "0.0";

    document.getElementById("statTotalLogs").textContent = `${total}곳`;
    document.getElementById("statRevisitLogs").textContent = `${revisit}곳`;
    document.getElementById("statAvgRating").textContent = `★ ${avg}`;

    const q = dateLogFilters.query.trim().toLowerCase();
    const list = [...state.dateLogs]
      .sort((a, b) => (b.date || "").localeCompare(a.date || ""))
      .filter((l) => {
        if (dateLogFilters.cat !== "all" && l.category !== dateLogFilters.cat) return false;
        if (q) {
          const hay = `${l.title} ${l.region} ${l.memo} ${l.favoriteMenu || ""}`.toLowerCase();
          if (!hay.includes(q)) return false;
        }
        return true;
      });

    if (!list.length) {
      grid.innerHTML = `<div class="card" style="padding:36px; text-align:center; grid-column:1/-1; color:var(--ink-muted);">기록된 데이트가 없습니다. '+ 새 데이트 기록하기'로 둘만의 추억을 남겨보세요 ♥</div>`;
      return;
    }

    grid.innerHTML = list
      .map((l) => {
        const stars = "★".repeat(Number(l.rating || 5)) + "☆".repeat(5 - Number(l.rating || 5));
        const photoHtml = l.photoUrl
          ? `<img src="${l.photoUrl}" alt="${escapeHtml(l.title)}" />`
          : `<span>${l.category === "카페/식사" ? "☕" : l.category === "산책/야경" ? "🌙" : "✈️"}</span>`;
        return `
          <article class="log-card">
            <div class="log-photo">${photoHtml}</div>
            <div class="log-body">
              <div class="log-top-meta">
                <span>📅 ${escapeHtml(l.date)} · 📍 ${escapeHtml(l.region)}</span>
                <span class="log-stars">${stars}</span>
              </div>
              <h3 class="log-title">${escapeHtml(l.title)}</h3>
              ${l.favoriteMenu ? `<div class="pill-tag" style="align-self:flex-start;">🍽️ ${escapeHtml(l.favoriteMenu)}</div>` : ""}
              <p class="log-memo">${escapeHtml(l.memo)}</p>
              <div class="log-footer">
                <div>
                  <span class="pill-tag area">${escapeHtml(l.category)}</span>
                  ${l.revisit ? `<span class="pill-tag" style="background:var(--accent-coral-soft); color:var(--accent-coral);">♥ 또 가고 싶은 곳</span>` : ""}
                </div>
                <button class="stop-action-btn" data-del-log="${l.id}">삭제</button>
              </div>
            </div>
          </article>
        `;
      })
      .join("");
  }

  // ================= FUTURE TRIPS =================
  function renderFutureTrips() {
    const grid = document.getElementById("futureTripsGrid");
    if (!grid) return;

    grid.innerHTML = state.futureTrips
      .map(
        (ft) => `
        <article class="future-card">
          <div class="future-top">
            <span class="future-emoji">${escapeHtml(ft.emoji || "✈️")}</span>
            <button class="pill-tag" data-cycle-ft="${ft.id}" title="클릭해서 상태 변경" style="cursor:pointer; border:none;">
              ${escapeHtml(ft.status)} ↻
            </button>
          </div>
          <h4>${escapeHtml(ft.destination)}</h4>
          <div class="future-season">🗓️ ${escapeHtml(ft.season)}</div>
          <p class="future-theme">${escapeHtml(ft.theme)}</p>
          <div style="margin-top:auto; padding-top:8px; display:flex; justify-content:flex-end;">
            <button class="stop-action-btn" data-del-ft="${ft.id}">삭제</button>
          </div>
        </article>
      `
      )
      .join("");
  }

  // ================= MODALS =================
  function openModal(id) {
    const el = document.getElementById(id);
    if (el) {
      el.classList.add("open");
      el.setAttribute("aria-hidden", "false");
    }
  }

  function closeModal(id) {
    const el = document.getElementById(id);
    if (el) {
      el.classList.remove("open");
      el.setAttribute("aria-hidden", "true");
    }
  }

  function openAddStopModal(prefill = null, editId = null) {
    const form = document.getElementById("formAddStop");
    form.reset();
    document.getElementById("stopEditId").value = editId || "";
    document.getElementById("modalStopTitle").textContent = editId ? "일정 수정" : "새 일정 추가";

    if (prefill) {
      document.getElementById("stopDay").value = String(prefill.day || 1);
      document.getElementById("stopCategory").value = prefill.category || "spot";
      document.getElementById("stopTime").value = prefill.time || "14:00";
      document.getElementById("stopEndTime").value = prefill.endTime || "";
      document.getElementById("stopTitle").value = prefill.title || "";
      document.getElementById("stopLocation").value = prefill.locationName || "";
      document.getElementById("stopCoords").value = prefill.lat && prefill.lng ? `${prefill.lat}, ${prefill.lng}` : "";
      document.getElementById("stopTransit").value = prefill.transitToNext || "";
      document.getElementById("stopNotes").value = prefill.notes || "";
    } else if (selectedDay !== "all") {
      document.getElementById("stopDay").value = String(selectedDay);
    }

    openModal("modalAddStop");
  }

  function addRestaurantToPlan(restId) {
    const r = state.restaurants.find((item) => item.id === restId);
    if (!r) return;
    openAddStopModal({
      day: r.recommendedDay || 1,
      category: "food",
      time: r.recommendedDay === 2 ? "13:30" : "19:00",
      endTime: r.recommendedDay === 2 ? "14:45" : "20:30",
      title: `${r.name} (${r.categoryLabel})`,
      locationName: r.nameJp ? `${r.name} · ${r.nameJp}` : r.name,
      lat: r.lat,
      lng: r.lng,
      notes: `대표 메뉴: ${r.signature} | ${r.price} | ${r.tip}`
    });
  }

  function openDateLogFromStop(stopId) {
    const s = state.itinerary.find((item) => item.id === stopId);
    if (!s) return;
    const dayToDate = { 1: "2026-12-02", 2: "2026-12-03", 3: "2026-12-04" };
    document.getElementById("formAddDateLog").reset();
    document.getElementById("logTitle").value = s.title;
    document.getElementById("logDate").value = dayToDate[s.day] || "2026-12-02";
    document.getElementById("logRegion").value = `일본 도쿄 (${s.locationName})`;
    document.getElementById("logCategory").value = s.category === "food" ? "카페/식사" : "여행/나들이";
    openModal("modalAddDateLog");
  }

  function resizeImageFile(file) {
    return new Promise((resolve) => {
      if (!file) return resolve("");
      const reader = new FileReader();
      reader.onload = (e) => {
        const img = new Image();
        img.onload = () => {
          const maxW = 900;
          const scale = Math.min(1, maxW / img.width);
          const canvas = document.createElement("canvas");
          canvas.width = Math.round(img.width * scale);
          canvas.height = Math.round(img.height * scale);
          const ctx = canvas.getContext("2d");
          ctx.drawImage(img, 0, 0, canvas.width, canvas.height);
          resolve(canvas.toDataURL("image/jpeg", 0.78));
        };
        img.onerror = () => resolve("");
        img.src = e.target.result;
      };
      reader.onerror = () => resolve("");
      reader.readAsDataURL(file);
    });
  }

  function syncDayPills() {
    document.querySelectorAll("#dayFilterGroup .day-pill").forEach((btn) => {
      btn.classList.toggle("active", btn.dataset.day === String(selectedDay));
    });
  }

  // Expose popup callbacks safely
  window.__jumpToTicket = jumpToTicket;
  window.__addRestaurantToPlan = addRestaurantToPlan;

  // ================= EVENT BINDING =================
  function bindEvents() {
    // Brand logo -> home tab
    document.getElementById("brandTrigger").addEventListener("click", () => switchTab("tokyo"));

    // Top nav tabs
    document.querySelectorAll(".nav-btn").forEach((btn) => {
      btn.addEventListener("click", () => switchTab(btn.dataset.tab));
    });

    // Cross-tab links
    document.querySelectorAll("[data-switch-tab]").forEach((btn) => {
      btn.addEventListener("click", () => switchTab(btn.dataset.switchTab));
    });

    // Hero quick stat chips -> jump to ticket
    document.querySelectorAll(".stat-chip[data-jump-ticket]").forEach((chip) => {
      chip.addEventListener("click", () => jumpToTicket(chip.dataset.jumpTicket));
    });

    // Day filter buttons on map
    document.getElementById("dayFilterGroup").addEventListener("click", (e) => {
      const btn = e.target.closest(".day-pill");
      if (!btn) return;
      selectedDay = btn.dataset.day === "all" ? "all" : Number(btn.dataset.day);
      syncDayPills();
      renderMap(true);
      renderTimeline();
      renderNearbyQuickList();
    });

    // Map controls
    document.getElementById("toggleMapRestaurants").addEventListener("change", (e) => {
      showMapRestaurants = e.target.checked;
      renderMap(false);
    });

    document.getElementById("btnFocusHotel").addEventListener("click", () => {
      const hotel = state.trips[0].hotel;
      if (map) {
        map.flyTo([hotel.lat, hotel.lng], 15, { duration: 0.7 });
        showToast("🏨 신주쿠 그란벨 호텔 주변 도보권 맛집을 확인해보세요!");
      }
    });

    document.getElementById("btnFitBounds").addEventListener("click", () => {
      renderMap(true);
    });

    // Nearby quick list delegation
    document.getElementById("nearbyQuickList").addEventListener("click", (e) => {
      const addBtn = e.target.closest("[data-quick-add-rest]");
      if (addBtn) {
        e.stopPropagation();
        addRestaurantToPlan(addBtn.dataset.quickAddRest);
        return;
      }
      const card = e.target.closest("[data-focus-rest]");
      if (card) {
        focusRestaurantOnMap(card.dataset.focusRest);
      }
    });

    // Timeline delegation
    document.getElementById("itineraryTimeline").addEventListener("click", (e) => {
      const chk = e.target.closest("[data-toggle-done]");
      if (chk) {
        e.stopPropagation();
        const stop = state.itinerary.find((s) => s.id === chk.dataset.toggleDone);
        if (stop) {
          stop.done = chk.checked;
          saveState();
          renderTimeline();
        }
        return;
      }

      const ticketBtn = e.target.closest("[data-jump-ticket]");
      if (ticketBtn) {
        e.stopPropagation();
        jumpToTicket(ticketBtn.dataset.jumpTicket);
        return;
      }

      const logBtn = e.target.closest("[data-log-from-stop]");
      if (logBtn) {
        e.stopPropagation();
        openDateLogFromStop(logBtn.dataset.logFromStop);
        return;
      }

      const editBtn = e.target.closest("[data-edit-stop]");
      if (editBtn) {
        e.stopPropagation();
        const stop = state.itinerary.find((s) => s.id === editBtn.dataset.editStop);
        if (stop) openAddStopModal(stop, stop.id);
        return;
      }

      const delBtn = e.target.closest("[data-del-stop]");
      if (delBtn) {
        e.stopPropagation();
        if (confirm("이 일정을 삭제할까요?")) {
          state.itinerary = state.itinerary.filter((s) => s.id !== delBtn.dataset.delStop);
          saveState();
          renderTimeline();
          renderMap(false);
          showToast("일정이 삭제되었습니다.");
        }
        return;
      }

      const card = e.target.closest(".stop-card");
      if (card) {
        focusOnStop(card.dataset.stopId);
      }
    });

    // Add stop modal
    document.getElementById("btnOpenAddStop").addEventListener("click", () => openAddStopModal());
    document.getElementById("stopAreaPreset").addEventListener("change", (e) => {
      if (e.target.value) {
        document.getElementById("stopCoords").value = e.target.value.replace(",", ", ");
      }
    });

    document.getElementById("formAddStop").addEventListener("submit", (e) => {
      e.preventDefault();
      const editId = document.getElementById("stopEditId").value;
      const coordStr = document.getElementById("stopCoords").value.trim();
      let lat = 35.6961;
      let lng = 139.7044;
      if (coordStr.includes(",")) {
        const parts = coordStr.split(",").map((n) => parseFloat(n.trim()));
        if (!isNaN(parts[0]) && !isNaN(parts[1])) {
          lat = parts[0];
          lng = parts[1];
        }
      }

      const payload = {
        day: Number(document.getElementById("stopDay").value),
        category: document.getElementById("stopCategory").value,
        time: document.getElementById("stopTime").value,
        endTime: document.getElementById("stopEndTime").value,
        title: document.getElementById("stopTitle").value.trim(),
        locationName: document.getElementById("stopLocation").value.trim(),
        lat,
        lng,
        transitToNext: document.getElementById("stopTransit").value.trim(),
        notes: document.getElementById("stopNotes").value.trim()
      };

      if (editId) {
        const idx = state.itinerary.findIndex((s) => s.id === editId);
        if (idx !== -1) {
          state.itinerary[idx] = { ...state.itinerary[idx], ...payload };
        }
        showToast("일정이 수정되었습니다!");
      } else {
        state.itinerary.push({
          id: "stop-" + Date.now(),
          badge: "직접추가",
          done: false,
          ...payload
        });
        showToast("새 일정이 동선에 추가되었습니다!");
      }

      saveState();
      closeModal("modalAddStop");
      renderTimeline();
      renderMap(false);
    });

    // Restaurant filters
    document.getElementById("restAreaFilters").addEventListener("click", (e) => {
      const btn = e.target.closest(".filter-chip");
      if (!btn) return;
      restFilters.area = btn.dataset.area;
      document.querySelectorAll("#restAreaFilters .filter-chip").forEach((c) => c.classList.toggle("active", c === btn));
      renderRestaurants();
    });

    document.getElementById("restCatFilters").addEventListener("click", (e) => {
      const btn = e.target.closest(".filter-chip");
      if (!btn) return;
      restFilters.cat = btn.dataset.cat;
      document.querySelectorAll("#restCatFilters .filter-chip").forEach((c) => c.classList.toggle("active", c === btn));
      renderRestaurants();
    });

    document.getElementById("restSearchInput").addEventListener("input", (e) => {
      restFilters.query = e.target.value;
      renderRestaurants();
    });

    document.getElementById("filterUserListOnly").addEventListener("change", (e) => {
      restFilters.userListOnly = e.target.checked;
      renderRestaurants();
    });

    document.getElementById("filterSavedOnly").addEventListener("change", (e) => {
      restFilters.savedOnly = e.target.checked;
      renderRestaurants();
    });

    // Restaurant grid actions
    document.getElementById("restaurantGrid").addEventListener("click", (e) => {
      const heart = e.target.closest("[data-toggle-save]");
      if (heart) {
        const r = state.restaurants.find((item) => item.id === heart.dataset.toggleSave);
        if (r) {
          r.saved = !r.saved;
          saveState();
          renderRestaurants();
          renderNearbyQuickList();
          renderMap(false);
          showToast(r.saved ? `❤️ ${r.name} 찜 완료!` : `${r.name} 찜 해제`);
        }
        return;
      }

      const mapBtn = e.target.closest("[data-map-rest]");
      if (mapBtn) {
        focusRestaurantOnMap(mapBtn.dataset.mapRest);
        return;
      }

      const addBtn = e.target.closest("[data-add-rest-to-plan]");
      if (addBtn) {
        addRestaurantToPlan(addBtn.dataset.addRestToPlan);
      }
    });

    // Add Custom Restaurant
    document.getElementById("btnOpenAddRestaurant").addEventListener("click", () => {
      document.getElementById("formAddRestaurant").reset();
      openModal("modalAddRestaurant");
    });

    document.getElementById("formAddRestaurant").addEventListener("submit", (e) => {
      e.preventDefault();
      const area = document.getElementById("restArea").value;
      const cat = document.getElementById("restCat").value;
      const baseCoords = AREA_DEFAULT_COORDS[area] || [35.695, 139.702];
      // Slight jitter so pins don't overlap identically
      const lat = Number((baseCoords[0] + (Math.random() - 0.5) * 0.003).toFixed(5));
      const lng = Number((baseCoords[1] + (Math.random() - 0.5) * 0.003).toFixed(5));

      state.restaurants.unshift({
        id: "r-custom-" + Date.now(),
        name: document.getElementById("restName").value.trim(),
        nameJp: "",
        area,
        areaLabel: AREA_LABELS[area] || area,
        category: cat,
        categoryLabel: CAT_LABELS[cat] || cat,
        rating: 4.5,
        price: document.getElementById("restPrice").value.trim() || "¥1,500~3,000",
        hours: document.getElementById("restHours").value.trim() || "확인 필요",
        distanceNote: `${AREA_LABELS[area]} (직접 추가)`,
        signature: document.getElementById("restSignature").value.trim(),
        tip: document.getElementById("restTip").value.trim() || "직접 추가한 가고 싶은 맛집",
        recommendedDay: area === "shinjuku" ? 1 : 2,
        lat,
        lng,
        saved: true
      });

      saveState();
      updateNavBadges();
      renderRestaurants();
      renderNearbyQuickList();
      renderMap(false);
      closeModal("modalAddRestaurant");
      showToast("🍜 새 맛집이 지도와 목록에 추가되었습니다!");
    });

    // Tickets tab filters & copy
    document.getElementById("ticketDayFilters").addEventListener("click", (e) => {
      const btn = e.target.closest(".filter-chip");
      if (!btn) return;
      ticketDayFilter = btn.dataset.tday;
      document.querySelectorAll("#ticketDayFilters .filter-chip").forEach((c) => c.classList.toggle("active", c === btn));
      renderTickets();
    });

    document.getElementById("ticketsGrid").addEventListener("click", (e) => {
      const copyBtn = e.target.closest("[data-copy-val]");
      if (copyBtn) {
        copyToClipboard(copyBtn.dataset.copyVal, copyBtn.dataset.copyLabel);
        return;
      }
      const focusVault = e.target.closest("[data-focus-vault]");
      if (focusVault) {
        const input = document.getElementById("vaultPinInput");
        if (input) {
          input.scrollIntoView({ behavior: "smooth", block: "center" });
          input.focus();
        }
      }
    });

    // Ticket Vault PIN unlock / lock
    document.getElementById("vaultUnlockForm").addEventListener("submit", async (e) => {
      e.preventDefault();
      const input = document.getElementById("vaultPinInput");
      const btn = document.getElementById("vaultSubmitBtn");
      const remember = document.getElementById("vaultRememberDevice").checked;
      const pin = input.value.trim();
      if (!pin) return;
      btn.disabled = true;
      btn.textContent = "확인 중...";
      const ok = await tryUnlockVault(pin, remember, false);
      btn.disabled = false;
      btn.textContent = "잠금 해제";
      if (ok) input.value = "";
    });

    document.getElementById("vaultLockBtn").addEventListener("click", () => lockVault());

    // Checklist
    document.getElementById("checklistAddForm").addEventListener("submit", (e) => {
      e.preventDefault();
      const input = document.getElementById("checklistNewInput");
      const text = input.value.trim();
      if (!text) return;
      state.checklist.push({ id: "chk-" + Date.now(), category: "직접추가", text, done: false });
      input.value = "";
      saveState();
      renderChecklist();
    });

    document.getElementById("checklistList").addEventListener("click", (e) => {
      const chk = e.target.closest("[data-toggle-chk]");
      if (chk) {
        const item = state.checklist.find((c) => c.id === chk.dataset.toggleChk);
        if (item) {
          item.done = chk.checked;
          saveState();
          renderChecklist();
        }
        return;
      }
      const del = e.target.closest("[data-del-chk]");
      if (del) {
        state.checklist = state.checklist.filter((c) => c.id !== del.dataset.delChk);
        saveState();
        renderChecklist();
      }
    });

    // Date Log Archive
    document.getElementById("btnOpenAddDateLog").addEventListener("click", () => {
      document.getElementById("formAddDateLog").reset();
      document.getElementById("logDate").value = new Date().toISOString().slice(0, 10);
      openModal("modalAddDateLog");
    });

    document.getElementById("formAddDateLog").addEventListener("submit", async (e) => {
      e.preventDefault();
      const fileInput = document.getElementById("logPhotoFile");
      const photoUrl = fileInput.files[0] ? await resizeImageFile(fileInput.files[0]) : "";

      state.dateLogs.unshift({
        id: "log-" + Date.now(),
        title: document.getElementById("logTitle").value.trim(),
        date: document.getElementById("logDate").value,
        region: document.getElementById("logRegion").value.trim(),
        category: document.getElementById("logCategory").value,
        rating: Number(document.getElementById("logRating").value),
        favoriteMenu: document.getElementById("logMenu").value.trim(),
        memo: document.getElementById("logMemo").value.trim(),
        revisit: document.getElementById("logRevisit").checked,
        photoUrl
      });

      saveState();
      updateNavBadges();
      renderDateLogs();
      closeModal("modalAddDateLog");
      switchTab("datelog");
      showToast("💕 데이트 추억이 기록되었습니다!");
    });

    document.getElementById("dateLogSearch").addEventListener("input", (e) => {
      dateLogFilters.query = e.target.value;
      renderDateLogs();
    });

    document.getElementById("dateLogCatFilters").addEventListener("click", (e) => {
      const btn = e.target.closest(".filter-chip");
      if (!btn) return;
      dateLogFilters.cat = btn.dataset.lcat;
      document.querySelectorAll("#dateLogCatFilters .filter-chip").forEach((c) => c.classList.toggle("active", c === btn));
      renderDateLogs();
    });

    document.getElementById("dateLogGrid").addEventListener("click", (e) => {
      const del = e.target.closest("[data-del-log]");
      if (del && confirm("이 데이트 기록을 삭제할까요?")) {
        state.dateLogs = state.dateLogs.filter((l) => l.id !== del.dataset.delLog);
        saveState();
        updateNavBadges();
        renderDateLogs();
        showToast("기록이 삭제되었습니다.");
      }
    });

    // Future trips
    document.getElementById("btnOpenAddFutureTrip").addEventListener("click", () => {
      document.getElementById("formAddFutureTrip").reset();
      openModal("modalAddFutureTrip");
    });

    document.getElementById("formAddFutureTrip").addEventListener("submit", (e) => {
      e.preventDefault();
      state.futureTrips.push({
        id: "ft-" + Date.now(),
        destination: document.getElementById("ftDestination").value.trim(),
        emoji: document.getElementById("ftEmoji").value.trim() || "✈️",
        season: document.getElementById("ftSeason").value.trim(),
        status: document.getElementById("ftStatus").value,
        theme: document.getElementById("ftTheme").value.trim()
      });
      saveState();
      renderFutureTrips();
      closeModal("modalAddFutureTrip");
      showToast("✈️ 다음 여행 버킷리스트에 추가되었습니다!");
    });

    document.getElementById("futureTripsGrid").addEventListener("click", (e) => {
      const cycle = e.target.closest("[data-cycle-ft]");
      if (cycle) {
        const order = ["아이디어", "버킷리스트", "계획중"];
        const ft = state.futureTrips.find((item) => item.id === cycle.dataset.cycleFt);
        if (ft) {
          ft.status = order[(order.indexOf(ft.status) + 1) % order.length];
          saveState();
          renderFutureTrips();
        }
        return;
      }
      const del = e.target.closest("[data-del-ft]");
      if (del && confirm("이 여행 계획을 삭제할까요?")) {
        state.futureTrips = state.futureTrips.filter((item) => item.id !== del.dataset.delFt);
        saveState();
        renderFutureTrips();
      }
    });

    // Modal close buttons & backdrop click
    document.querySelectorAll("[data-close-modal]").forEach((btn) => {
      btn.addEventListener("click", () => closeModal(btn.dataset.closeModal));
    });
    document.querySelectorAll(".modal-backdrop").forEach((backdrop) => {
      backdrop.addEventListener("click", (e) => {
        if (e.target === backdrop) closeModal(backdrop.id);
      });
    });

    // Export / Import JSON backup
    document.getElementById("btnExportData").addEventListener("click", () => {
      const blob = new Blob([JSON.stringify(state, null, 2)], { type: "application/json" });
      const url = URL.createObjectURL(blob);
      const a = document.createElement("a");
      a.href = url;
      a.download = `couple-travel-backup-${new Date().toISOString().slice(0, 10)}.json`;
      a.click();
      URL.revokeObjectURL(url);
      showToast("💾 여행 & 데이트 기록이 백업 파일로 저장되었습니다!");
    });

    document.getElementById("inputImportData").addEventListener("change", (e) => {
      const file = e.target.files[0];
      if (!file) return;
      const reader = new FileReader();
      reader.onload = (ev) => {
        try {
          const imported = JSON.parse(ev.target.result);
          if (imported && imported.itinerary && imported.restaurants) {
            state = imported;
            saveState();
            renderAll();
            showToast("📂 백업 데이터를 성공적으로 불러왔습니다!");
          } else {
            showToast("올바른 백업 파일 형식이 아닙니다.");
          }
        } catch (err) {
          showToast("파일을 읽는 중 오류가 발생했습니다.");
        }
      };
      reader.readAsText(file);
      e.target.value = "";
    });
  }

  function renderAll() {
    updateDDayBadge();
    updateNavBadges();
    renderTimeline();
    renderNearbyQuickList();
    renderRestaurants();
    renderTickets();
    renderChecklist();
    renderDateLogs();
    renderFutureTrips();
    if (map) renderMap(true);
  }

  // ================= BOOT =================
  document.addEventListener("DOMContentLoaded", async () => {
    initMap();
    bindEvents();
    updateVaultBannerUI();
    renderAll();

    // Auto-unlock if PIN was previously remembered on this device/session
    try {
      const savedPin = sessionStorage.getItem(VAULT_SESSION_KEY) || localStorage.getItem(VAULT_DEVICE_KEY);
      if (savedPin) {
        await tryUnlockVault(savedPin, Boolean(localStorage.getItem(VAULT_DEVICE_KEY)), true);
      }
    } catch (_) {}
  });
})();
