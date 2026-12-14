// GW231123 waveform on the sphere, standalone page (task t15), from the t11 slide gw231123-sphere.
// Two views of one sphere of viewing directions, turned together: left, gray level from |h|; right, each cell coloured
// by f, the share of the power available in that direction that H1-L1 record at the sample's sky position and
// polarisation angle psi, f = rho^2(psi) / (rho^2(psi) + rho^2(psi + pi/4)). Directions: the source's L frame at
// f_ref = 10 Hz. Each tile has h_+, h_x; a bar is along the stretch axis cos(psi) e_theta + sin(psi) e_phi,
// psi = (1/2) atan2(h_x, h_+), length proportional to |h|. Yellow circle: the maximum-likelihood direction; red circle:
// the selected direction (a click on either sphere). Right panel: the selected tile's h_+ against h_x and its whitened
// H1, L1 model strain; dashed: the H1 and L1 directions (F+, Fx) in the h_+, h_x plane. Above the selected direction, faint: Hanford and Livingston, each as its two arms.
// The arms are fixed in the local frame (e_theta, e_phi, N) of the viewing direction: at max L that is their actual
// orientation at the event (S1/compute_f.py, checked against bilby's F+, Fx); at another tile, the observer is moved
// there with the same sky position and psi, as in the per-tile strain and f, so the arms move with the local frame. Data: window.gw231123_data (assets/data.js), gw231123_f (f.js), gw231123_tiles (tiles.js).
(function () {
  "use strict";

  var VIEWS = [{ cx: 330, cy: 500, r: 290, f: false }, { cx: 970, cy: 500, r: 290, f: true }];
  var BAR = 46;                  // bar length at |h| = 1, slide px
  var FPS = 24, HOLD = 24;       // data frames per second, about 1/41 of real time; frames held at the end
  var H_MIN = 0.03, SH_MAX = 0.36;   // gray level 1 - SH_MAX * s, s = 1 + log|h| / log(1 / H_MIN), clipped to 0..1
  var GROW = 1.04;               // cells drawn this much larger about their tile, to cover the seams between them
  var BASE = "#ebebeb";
  var RED = "#d00000", YEL = "#ffcc00";
  var HL_R = 24, HL_W = 4;       // circle radius and width, slide px
  var PICK_MOVE = 6, PICK_R = 24;
  var LX0 = 1430, LX1 = 1830, LY0 = 150, LY1 = 550;            // Lissajous box
  var PX0 = 1440, PX1 = 1880;                                  // traces: horizontal extent
  var ROWS = [{ ifo: "H1", k: 0, top: 640, bot: 790 }, { ifo: "L1", k: 1, top: 830, bot: 980 }];

  var D, n, frames, FV, FCOL, SNR, TL, LISS, TD, DET, DSCALE;
  var Tx, Ty, Tz, Px, Py, Nx, Ny, Nz, XU, YU, Z, TX, TY, PX, PY, H, order;
  var VN = 0, VSU = null, VZ = null, table = null, grays = null;
  var yaw0 = 0, pitch0 = 0, yaw = 0, pitch = 0, dirty = true;
  var sel = 0, panel = null, ARMS = null;
  var DET_L = 0.2, DET_DX = 55, DET_DY = 85;   // arm length (sphere radii); corners this far left/right of and above the point (px)
  var DCOL = { H1: "#e03c31", L1: "#1f6fd1" }, DNAME = { H1: "Hanford", L1: "Livingston" };

  function b64(s) {
    var raw = atob(s), bytes = new Uint8Array(raw.length);
    for (var b = 0; b < raw.length; b++) bytes[b] = raw.charCodeAt(b);
    return new Int16Array(bytes.buffer);
  }

  function load() {
    D = window.gw231123_data;
    n = D.nTiles;
    frames = b64(D.frames.join('').replace(/-/g, '+').replace(/_/g, '/'));
    var Fd = window.gw231123_f, T = window.gw231123_tiles;
    FV = Fd.f; SNR = Fd.snr; ARMS = Fd.armsLocal;
    FCOL = FV.map(function (v) {
      var q = Math.round((Fd.cmap.length - 1) * Math.max(0, Math.min(1, (v - Fd.vmin) / (Fd.vmax - Fd.vmin))));
      return Fd.cmap[q];
    });
    TL = T.tLiss; LISS = b64(T.liss); TD = T.tDet; DET = b64(T.det); DSCALE = T.detScale / 32767;
    function F() { return new Float32Array(n); }
    Tx = F(); Ty = F(); Tz = F(); Px = F(); Py = F(); Nx = F(); Ny = F(); Nz = F();
    XU = F(); YU = F(); Z = F(); TX = F(); TY = F(); PX = F(); PY = F(); H = F();
    order = new Uint16Array(n);
    for (var i = 0; i < n; i++) {
      var ct = Math.cos(D.theta[i]), st = Math.sin(D.theta[i]), cp = Math.cos(D.phi[i]), sp = Math.sin(D.phi[i]);
      Nx[i] = st * cp; Ny[i] = st * sp; Nz[i] = ct;
      Tx[i] = ct * cp; Ty[i] = ct * sp; Tz[i] = -st;
      Px[i] = -sp; Py[i] = cp;
      order[i] = i;
    }
    var m = D.maxL;
    pitch0 = -D.theta[m];
    yaw0 = Math.atan2(-Math.cos(D.phi[m]), -Math.sin(D.phi[m]));
    table = new Uint8ClampedArray(1025);
    for (var q = 0; q <= 1024; q++) {
      var s = q === 0 ? 0 : 1 + Math.log(q / 1024) / Math.log(1 / H_MIN);
      table[q] = 255 * (1 - SH_MAX * Math.max(0, Math.min(1, s)));
    }
    grays = [];
    for (var g = 0; g < 256; g++) grays.push("rgb(" + g + "," + g + "," + g + ")");
    VN = D.verts.length / 3;
    VSU = new Float32Array(2 * VN); VZ = new Float32Array(VN);
  }

  // ---- camera: v = Rx(pitch) Rz(yaw) p; depth = v_z; screen coordinates in units of the radius ----
  function byDepth(a, b) { return Z[a] - Z[b]; }
  function reproject() {
    var cyw = Math.cos(yaw), syw = Math.sin(yaw), cpi = Math.cos(pitch), spi = Math.sin(pitch);
    for (var j = 0; j < n; j++) {
      var y1 = Nx[j] * syw + Ny[j] * cyw;
      XU[j] = Nx[j] * cyw - Ny[j] * syw;
      YU[j] = -(y1 * cpi - Nz[j] * spi);
      Z[j] = y1 * spi + Nz[j] * cpi;
      y1 = Tx[j] * syw + Ty[j] * cyw;
      TX[j] = Tx[j] * cyw - Ty[j] * syw;
      TY[j] = -(y1 * cpi - Tz[j] * spi);
      y1 = Px[j] * syw + Py[j] * cyw;
      PX[j] = Px[j] * cyw - Py[j] * syw;
      PY[j] = -y1 * cpi;
    }
    order.sort(byDepth);
    for (var v = 0; v < VN; v++) {
      var vx = D.verts[3 * v], vy = D.verts[3 * v + 1], vz = D.verts[3 * v + 2];
      var y2 = vx * syw + vy * cyw, sx = vx * cyw - vy * syw, sy = -(y2 * cpi - vz * spi), z2 = y2 * spi + vz * cpi;
      if (z2 < 0) { var k = 1 / Math.hypot(sx, sy); sx *= k; sy *= k; }   // behind the sphere: on its edge
      VSU[2 * v] = sx; VSU[2 * v + 1] = sy; VZ[v] = z2;
    }
    dirty = false;
  }

  // a 3D point of the source frame on the screen of view V: [x, y, depth]
  function proj(V, p) {
    var cyw = Math.cos(yaw), syw = Math.sin(yaw), cpi = Math.cos(pitch), spi = Math.sin(pitch);
    var y1 = p[0] * syw + p[1] * cyw;
    return [V.cx + V.r * (p[0] * cyw - p[1] * syw), V.cy - V.r * (y1 * cpi - p[2] * spi), y1 * spi + p[2] * cpi];
  }
  function drawDetectors(ctx, V) {
    // corners placed on the screen above the selected direction; the arms are the 3D arm vectors seen by the camera
    var j = sel;
    if (Z[j] < 0) return;
    var X0 = V.cx + V.r * XU[j], Y0 = V.cy + V.r * YU[j], O = proj(V, [0, 0, 0]);
    ["H1", "L1"].forEach(function (d, q) {
      var C = [X0 + (q === 0 ? -1 : 1) * DET_DX, Y0 - DET_DY];
      ctx.globalAlpha = 0.5;
      ctx.strokeStyle = DCOL[d]; ctx.lineWidth = 6; ctx.lineCap = "round"; ctx.lineJoin = "round";
      ctx.beginPath();
      [ARMS[d][0], null, ARMS[d][1]].forEach(function (a, i) {
        if (a === null) { ctx.lineTo(C[0], C[1]); return; }
        var v = [0, 0, 0], e = [[Tx[j], Ty[j], Tz[j]], [Px[j], Py[j], 0], [Nx[j], Ny[j], Nz[j]]];
        for (var q = 0; q < 3; q++) for (var r = 0; r < 3; r++) v[r] += DET_L * a[q] * e[q][r];
        var P = proj(V, v), x = C[0] + P[0] - O[0], y = C[1] + P[1] - O[1];
        if (i === 0) ctx.moveTo(x, y); else ctx.lineTo(x, y);
      });
      ctx.stroke();
      ctx.fillStyle = DCOL[d];
      ctx.beginPath(); ctx.arc(C[0], C[1], 5, 0, 2 * Math.PI); ctx.fill();
      ctx.globalAlpha = 0.75;
      ctx.font = "bold 18px Arial, Helvetica, sans-serif"; ctx.textAlign = "center";
      ctx.lineWidth = 4; ctx.strokeStyle = "#fff"; ctx.strokeText(DNAME[d], C[0], C[1] - 12);
      ctx.fillText(DNAME[d], C[0], C[1] - 12);
      ctx.textAlign = "left";
      ctx.globalAlpha = 1;
    });
  }

  function loadFrame(f) {
    var off = f * n * 2;
    for (var i = 0; i < n; i++) {
      var a = frames[off + 2 * i], b = frames[off + 2 * i + 1];
      H[i] = Math.sqrt(a * a + b * b) / 32767;
    }
  }

  function drawSphere(ctx, V, f) {
    var cx = V.cx, cy = V.cy, R = V.r;
    ctx.fillStyle = BASE;
    ctx.beginPath(); ctx.arc(cx, cy, R, 0, 2 * Math.PI); ctx.fill();
    for (var i = 0; i < n; i++) {
      var j = order[i], cell = D.cells[j], m = cell.length, any = false;
      for (var k = 0; k < m; k++) if (VZ[cell[k]] >= 0) { any = true; break; }
      if (!any) continue;
      ctx.fillStyle = V.f ? FCOL[j] : grays[table[Math.min(1024, Math.round(H[j] * 1024))]];
      ctx.beginPath();
      var xj = cx + R * XU[j], yj = cy + R * YU[j];
      for (k = 0; k < m; k++) {
        var x = xj + GROW * (cx + R * VSU[2 * cell[k]] - xj), y = yj + GROW * (cy + R * VSU[2 * cell[k] + 1] - yj);
        if (k === 0) ctx.moveTo(x, y); else ctx.lineTo(x, y);
      }
      ctx.closePath(); ctx.fill();
    }
    ctx.globalAlpha = 0.35; ctx.strokeStyle = "#000"; ctx.lineWidth = 2;
    ctx.beginPath(); ctx.arc(cx, cy, R, 0, 2 * Math.PI); ctx.stroke();
    ctx.globalAlpha = 1;
    // bars
    var off = f * n * 2, half = 0.5 * BAR;
    ctx.lineCap = "round";
    for (i = 0; i < n; i++) {
      j = order[i];
      if (Z[j] < 0) continue;
      var psi = 0.5 * Math.atan2(frames[off + 2 * j + 1], frames[off + 2 * j]), c = Math.cos(psi), s = Math.sin(psi);
      var u = H[j], dx = half * u * (c * TX[j] + s * PX[j]), dy = half * u * (c * TY[j] + s * PY[j]);
      var w = (1.2 + 2.3 * u) * (0.7 + 0.3 * Z[j]), X = cx + R * XU[j], Y = cy + R * YU[j];
      ctx.globalAlpha = 0.55 + 0.45 * Z[j];
      if (V.f) {
        ctx.strokeStyle = "#000"; ctx.lineWidth = w + 2.2;
        ctx.beginPath(); ctx.moveTo(X - dx, Y - dy); ctx.lineTo(X + dx, Y + dy); ctx.stroke();
      }
      ctx.strokeStyle = V.f ? "#fff" : "#000"; ctx.lineWidth = w;
      ctx.beginPath(); ctx.moveTo(X - dx, Y - dy); ctx.lineTo(X + dx, Y + dy); ctx.stroke();
    }
    ctx.globalAlpha = 1;
    // circles: maximum likelihood (yellow, labelled) and the selected direction (red)
    function circle(j, col, r) {
      if (Z[j] < 0) return;
      var X = cx + R * XU[j], Y = cy + R * YU[j];
      ctx.beginPath();
      for (var q = 0; q < 48; q++) {
        var a = 2 * Math.PI * q / 48, ca = Math.cos(a), sa = Math.sin(a);
        var x = X + r * (ca * TX[j] + sa * PX[j]), y = Y + r * (ca * TY[j] + sa * PY[j]);
        if (q === 0) ctx.moveTo(x, y); else ctx.lineTo(x, y);
      }
      ctx.closePath();
      ctx.strokeStyle = "#000"; ctx.lineWidth = HL_W + 2.5; ctx.stroke();
      ctx.strokeStyle = col; ctx.lineWidth = HL_W; ctx.stroke();
    }
    circle(D.maxL, YEL, HL_R);
    circle(sel, RED, sel === D.maxL ? HL_R + 7 : HL_R);
    if (Z[D.maxL] >= 0) {
      var mx = cx + R * XU[D.maxL] + HL_R + 4, my = cy + R * YU[D.maxL] - HL_R - 2;
      ctx.font = "bold 24px Arial, Helvetica, sans-serif";
      ctx.lineWidth = 5; ctx.strokeStyle = "#fff"; ctx.lineJoin = "round";
      ctx.strokeText("max L", mx, my);
      ctx.fillStyle = "#000"; ctx.fillText("max L", mx, my);
    }
  }

  // ---- right panel: the selected tile, drawn once per selection ----
  function buildPanel() {
    panel = document.createElement("canvas");
    panel.width = 3840; panel.height = 2160;
    var c = panel.getContext("2d");
    c.setTransform(2, 0, 0, 2, 0, 0);
    var nl = TL.length, base = sel * nl * 2, amax = 0, i;
    for (i = 0; i < nl; i++) amax = Math.max(amax, Math.hypot(LISS[base + 2 * i], LISS[base + 2 * i + 1]));
    var lc = 0.5 * (LX0 + LX1), lm = 0.5 * (LY0 + LY1), ls = 0.5 * (LX1 - LX0) / (1.08 * amax);
    panel.lx = function (i) { return lc + ls * LISS[base + 2 * i]; };
    panel.ly = function (i) { return lm - ls * LISS[base + 2 * i + 1]; };
    c.strokeStyle = "#999"; c.lineWidth = 1.5;
    c.strokeRect(LX0, LY0, LX1 - LX0, LY1 - LY0);
    c.beginPath(); c.moveTo(LX0, lm); c.lineTo(LX1, lm); c.moveTo(lc, LY0); c.lineTo(lc, LY1); c.stroke();
    // detector lines: each detector records the projection of the curve on its direction (F+, Fx)
    ["H1", "L1"].forEach(function (d) {
      var F = window.gw231123_f.ant[d], k = Math.hypot(F[0], F[1]), dx = F[0] / k, dy = -F[1] / k;
      var span = 0.5 * (LX1 - LX0) / Math.max(Math.abs(dx), Math.abs(dy));
      c.save(); c.globalAlpha = 0.8; c.setLineDash([12, 8]);
      c.strokeStyle = DCOL[d]; c.lineWidth = 2.5;
      c.beginPath(); c.moveTo(lc - span * dx, lm - span * dy); c.lineTo(lc + span * dx, lm + span * dy); c.stroke();
      c.restore();
      c.fillStyle = DCOL[d]; c.font = "bold 20px Arial, Helvetica, sans-serif";
      var ex = lc + 0.93 * span * dx, ey = lm + 0.93 * span * dy;
      if ((ey > lm) === (d === "H1")) { ex = lc - 0.93 * span * dx; ey = lm - 0.93 * span * dy; }   // H1 top end, L1 bottom
      c.fillText(d, ex + 8, ey + 6);
    });
    c.strokeStyle = "#c8c8c8"; c.lineWidth = 2;
    c.beginPath();
    for (i = 0; i < nl; i++) { if (i === 0) c.moveTo(panel.lx(i), panel.ly(i)); else c.lineTo(panel.lx(i), panel.ly(i)); }
    c.stroke();
    c.fillStyle = "#000"; c.font = "italic 30px Times New Roman, serif";
    c.fillText("h", LX1 - 40, lm + 34); c.font = "22px Times New Roman, serif"; c.fillText("+", LX1 - 24, lm + 40);
    c.font = "italic 30px Times New Roman, serif"; c.fillText("h", lc + 10, LY0 + 32);
    c.font = "22px Times New Roman, serif"; c.fillText("×", lc + 26, LY0 + 38);
    // whitened model strain, scaled to this tile's peak over both detectors (H1 and L1 share the scale); y axis in the
    // whitened units of the source page
    var nd = TD.length, t0 = TD[0], dt = TD[nd - 1] - t0, dmax = 0;
    for (i = 0; i < 2 * nd; i++) dmax = Math.max(dmax, Math.abs(DET[sel * nd * 2 + i]));
    dmax *= DSCALE;
    var step = Math.pow(10, Math.floor(Math.log10(dmax))), mant = dmax / step;
    step *= mant >= 5 ? 2 : mant >= 2 ? 1 : 0.5;
    panel.xOf = function (v) { return PX0 + (PX1 - PX0) * (v - t0) / dt; };
    ROWS.forEach(function (r) {
      var ym = 0.5 * (r.top + r.bot), ys = 0.5 * (r.bot - r.top) / (1.05 * dmax / DSCALE);
      c.strokeStyle = "#000"; c.lineWidth = 1.5; c.fillStyle = "#000"; c.font = "20px Arial, Helvetica, sans-serif";
      c.textAlign = "right";
      c.beginPath(); c.moveTo(PX0 - 8, r.top); c.lineTo(PX0 - 8, r.bot); c.stroke();
      for (var v = -Math.floor(dmax / step) * step; v <= dmax + 1e-12; v += step) {
        var yv = ym - ys * v / DSCALE;
        c.beginPath(); c.moveTo(PX0 - 16, yv); c.lineTo(PX0 - 8, yv); c.stroke();
        c.fillText(+v.toPrecision(3), PX0 - 20, yv + 7);
      }
      c.textAlign = "left";
      c.strokeStyle = "#ddd"; c.lineWidth = 1;
      c.beginPath(); c.moveTo(PX0, ym); c.lineTo(PX1, ym); c.stroke();
      c.strokeStyle = "#000"; c.lineWidth = 2.2;
      c.beginPath();
      for (var i = 0; i < nd; i++) {
        var x = panel.xOf(TD[i]), y = ym - ys * DET[(sel * nd + i) * 2 + r.k];
        if (i === 0) c.moveTo(x, y); else c.lineTo(x, y);
      }
      c.stroke();
    });
    // time axis
    c.strokeStyle = "#000"; c.lineWidth = 1.5; c.fillStyle = "#000"; c.font = "22px Arial, Helvetica, sans-serif";
    c.textAlign = "center";
    c.beginPath(); c.moveTo(PX0, 1000); c.lineTo(PX1, 1000); c.stroke();
    [-100, -50, 0, 50, 100].forEach(function (ms) {
      var x = panel.xOf(ms / 1000);
      c.beginPath(); c.moveTo(x, 1000); c.lineTo(x, 1008); c.stroke();
      c.fillText(ms, x, 1032);
    });
    c.fillText("time from peak [ms]", 0.5 * (PX0 + PX1), 1062);
    c.textAlign = "left";
  }

  var ctx = null, canvas = null, drag = null, cur = 0, last = 0, playing = true, scrub = false, slider = null;
  function draw(now) {
    // playback: cur in frames; it runs on through HOLD frames held at the end, then starts again
    if (playing && !scrub) {
      cur += Math.min(0.1, (now - last) / 1000) * FPS;
      if (cur >= D.nFrames + HOLD) cur = 0;
      slider.value = Math.min(cur, D.nFrames - 1);
    }
    last = now;
    var f = Math.min(Math.floor(cur), D.nFrames - 1);
    if (dirty) reproject();
    ctx.setTransform(2, 0, 0, 2, 0, 0);
    ctx.clearRect(0, 0, 1920, 1080);
    loadFrame(f);
    VIEWS.forEach(function (V) { drawSphere(ctx, V, f); drawDetectors(ctx, V); });
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.drawImage(panel, 0, 0);
    ctx.setTransform(2, 0, 0, 2, 0, 0);
    // Lissajous up to now, and the current point
    var tf = D.tFrames[f], nl = TL.length, i = 0;
    ctx.strokeStyle = "#000"; ctx.lineWidth = 2.4; ctx.lineCap = "round";
    ctx.beginPath();
    for (i = 0; i < nl && TL[i] <= tf; i++) { if (i === 0) ctx.moveTo(panel.lx(i), panel.ly(i)); else ctx.lineTo(panel.lx(i), panel.ly(i)); }
    ctx.stroke();
    if (i > 0) {
      ctx.fillStyle = RED;
      ctx.beginPath(); ctx.arc(panel.lx(i - 1), panel.ly(i - 1), 7, 0, 2 * Math.PI); ctx.fill();
    }
    var x = panel.xOf(tf);
    ctx.strokeStyle = RED; ctx.lineWidth = 2.5; ctx.lineCap = "butt";
    ROWS.forEach(function (r) { ctx.beginPath(); ctx.moveTo(x, r.top); ctx.lineTo(x, r.bot); ctx.stroke(); });
  }
  function loop(now) { draw(now); requestAnimationFrame(loop); }
  function endDrag() { drag = null; if (canvas) canvas.classList.remove("grabbing"); }

  function pick(px, py) {
    if (dirty) reproject();
    var V = null;
    VIEWS.forEach(function (v) { if (Math.hypot(px - v.cx, py - v.cy) <= v.r) V = v; });
    if (!V) return;
    var best = -1, bestD = PICK_R;
    for (var j = 0; j < n; j++) {
      if (Z[j] < 0) continue;
      var d = Math.hypot(V.cx + V.r * XU[j] - px, V.cy + V.r * YU[j] - py);
      if (d < bestD) { bestD = d; best = j; }
    }
    if (best < 0 || best === sel) return;
    sel = best;
    buildPanel();
  }

  function wire() {
    canvas.addEventListener("pointerdown", function (e) {
      canvas.setPointerCapture(e.pointerId);
      drag = { x: e.clientX, y: e.clientY, k: canvas.getBoundingClientRect().width / 1920, moved: 0 };
      canvas.classList.add("grabbing");
    });
    canvas.addEventListener("pointermove", function (e) {
      if (!drag) return;
      var dx = (e.clientX - drag.x) / drag.k, dy = (e.clientY - drag.y) / drag.k;
      drag.x = e.clientX; drag.y = e.clientY;
      drag.moved += Math.hypot(dx, dy);
      if (drag.moved < PICK_MOVE) return;
      yaw += dx * 0.008;
      pitch = Math.max(-Math.PI, Math.min(0, pitch + dy * 0.008));
      dirty = true;
    });
    canvas.addEventListener("pointerup", function (e) {
      if (drag && drag.moved < PICK_MOVE) {
        var r = canvas.getBoundingClientRect();
        pick((e.clientX - r.left) / drag.k, (e.clientY - r.top) / drag.k);
      }
      endDrag();
    });
    canvas.addEventListener("pointercancel", endDrag);
  }

  function start() {
    load();
    canvas = document.querySelector(".sphere-canvas");
    ctx = canvas.getContext("2d");
    wire();
    yaw = yaw0; pitch = pitch0; dirty = true;
    var m = /[?&]sel=(\d+)/.exec(window.location.search);   // index.html?sel=<tile> opens with that tile selected
    sel = m && +m[1] < n ? +m[1] : D.maxL;
    buildPanel();
    slider = document.getElementById("scrub");
    slider.max = D.nFrames - 1;
    slider.addEventListener("pointerdown", function () { scrub = true; });
    slider.addEventListener("input", function () { cur = +slider.value; });
    ["pointerup", "pointercancel", "change"].forEach(function (ev) { slider.addEventListener(ev, function () { scrub = false; }); });
    var pb = document.getElementById("play");
    pb.addEventListener("click", function () { playing = !playing; pb.textContent = playing ? "\u275a\u275a" : "\u25b6"; });
    last = performance.now();
    requestAnimationFrame(loop);
  }
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", start); else start();
})();
