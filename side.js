'use strict';
// =====================================================================================
// Side view of the street under your feet. Stepping onto a road on the tilted map builds this
// view live from the OpenStreetMap way you are on: it follows the road through bends, carries on
// straight through junctions, and turns at a junction when you press up (far side) or down (near side).
// Each column is 2 m of real road: real elevation, the nearest building beside it, landmarks, the lake.
// =====================================================================================
const Side = (() => {
const TS = 8, MPT = 2, STEP = .5; // 1 column = 0.5 map tile = 2 m, drawn 8 px wide (same 4 px/m as the map)
let N = 1, GH = new Float32Array(1), GT = [], HW = [], NAME = [], LAKEV = [], CX = [], CY = [], DX = [], DY = [];
let MARKS = [], BLDS = [], TURB = [], J = [], DEADENDS = [], stg = { s0: 0, s1: 1 }, onBranch = null;
const BK = 16; let NB = 1, B = [], items = [], lights = [], occ = new Uint8Array(1), stamps = [], signs = [];
const bk = x => B[clamp(Math.floor(x / BK), 0, NB - 1)];
const addDraw = o => bk(o.x).draw.push(o);
const addBox = (x0, y0, x1, y1) => { const b = { x0, y0, x1, y1 }; for (let k = Math.floor(x0 / BK); k <= Math.floor(x1 / BK); k++) B[clamp(k, 0, NB - 1)].box.push(b); return b; };
const addPlat = (x0, x1, y) => { const p = { x0, x1, y }; for (let k = Math.floor(x0 / BK); k <= Math.floor(x1 / BK); k++) B[clamp(k, 0, NB - 1)].plat.push(p); return p; };
const addItem = (x, y) => { // keyed by real-world position, so a suman stays collected when you come back along any street
  const c = clamp(x | 0, 0, N - 1), key = `${Math.round(CX[c])},${Math.round(CY[c])},${Math.round(y)}`;
  if (items.some(i => i.key === key)) return;
  const it = { id: items.length, key, x, y, got: COLLECTED.has(key) }; items.push(it); bk(x).item.push(it);
};
const minG = (a, b) => { let m = 1e9; for (let c = Math.max(0, a | 0); c < Math.min(N, Math.ceil(b)); c++) m = Math.min(m, GH[c]); return m === 1e9 ? GH[clamp(a | 0, 0, N - 1)] : m; };
const maxG = (a, b) => { let m = -1e9; for (let c = Math.max(0, a | 0); c < Math.min(N, Math.ceil(b)); c++) m = Math.max(m, GH[c]); return m === -1e9 ? GH[clamp(a | 0, 0, N - 1)] : m; };
const ghC = c => GH[clamp(c, 0, N - 1)];
function gh(x) { const c = x - .5, i = Math.floor(c); return lerp(ghC(i), ghC(i + 1), c - i); }
const colPos = x => { const c = x - .5, i = clamp(Math.floor(c), 0, N - 1), j = Math.min(i + 1, N - 1), t = clamp(c - i, 0, 1); return [lerp(CX[i], CX[j], t), lerp(CY[i], CY[j], t)]; };

// ---------------- road graph & street chains ----------------
let NODES = null, NID = 0;
function graph() {
  if (NODES) return; NODES = new Map();
  const node = (x, y) => { const k = x.toFixed(1) + ',' + y.toFixed(1); let n = NODES.get(k); if (!n) NODES.set(k, n = { id: NID++, x, y, adj: [] }); return n; };
  for (const r of M.roads) { let prev = null; for (let i = 0; i < r.p.length; i += 2) { const n = node(r.p[i], r.p[i + 1]); if (prev && prev !== n) { prev.adj.push({ n, r }); n.adj.push({ n: prev, r }); } prev = n; } }
}
function nearestEdge(x, y, maxd) {
  graph(); let best = null, bd = maxd;
  for (const a of NODES.values()) {
    if (Math.abs(a.x - x) > 60 || Math.abs(a.y - y) > 60) continue;
    for (const e of a.adj) {
      const b = e.n, dx = b.x - a.x, dy = b.y - a.y, t = clamp(((x - a.x) * dx + (y - a.y) * dy) / (dx * dx + dy * dy || 1), 0, 1);
      const d = Math.hypot(a.x + dx * t - x, a.y + dy * t - y); if (d < bd) { bd = d; best = { a, b, r: e.r }; }
    }
  }
  return best;
}
const angDiff = (a, b) => Math.abs(((a - b) % (2 * Math.PI) + 3 * Math.PI) % (2 * Math.PI) - Math.PI);
const ekey = (a, b) => a.id < b.id ? a.id + '-' + b.id : b.id + '-' + a.id;
function walk(prev, cur, r, seen) { // follow the street: through bends, and straight on through junctions
  const out = [];
  for (let k = 0; k < 5000; k++) {
    const opts = cur.adj.filter(e => e.n !== prev);
    let nx = null;
    if (cur.adj.length === 2 && opts.length === 1) nx = opts[0];
    else if (opts.length) {
      const hd = Math.atan2(cur.y - prev.y, cur.x - prev.x); let best = .75;
      for (const o of opts) { const a = angDiff(Math.atan2(o.n.y - cur.y, o.n.x - cur.x), hd) - (o.r.n && o.r.n === r.n ? .3 : 0); if (a < best) { best = a; nx = o; } }
    }
    if (!nx || seen.has(ekey(cur, nx.n))) break;
    seen.add(ekey(cur, nx.n)); out.push(nx); prev = cur; cur = nx.n; r = nx.r;
  }
  return out;
}
function chain(a, b, r) {
  const seen = new Set([ekey(a, b)]), fwd = walk(a, b, r, seen), bwd = walk(b, a, r, seen);
  let pts = [], segR = [];
  for (let i = bwd.length - 1; i >= 0; i--) { pts.push(bwd[i].n); segR.push(bwd[i].r); }
  pts.push(a); segR.push(r); pts.push(b);
  for (const f of fwd) { segR.push(f.r); pts.push(f.n); }
  // the camera stands south of the street looking north (like the map), so streets run left→right as west→east
  const ddx = pts[pts.length - 1].x - pts[0].x, ddy = pts[pts.length - 1].y - pts[0].y;
  if (ddx < 0 || (Math.abs(ddx) < Math.abs(ddy) * .25 && ddy > 0)) { pts.reverse(); segR.reverse(); }
  return { pts, segR };
}

// ---------------- build the side world for one street ----------------
function build(ch, atNode, atX, atY, title) {
  const { pts, segR } = ch;
  const cols = [], cum = [0];
  for (let i = 1; i < pts.length; i++) cum.push(cum[i - 1] + Math.hypot(pts[i].x - pts[i - 1].x, pts[i].y - pts[i - 1].y));
  let acc = 0;
  for (let i = 1; i < pts.length; i++) {
    const a = pts[i - 1], b = pts[i], L = cum[i] - cum[i - 1]; if (L <= 0) continue;
    const dx = (b.x - a.x) / L, dy = (b.y - a.y) / L;
    for (let s = acc; s < L; s += STEP) cols.push([a.x + dx * s, a.y + dy * s, dx, dy, segR[i - 1]]);
    acc = (Math.ceil((L - acc) / STEP) * STEP + acc) - L;
  }
  if (cols.length < 8) return false;
  N = cols.length; stg = { s0: 0, s1: N };
  CX = cols.map(c => c[0]); CY = cols.map(c => c[1]);
  const sm = (a, r) => { const o = new Float32Array(N); for (let i = 0; i < N; i++) { let s = 0, n = 0; for (let k = Math.max(0, i - r); k <= Math.min(N - 1, i + r); k++) { s += a[k]; n++; } o[i] = s / n; } return o; };
  DX = sm(cols.map(c => c[2]), 8); DY = sm(cols.map(c => c[3]), 8);
  GH = sm(cols.map(c => Math.max(elevAt(c[0], c[1]), 1) / MPT), 6);
  NAME = cols.map(c => c[4].n); HW = cols.map(c => c[4].h);
  // ground type & nearest building beside the road (same rules as the route builder)
  GT = new Array(N); LAKEV = new Array(N); const bld = new Array(N);
  const DIRS = [0, 1, 2, 3, 4, 5, 6, 7].map(k => [Math.cos(k * Math.PI / 4), Math.sin(k * Math.PI / 4)]);
  for (let i = 0; i < N; i++) {
    const x = CX[i], y = CY[i], t = tile(x | 0, y | 0);
    let nx = -DY[i], ny = DX[i]; const n = Math.hypot(nx, ny) || 1; nx /= n; ny /= n;
    const near = []; for (let d = 2; d < 6; d++) { near.push(tile((x + nx * d) | 0, (y + ny * d) | 0), tile((x - nx * d) | 0, (y - ny * d) | 0)); }
    const cnt = v => near.filter(u => u === v).length;
    GT[i] = t === BRIDGE || t === RIVER || t === LAKE ? 3 : near.includes(LAKE) ? 7 : near.some(u => u >= 32) ? 4 : near.includes(CEMETERY) ? 6 :
      near.some(u => u === PARK || u === PITCH) ? 5 : near.includes(ROCK) ? 8 : cnt(PADDY) >= 4 ? 1 : cnt(HILL) >= 4 ? 2 : 0;
    let best = [0, 0];
    for (const sd of [1, -1]) for (let d = 2; d < 9; d++) { const v = tile((x + nx * d * sd) | 0, (y + ny * d * sd) | 0); if (v >= 32) { if (!best[0] || d < best[1]) best = [v, d]; break; } }
    bld[i] = best;
    if (i % 4 === 0) { const far = GH[i] * MPT > 40 ? [30, 80, 150, 250, 400, 550, 700, 900] : [30, 80, 150, 250]; LAKEV[i] = DIRS.some(([a, b]) => far.some(d => tile((x + a * d) | 0, (y + b * d) | 0) === LAKE)); }
    else LAKEV[i] = LAKEV[i - (i % 4)];
  }
  BLDS = []; for (let i = 0; i < N;) {
    const [k, d] = bld[i]; if (!k) { i++; continue; }
    let j = i; while (j + 1 < N && bld[j + 1][0] === k && Math.abs(bld[j + 1][1] - d) <= 2 && j - i < 13) j++;
    if (j - i >= 2) BLDS.push([i, j - i + 1, k, d]); i = j + 2;
  }
  const colOf = (x, y, maxd) => { let bd = maxd * maxd, bi = -1; for (let i = 0; i < N; i += 2) { const d = (CX[i] - x) ** 2 + (CY[i] - y) ** 2; if (d < bd) { bd = d; bi = i; } } return [bi, Math.sqrt(bd)]; };
  MARKS = []; for (const p of M.pois) { const [c, d] = colOf(p.x, p.y, p.d ? 130 : 22); if (c >= 0) MARKS.push({ c, n: p.n, k: p.k, d: p.d || '', far: Math.round(d) }); }
  TURB = []; for (const t of M.turbines) { const [c, d] = colOf(t[0], t[1], 400); if (c >= 0) TURB.push([c, Math.round(d)]); }
  // junctions: side roads leaving this street, sorted to the far side (up) or the near side (down)
  J = []; DEADENDS = [];
  for (let i = 0; i < pts.length; i++) {
    const nd = pts[i], pv = pts[i - 1], nx = pts[i + 1];
    const br = nd.adj.filter(e => e.n !== pv && e.n !== nx);
    const c = Math.min(N - 1, Math.round(cum[i] / STEP));
    if (!br.length) { if ((i === 0 || i === pts.length - 1) && nd.adj.length === 1) DEADENDS.push(i === 0 ? 0 : N); continue; }
    const hd = Math.atan2((nx || nd).y - (pv || nd).y, (nx || nd).x - (pv || nd).x);
    const j = { c, node: nd, up: null, down: null };
    for (const e of br) {
      const s = Math.sin(hd - Math.atan2(e.n.y - nd.y, e.n.x - nd.x)), side = s > 0 ? 'up' : 'down';
      const w = Math.abs(s); if (!j[side] || w > j[side].w) j[side] = { w, a: nd, b: e.n, r: e.r };
    }
    J.push(j);
  }
  // reset and generate props, platforms, suman
  NB = Math.ceil(N / BK) + 1; B = Array.from({ length: NB }, () => ({ draw: [], box: [], plat: [], item: [] }));
  items = []; lights = []; occ = new Uint8Array(N); stamps = []; signs = [];
  genWorld();
  // where you stand: the column nearest to where you came from
  let c0 = 0;
  if (atNode) c0 = Math.round(cum[pts.indexOf(atNode)] / STEP);
  else { let bd = 1e9; for (let i = 0; i < N; i++) { const d = (CX[i] - atX) ** 2 + (CY[i] - atY) ** 2; if (d < bd) { bd = d; c0 = i; } } }
  Object.assign(P, { x: clamp(c0 + .5, 1, N - 1), vx: 0, vy: 0, onG: true, plat: null, ride: null, dashT: 0, lock: 0, jumping: false });
  P.y = gh(P.x);
  npcs.length = 0; vehicles.length = 0; parts.length = 0; npcFill = true;
  camX = P.x; camY = P.y + VH * .2 / TS; upT = downT = 0;
  const nm = NAME[c0] || ({ primary: 'Highway', secondary: 'Main road', tertiary: 'Road', residential: 'Street', service: 'Service road', track: 'Farm track', footway: 'Footpath', path: 'Trail', unclassified: 'Road' })[HW[c0]] || 'Road';
  toast = { text: title || nm, t: 2.5 };
  return true;
}
const roadName = c => NAME[clamp(c | 0, 0, N - 1)] || '';

const WALLS = ['#e8dcc0', '#d9e2e6', '#efe0a8', '#e6cfcf', '#cfe0c8', '#f2efe6', '#f0c9a0', '#c9d8ef'];
const ROOFS = ['#b5452f', '#3d6fa3', '#4f8a4b', '#8a5a3c', '#9aa3ab', '#c4633a', '#2f7f86'];
const FH = 2.25, ROOFH = .8;
const SHOPS = /convenience|pharmacy|chemist|bank|restaurant|cafe|fast_food|hardware|pawnbroker|money_transfer|variety_store|paint|motorcycle|fuel|funeral|retail|greengrocer|yes|commercial|furniture|tiles|bar|motel/;
const SPECIAL = {
  'Pililla Parola': { t: 'parola', w: 5 },
  'Saint Mary Magdalene Parish Church': { t: 'church', w: 18 },
  'Pililia Municipal Hall': { t: 'hall', w: 20 },
  'Pililia Public Market': { t: 'market', w: 26 },
  'Pililla Oval Park': { t: 'oval', w: 22 },
  'Bulawan Floating Restaurant': { t: 'floating', w: 12 },
  'Overlooking Laguna De Bay': { t: 'viewpoint', w: 10 },
  'Windmill entrance': { t: 'arch', w: 12 },
  'Pililla Wind Farm Visitor Center': { t: 'visitor', w: 14 },
  'Mount Sembrano': { t: 'summit', w: 8 },
  'Ynares Community Hospital': { t: 'hospital', w: 14 },
};

function landmark(m) {
  const sp = SPECIAL[m.n]; if (!sp) return false;
  let c = clamp(m.c, stg.s0 + sp.w / 2 + 2, stg.s1 - sp.w / 2 - 2);
  const x0 = c - sp.w / 2, x1 = c + sp.w / 2;
  if (m.far > 40 && sp.t !== 'viewpoint') return false;
  for (let i = Math.floor(x0) - 1; i < x1 + 1; i++) occ[clamp(i, 0, N - 1)] = 1;
  const base = maxG(x0, x1), o = { t: sp.t, x: x0, x0, x1, base, z: 1, m };
  const P = (a, b, y) => addPlat(x0 + a, x0 + b, base + y);
  switch (sp.t) {
    case 'church': // stone facade, belfry on the left (real church has its belfry beside the facade)
      P(0, 5, 4); P(0, 5, 7.6); P(0, 5, 11.2); P(.5, 4.5, 14.8); P(5, 18, 9.2); P(7, 16, 11.6); addItem(x0 + 2.5, base + 16.3); addItem(x0 + 11.5, base + 12.8);
      lights.push({ x: x0 + 11, y: base + 3, r: 9, c: '255,214,150' }); break;
    case 'hall':
      P(1, 19, 2.4); P(1, 19, 4.8); P(0, 20, 7.6); P(16.8, 17.6, 12.8); addItem(x0 + 17.2, base + 13.6); addItem(x0 + 4, base + 8.6);
      lights.push({ x: x0 + 10, y: base + 2, r: 10, c: '255,230,180' }); break;
    case 'parola':
      P(1, 4, 4.5); P(.5, 4.5, 8.5); P(0, 5, 12.5); addItem(x0 + 2.5, base + 14.6);
      lights.push({ x: x0 + 2.5, y: base + 13.6, r: 14, c: '255,240,190', blink: 1 }); break;
    case 'market':
      P(0, 26, 4.2); for (let k = 0; k < 5; k++) { addBox(x0 + 2 + k * 5, base, x0 + 3.4 + k * 5, base + 1.2); }
      for (let k = 0; k < 6; k++) addItem(x0 + 2 + k * 4.4, base + 5.3); lights.push({ x: x0 + 13, y: base + 3, r: 12, c: '255,220,160' }); break;
    case 'oval': P(9, 13, 2.2); addItem(x0 + 11, base + 3.2); break;
    case 'floating': P(2, 10, 3.6); addItem(x0 + 6, base + 4.6); lights.push({ x: x0 + 6, y: base + 2.4, r: 7, c: '255,210,140' }); break;
    case 'viewpoint': P(1, 9, 1.5); addItem(x0 + 5, base + 2.7); break;
    case 'arch': P(0, 12, 5.6); addItem(x0 + 6, base + 6.6); break;
    case 'visitor': P(0, 14, 4.6); P(9, 13, 2.3); addItem(x0 + 3, base + 5.6); lights.push({ x: x0 + 7, y: base + 2, r: 8, c: '255,230,180' }); break;
    case 'summit': P(3, 5, 1.2); addItem(x0 + 4, base + 5.5); break;
    case 'hospital': P(0, 14, 4.8); P(0, 14, 2.3); addItem(x0 + 7, base + 6); lights.push({ x: x0 + 7, y: base + 2, r: 8, c: '220,240,255' }); break;
  }
  addDraw(o);
  return true;
}

function building(seg, idx) {
  const [c0, w, kind] = seg, x0 = c0, x1 = c0 + w;
  for (let c = c0; c < x1; c++) if (occ[c]) return;
  const base = maxG(x0, x1), r = hash(c0, 11), r2 = hash(c0, 12), r3 = hash(c0, 13);
  const st = kind >= 40 ? ({ 40: 2, 41: 2, 42: 2, 43: 1, 44: 2, 45: 2, 46: 2 })[kind] : 1 + (r < .55) + (r < .12);
  const top = base + st * FH;
  const b = {
    t: 'bld', x: x0, x0, x1, base, st, top, kind, id: idx, z: 1, gmin: minG(x0, x1),
    wall: kind === 40 ? '#cdbb98' : kind === 44 ? '#f2f4f2' : kind === 41 ? '#efe6c4' : kind === 42 ? '#e9e4d6' : WALLS[(r2 * WALLS.length) | 0],
    roof: kind === 46 || kind === 45 ? '#9aa3ab' : ROOFS[(r3 * ROOFS.length) | 0],
    store: kind < 40 && hash(c0, 14) < .3, door: x0 + 1 + hash(c0, 15) * Math.max(0, w - 3), balc: [], awn: null, sign: null,
  };
  if (kind !== 45 && kind !== 43) addPlat(x0 + .2, x1 - .2, top + ROOFH);
  else addPlat(x0, x1, top + .4);
  for (let f = 1; f < st; f++) if (hash(c0, 20 + f) < .78) {
    const bw = Math.min(w - .6, 2.5 + hash(c0, 30 + f) * 4), o = hash(c0, 40 + f) * (w - bw);
    b.balc.push([x0 + o, x0 + o + bw, base + f * FH]); addPlat(x0 + o, x0 + o + bw, base + f * FH);
  }
  if (hash(c0, 16) < .6 || b.store) {
    const aw = Math.min(w, 3 + hash(c0, 17) * 4), o = b.store ? 0 : hash(c0, 18) * (w - aw);
    b.awn = [x0 + o, x0 + o + aw, base + 1.95, ROOFS[(hash(c0, 19) * ROOFS.length) | 0]]; addPlat(x0 + o, x0 + o + aw, base + 1.95);
  }
  if (hash(c0, 50) < .32) addItem((x0 + x1) / 2, top + ROOFH + 1);
  if (w >= 5 && hash(c0, 51) < .18) { b.tank = x1 - 2.2; addBox(x1 - 2.2, top + ROOFH, x1 - 1, top + ROOFH + 1.4); addItem(x1 - 1.6, top + ROOFH + 2.4); }
  addDraw(b);
}

function genWorld() {
  for (const m of MARKS) if (SPECIAL[m.n]) landmark(m);
  BLDS.forEach(building);
  // shop names hang on the building at their column; other places get a roadside sign
  for (const m of MARKS) {
    if (m.d) stamps.push({ x: m.c + .5, n: m.n, d: m.d, got: false, far: m.far });
    if (SPECIAL[m.n] || m.far > 40) { if (m.far > 40) signs.push({ x: m.c + .5, n: '→ ' + m.n + ` (${Math.round(m.far * M.T / 100) / 10} km)` }); else signs.push({ x: m.c + .5, n: m.n, big: 1 }); continue; }
    signs.push({ x: m.c + .5, n: m.n, shop: SHOPS.test(m.k) });
  }
  let lastTree = -9, lastProp = -9;
  for (let c = 0; c < N; c++) {
    if (occ[c]) continue;
    const g = GT[c], r = hash(c, 3), r2 = hash(c, 5), base = GH[c], x = c + .5;
    const tree = (k, h) => { if (c - lastTree < 4) return; lastTree = c; addDraw({ t: k, x, base: minG(c - 1, c + 2), h, z: 2, s: hash(c, 7) });
      if (k === 'tree') { const cw = 2.2 + hash(c, 8) * 1.6; addPlat(x - cw, x + cw, base + h + 1.6); if (hash(c, 9) < .35) addItem(x, base + h + 2.6); }
      if (k === 'palm') { addPlat(x - .9, x + 1.6, base + h + .3); if (hash(c, 9) < .3) addItem(x + .3, base + h + 1.4); } };
    const prop = (t, extra) => { if (c - lastProp < 3) return false; lastProp = c; addDraw(Object.assign({ t, x, base, z: 2, s: r2 }, extra)); return true; };
    if (g === 4 && c % 14 === 0) { addDraw({ t: 'lamp', x, base, z: 3 }); lights.push({ x: x + .6, y: base + 4.2, r: 6, c: '255,214,140', lamp: 1 }); continue; }
    switch (g) {
      case 4:
        if (r < .007 && prop('hoop')) { addPlat(x - .2, x + 1.3, base + 3.6); addItem(x + .6, base + 4.6); }
        else if (r < .011 && prop('crates')) addBox(x - .6, base, x + .6, base + 1 + (r2 < .5));
        else if (r < .02) tree('tree', 3 + r2 * 2);
        else if (r < .026 && prop('tank')) { addBox(x - 1, base + 3.4, x + 1, base + 6); addItem(x, base + 7); }
        break;
      case 0:
        if (r < .045) tree(base < 14 && r2 < .6 ? 'palm' : 'tree', base < 14 && r2 < .6 ? 6 + r2 * 3 : 3.5 + r2 * 2.5);
        else if (r < .07) prop('banana');
        else if (r < .085) prop('bamboo');
        else if (r < .09 && prop('billboard')) { addBox(x - 2, base + 3.2, x + 2, base + 6); addItem(x, base + 7); }
        else if (r < .1) prop('chicken');
        break;
      case 1:
        if (r < .007 && prop('kubo')) { addPlat(x - 1.8, x + 1.8, base + 1.5); addPlat(x - 1.4, x + 1.4, base + 4); addItem(x, base + 5); }
        else if (r < .02) tree('palm', 6 + r2 * 3);
        else if (r < .025) prop('carabao');
        else if (r < .035) prop('egret');
        break;
      case 2:
        if (r < .09) tree('tree', 3 + r2 * 3);
        else if (r < .11 && prop('boulder')) addBox(x - .8, base - .3, x + .8, base + 1 + r2 * .6);
        else if (r < .16) prop('bush');
        else if (r < .17) prop('bamboo');
        break;
      case 5: if (r < .1) tree('tree', 3.5 + r2 * 2); else if (r < .14) prop('bench'); break;
      case 6: if (c % 2 === 0) { const h = 1 + ((r * 3) | 0) * .7; addDraw({ t: 'tomb', x, base, h, z: 3, s: r2 }); addBox(x - .9, base - .5, x + .9, base + h); } break;
      case 7:
        if (r < .03) tree('palm', 6 + r2 * 3);
        else if (r < .04 && prop('kubo')) { addPlat(x - 1.8, x + 1.8, base + 1.5); addPlat(x - 1.4, x + 1.4, base + 4); addItem(x, base + 5); }
        else if (r < .06) prop('boat');
        break;
      case 8: if (r < .03 && prop('boulder')) addBox(x - .8, base - .3, x + .8, base + 1 + r2 * .6); break;
    }
  }
  for (const [c, far] of TURB) addDraw({ t: 'turbine', x: c + .5, base: GH[c], far, z: 0, ph: hash(c, 2) * 7 });
}
const SKYG = [[0, '0b1026', '1b2547'], [4.8, '0b1026', '1b2547'], [5.7, '2b2d5c', 'e0795a'], [6.6, '5d8fd6', 'f6c48f'], [8, '4a90e2', 'bfe3ff'],
  [16.2, '4a90e2', 'bfe3ff'], [17.4, '5a7fc4', 'ffc27a'], [18.2, '3b3e7a', 'f07a4f'], [19.1, '151a3a', '3b2a55'], [24, '0b1026', '1b2547']];
const hx = s => [parseInt(s.slice(0, 2), 16), parseInt(s.slice(2, 4), 16), parseInt(s.slice(4, 6), 16)];
const mix = (a, b, t) => a.map((v, i) => Math.round(lerp(v, b[i], t)));
const rgb = a => `rgb(${a[0]},${a[1]},${a[2]})`;
function keyframe(K, h, f) { for (let i = 0; i < K.length - 1; i++) if (h >= K[i][0] && h <= K[i + 1][0]) return f(K[i], K[i + 1], (h - K[i][0]) / (K[i + 1][0] - K[i][0])); return f(K[0], K[0], 0); }
const skyCols = h => keyframe(SKYG, h, (a, b, t) => [mix(hx(a[1]), hx(b[1]), t), mix(hx(a[2]), hx(b[2]), t)]);
// ================= player & physics =================
// y points UP in world units (tiles). Feel numbers from the platformer skill's jump_tuner: 3.5-tile jump, 0.36 s to apex, 60 Hz.
const TICK = 1 / 60, G_UP = 54, G_DN = 97, V_JUMP = 19.44, CUT = .5, HANG = .5, MAXF = 22, FASTF = 30;
const RUN = 7, SPRINT = 11, BIKE = 16, ACC = 90, DEC = 110, AIRC = .65, COY = 6, BUF = 7;
const WJ_VY = 16, WJ_VX = 7, WJ_LOCK = 7, SLIDE = 4, DASH_T = 9, DASH_V = 24;
const P = { x: 0, y: 0, vx: 0, vy: 0, w: .7, h: 1.6, face: 1, onG: true, plat: null, ride: null, wallC: 0, dashT: 0, dashes: 1, dvx: 0, dvy: 0,
  lock: 0, drop: 0, coy: -1e9, buf: -1e9, jumping: false, anim: 0, land: 0, bike: false, ghosts: [] };
let tick = 0;
const pressed = {};
const K = { // the map's key state (lower-case e.key)
  l: () => keys.arrowleft || keys.a, r: () => keys.arrowright || keys.d, u: () => keys.arrowup || keys.w, d: () => keys.arrowdown || keys.s,
  j: () => keys[' '] || keys.z || keys.k, run: () => keys.shift,
};
function near(arrName, x0, x1) { const out = []; for (let k = Math.floor(x0 / BK); k <= Math.floor(x1 / BK); k++) if (k >= 0 && k < NB) for (const o of B[k][arrName]) out.push(o); return out; }

function physics() {
  tick++;
  const jp = pressed.jump, jr = pressed.jumpUp, dp = pressed.dash; pressed.jump = pressed.jumpUp = pressed.dash = false;
  const want = (K.r() ? 1 : 0) - (K.l() ? 1 : 0), down = K.d(), held = K.j();
  if (P.ride) P.x += P.ride.vx * TICK;
  if (P.onG && P.vy <= 0) { P.coy = tick; P.dashes = 1; }
  if (jp) P.buf = tick;
  if (P.drop > 0) P.drop--;
  if (dp && P.dashes > 0 && P.dashT <= 0 && !P.bike) {
    let dx = want, dy = (K.u() ? 1 : 0) - (down ? 1 : 0);
    if (!dx && !dy) dx = P.face;
    const n = Math.hypot(dx, dy); P.dvx = dx / n * DASH_V; P.dvy = dy / n * DASH_V * .8;
    P.dashT = DASH_T; P.dashes--; P.onG = false; P.ride = null; P.jumping = false; shake = Math.max(shake, .12);
    burst(P.x, P.y + .8, 8, '#fff7d6', 6);
  }
  const vy0 = P.vy;
  if (P.dashT > 0) {
    P.dashT--; P.vx = P.dvx; P.vy = P.dvy;
    if (tick % 2 === 0) P.ghosts.push({ x: P.x, y: P.y, face: P.face, t: .25 });
    if (P.dashT === 0) { P.vx *= .55; P.vy = P.dvy > 0 ? P.vy * .45 : 0; }
  } else {
    const top = P.bike ? BIKE : K.run() ? SPRINT : RUN;
    let acc = want ? ACC : DEC;
    const slick = P.onG && wx.wet > .35 && !P.plat;
    if (slick) acc *= want ? .45 : .22;            // wet asphalt is slippery
    if (!P.onG) acc *= AIRC;
    if (P.bike) acc *= .5;
    if (P.lock > 0) P.lock--;
    else P.vx = P.vx < want * top ? Math.min(P.vx + acc * TICK, want * top) : Math.max(P.vx - acc * TICK, want * top);
    if (!P.onG && wx.storm > .3) P.vx += windDir() * wx.storm * 5 * TICK; // storm gusts push you in the air
    if (want) P.face = want;
    // buffered jump: ground/coyote first, then wall
    if (tick - P.buf <= BUF) {
      if (tick - P.coy <= COY) {
        if (down && P.plat && !P.plat.solid) { P.drop = 12; P.onG = false; P.plat = null; P.ride = null; P.buf = -1e9; }
        else {
          if (P.ride) P.vx += P.ride.vx * .5;
          P.vy = V_JUMP * (P.bike ? .85 : 1); P.buf = P.coy = -1e9; P.onG = false; P.plat = null; P.ride = null; P.jumping = true;
          if (!held) { P.vy *= CUT; P.jumping = false; }
          puff(P.x, P.y, 4);
        }
      } else if (P.wallC && !P.bike) {
        P.vy = WJ_VY; P.vx = -P.wallC * WJ_VX; P.face = -P.wallC; P.lock = WJ_LOCK; P.buf = -1e9; P.jumping = true; P.dashes = 1;
        burst(P.x + P.wallC * .35, P.y + .8, 5, '#e9e2cf', 4);
      }
    }
    if (jr && P.jumping && P.vy > 0) { P.vy *= CUT; P.jumping = false; }
    let g = P.vy > 0 ? G_UP : G_DN, maxf = MAXF;
    if (held && P.jumping && Math.abs(P.vy) < .4 * V_JUMP) g *= HANG;
    if (down && !P.onG) { g *= 1.3; maxf = FASTF; }
    if (P.wallC && P.vy < 0 && want === P.wallC) { maxf = SLIDE; if (tick % 6 === 0) burst(P.x + P.wallC * .35, P.y + 1.2, 1, '#cfc6b0', 2); }
    P.vy = Math.max(P.vy - g * TICK, -maxf);
    if (P.onG && !P.jumping) P.vy = Math.min(P.vy, 0);
  }
  move((vy0 + P.vy) / 2);
  // collectibles, stamps
  for (const it of near('item', P.x - 2, P.x + 2)) if (!it.got && Math.abs(it.x - P.x) < .8 && Math.abs(it.y - (P.y + .8)) < 1.1) {
    it.got = true; COLLECTED.add(it.key); burst(it.x, it.y, 10, '#ffe27a', 5); saveProgress();
  }
  for (const s of stamps) if (!STAMPED.has(s.n) && Math.abs(s.x - P.x) < 3 && s.far <= 40) { STAMPED.add(s.n); toast = { text: '📮 Stamp: ' + s.n, t: 3 }; saveProgress(); }
  // hold up / down on the street: turn into a side road at a junction, or step off onto the map
  const still = P.onG && !P.plat && !P.ride && P.dashT <= 0 && !K.j();
  upT = still && K.u() ? upT + 1 : 0; downT = still && K.d() ? downT + 1 : 0;
  if (upT === 8) act(1); if (downT === 8) act(-1);
}
const windDir = () => (gameDate().getUTCMonth() >= 5 && gameDate().getUTCMonth() <= 10) ? 1 : -1;

function move(vy) {
  const hw = P.w / 2, wasOnG = P.onG, prevY = P.y;
  // ---- X ----
  let nx = P.x + P.vx * TICK;
  const lo = stg.s0 + .5, hi = stg.s1 - .5;
  if (nx < lo || nx > hi) { nx = clamp(nx, lo, hi); P.vx = 0; }
  const boxes = near('box', nx - 3, nx + 3);
  for (const b of boxes) {
    if (P.y + P.h <= b.y0 + .02 || P.y >= b.y1 - .02) continue;
    if (nx + hw > b.x0 && nx - hw < b.x1) {
      if (P.x <= (b.x0 + b.x1) / 2) nx = b.x0 - hw - 1e-4; else nx = b.x1 + hw + 1e-4;
      if (P.dashT <= 0) P.vx = 0;
    }
  }
  P.x = nx;
  // ground in front rising faster than a step is a wall (steep cuts on the mountain trail)
  // ---- Y ----
  let ny = P.y + vy * TICK;
  const g = gh(P.x);
  const goingDown = P.vy <= 0;
  const lowest = (wasOnG && goingDown && P.dashT <= 0) ? ny - .45 : ny;
  let best = -Infinity, bp = null;
  if (goingDown) {
    if (g >= lowest) best = g;
    if (P.drop <= 0) {
      for (const p of near('plat', P.x - 1, P.x + 1)) if (P.x + hw > p.x0 && P.x - hw < p.x1 && prevY >= p.y - .02 && p.y >= lowest && p.y > best) { best = p.y; bp = p; }
      for (const v of vehicles) { const t = v.roofY; if (P.x + hw > v.x0 && P.x - hw < v.x1 && prevY >= t - .45 && t >= lowest - .2 && t > best) { best = t; bp = v; } }
    }
    for (const b of boxes) if (P.x + hw > b.x0 + .02 && P.x - hw < b.x1 - .02 && prevY >= b.y1 - .05 && b.y1 >= lowest && b.y1 > best) { best = b.y1; bp = { solid: 1 }; }
  }
  let landed = false;
  if (best > -Infinity) { ny = best; landed = true; }
  else if (ny < g) { ny = g; landed = goingDown; }
  // ceilings (solid boxes only), with corner correction: slide round an edge you barely clip
  if (!landed && P.vy > 0) for (const b of boxes) {
    if (P.x + hw > b.x0 && P.x - hw < b.x1 && ny + P.h > b.y0 && prevY + P.h <= b.y0 + .05) {
      if (P.x + hw - b.x0 < .4) { P.x = b.x0 - hw - 1e-3; continue; }
      if (b.x1 - (P.x - hw) < .4) { P.x = b.x1 + hw + 1e-3; continue; }
      ny = b.y0 - P.h; P.vy = 0; P.jumping = false;
    }
  }
  if (landed && !wasOnG && prevY - ny > -1) { const s = Math.min(1, -P.vy / MAXF); P.land = .12 * s; if (s > .5) puff(P.x, ny, 3 + s * 4); }
  P.y = ny; P.onG = landed;
  if (landed) { P.vy = 0; P.jumping = false; P.plat = bp && !bp.roofY ? bp : null; P.ride = bp && bp.roofY ? bp : null; }
  else { P.plat = null; P.ride = null; }
  // wall contact for slides & wall-jumps
  P.wallC = 0;
  if (!P.onG) for (const b of boxes) {
    if (P.y + P.h <= b.y0 + .2 || P.y >= b.y1 - .2) continue;
    if (Math.abs(P.x + hw - b.x0) < .08) P.wallC = 1;
    if (Math.abs(P.x - hw - b.x1) < .08) P.wallC = -1;
  }
}

const npcs = [], vehicles = [];
let npcFill = true; // right after arriving, people are already around instead of walking in
function townness(c) { c = clamp(c | 0, 0, N - 1); return GT[c] === 4 ? 1 : GT[c] === 5 || GT[c] === 7 ? .5 : .15; }
function updateNPCs(dt, h) {
  const night = h < 5 || h > 21;
  for (let i = npcs.length - 1; i >= 0; i--) if (Math.abs(npcs[i].x - P.x) > 70 || npcs[i].x < stg.s0 + 1 || npcs[i].x > stg.s1 - 1) npcs.splice(i, 1);
  const target = night ? 2 : Math.round(3 + 9 * townness(P.x));
  const edge = VW / 2 / TS + 2;
  if (npcs.length >= target) npcFill = false;
  if (npcs.length < target && (npcFill || Math.random() < .1)) {
    const x = npcFill ? P.x + (Math.random() * 2 - 1) * edge * 1.6 : P.x + (Math.random() < .5 ? -1 : 1) * (edge + Math.random() * 15);
    if (x > stg.s0 + 2 && x < stg.s1 - 2 && Math.random() < townness(x) + .2)
      npcs.push({ x, vx: (Math.random() < .5 ? -1 : 1) * 1.2,  t: 0, face: 1, shirt: SHIRTS[(Math.random() * SHIRTS.length) | 0], skin: SKINS[(Math.random() * 4) | 0], kid: Math.random() < .25, anim: 0, say: '', sayT: 0, said: false });
  }
  for (const n of npcs) {
    n.t -= dt;
    if (n.t <= 0) { n.vx = Math.random() < .3 ? 0 : (Math.random() < .5 ? -1 : 1) * (1 + Math.random() * .8) * (wx.rain > .4 ? 1.5 : 1); n.t = 2 + Math.random() * 5; }
    n.x = clamp(n.x + n.vx * dt, stg.s0 + 1, stg.s1 - 1);
    if (n.vx) { n.face = Math.sign(n.vx); n.anim += dt * 8; }
    const d = Math.abs(n.x - P.x);
    if (d < 3 && !n.said) { n.said = true; n.say = npcLine(h); n.sayT = 3; n.vx = 0; n.face = Math.sign(P.x - n.x) || 1; n.t = 2; }
    if (d > 10) n.said = false;
    n.sayT -= dt;
  }
}
const VT = { jeep: { len: 8, h: 2.7, cols: ['#c9ccd1', '#e63946', '#ffb703', '#2a9d8f', '#457b9d'] }, trike: { len: 3.4, h: 2.1, cols: ['#d62828', '#1d4e89', '#f4a261', '#2a9d8f'] }, car: { len: 5, h: 1.7, cols: ['#f1faee', '#264653', '#9b2226', '#6c757d', '#e9c46a'] } };
function updateVehicles(dt) {
  for (let i = vehicles.length - 1; i >= 0; i--) {
    const v = vehicles[i];
    v.x += v.vx * dt;
    const front = v.vx > 0 ? v.x + v.len : v.x;
    if (Math.abs(v.x - P.x) > 110 || front < stg.s0 || front > stg.s1) { if (P.ride === v) P.ride = null; vehicles.splice(i, 1); continue; }
    v.x0 = v.x + .3; v.x1 = v.x + v.len - .3;
    v.base = Math.max(gh(v.x + .5), gh(v.x + v.len - .5));
    v.roofY = v.base + v.h;
    v.wheel += v.vx * dt;
  }
  const road = !/footway|path|track|pedestrian|steps|cycleway/.test(HW[clamp(P.x | 0, 0, N - 1)] || '');
  if (vehicles.length < 4 && Math.random() < .03 && road) {
    const side = Math.random() < .5 ? -1 : 1, dir = Math.random() < .7 ? -side : side; // mostly coming toward you
    const r = Math.random(), type = r < .38 ? 'jeep' : r < .78 ? 'trike' : 'car', T = VT[type];
    const x = P.x + side * (VW / 2 / TS + 10 + Math.random() * 25);
    if (x > stg.s0 + 10 && x < stg.s1 - 10 && !vehicles.some(o => Math.abs(o.x - x) < 14))
      vehicles.push({ type, x, vx: dir * (type === 'trike' ? 5 + Math.random() * 2 : 7 + Math.random() * 4), len: T.len, h: T.h, col: T.cols[(Math.random() * T.cols.length) | 0], wheel: 0, x0: 0, x1: 0, base: 0, roofY: -1e9 });
  }
}

// ================= particles =================
const parts = [];
function burst(x, y, n, col, sp) { for (let i = 0; i < n; i++) { const a = Math.random() * Math.PI * 2, s = Math.random() * sp; parts.push({ x, y, vx: Math.cos(a) * s, vy: Math.sin(a) * s + 1, t: .4 + Math.random() * .3, col, g: 6 }); } }
function puff(x, y, n) { const col = wx.wet > .3 ? '#9fc3e6' : '#d9cdb4'; for (let i = 0; i < n; i++) parts.push({ x: x + (Math.random() - .5) * .6, y: y + .1, vx: (Math.random() - .5) * 4, vy: Math.random() * 1.5, t: .3 + Math.random() * .2, col, g: 2 }); }
const SX = x => Math.round((x - camX) * TS + VW / 2);
const SY = y => Math.round(VH * .5 - (y - camY) * TS);
function rect(x, y, w, h, c) { X.fillStyle = c; X.fillRect(x, y, w, h); }
const dim = (hex, k) => { const a = hx(hex.slice(1)); return rgb(a.map(v => clamp(v * k, 0, 255) | 0)); };
function noise1(x, s) { const i = Math.floor(x), f = x - i, u = f * f * (3 - 2 * f); return lerp(hash(i, s), hash(i + 1, s), u); }
let glow = []; // per-frame light sources in screen space

function drawSky(h) {
  let [top, bot] = skyCols(h);
  const grey = clamp(wx.cloud * .75 + wx.rain * .2, 0, .9);
  top = mix(top, [120, 128, 140].map(v => v * (1 - sky(h)[3])), grey); bot = mix(bot, [170, 176, 186].map(v => v * (1 - sky(h)[3])), grey);
  const gr = X.createLinearGradient(0, 0, 0, VH * .62); gr.addColorStop(0, rgb(top)); gr.addColorStop(1, rgb(bot));
  X.fillStyle = gr; X.fillRect(0, 0, VW, VH);
  const night = sky(h)[3];
  if (night > .3) for (let i = 0; i < 90; i++) { // stars
    const sx = (hash(i, 91) * VW * 1.3 - camX * .02 * TS) % VW, sy = hash(i, 92) * VH * .5;
    X.globalAlpha = (night - .3) * (1 - wx.cloud) * (.5 + .5 * Math.sin(now * 2 + i)); rect((sx + VW) % VW | 0, sy | 0, 1, 1, '#fff');
  }
  X.globalAlpha = 1;
  // sun / moon on an arc
  const sunUp = h > 5.5 && h < 18.7, t = sunUp ? (h - 5.5) / 13.2 : ((h + 24 - 18.7) % 24) / 10.8;
  const bx = VW * (.1 + .8 * t), by = VH * .5 - Math.sin(t * Math.PI) * VH * .38;
  X.globalAlpha = clamp(1 - wx.cloud * .9, 0, 1);
  if (sunUp) { rect(bx - 6, by - 6, 12, 12, '#fff3b0'); rect(bx - 8, by - 4, 16, 8, '#fff3b0'); rect(bx - 4, by - 8, 8, 16, '#fff3b0'); }
  else { rect(bx - 5, by - 5, 10, 10, '#e8ecf2'); rect(bx - 2, by - 4, 4, 3, '#c5ccd6'); rect(bx + 1, by + 1, 3, 2, '#c5ccd6'); }
  X.globalAlpha = 1;
}

function drawFar(h) {
  const hor = Math.round(VH * .52), c = clamp(Math.round(camX), 0, N - 1);
  const lake = LAKEV[c];
  const [, bot] = skyCols(h), dk = 1 - sky(h)[3] * .8;
  const haze = mix(bot, [150, 160, 175], .4);
  // Sierra Madre ridges (east) / Tagaytay ridge across the lake: two parallax layers
  for (const [par, amp, base, col, s] of [[.04, 34, 26, mix(haze, [70, 90, 120], .35), 1], [.1, 22, 10, mix(haze, [55, 85, 80], .55), 2]]) {
    X.fillStyle = rgb(col.map(v => v * dk));
    for (let x = 0; x < VW; x += 2) {
      const wxp = (x - VW / 2) / TS + camX * par;
      const hgt = base + noise1(wxp / 18, s) * amp + noise1(wxp / 5, s + 9) * amp * .25;
      X.fillRect(x, hor - hgt, 2, hgt + 2);
    }
  }
  // what lies below the horizon: open water of Laguna de Bay, or rolling farmland
  const elevM = gh(P.x) * MPT;
  const band = elevM < 25 ? VH : Math.round(14 + Math.sqrt(elevM) * 6); // from higher up you see more water before the near shore
  if (lake) {
    const wcol = mix(mix(bot, [60, 110, 160], .55), [30, 40, 60], sky(h)[3]);
    rect(0, hor, VW, VH - hor, rgb(wcol));
    X.fillStyle = rgb(mix(wcol, [255, 255, 255], .25));
    for (let i = 0; i < 40; i++) { const y = hor + 2 + (hash(i, 61) * band) | 0, x = ((hash(i, 62) * VW * 2 - camX * TS * .2 + now * 3 * (i % 3 + 1)) % VW + VW) % VW; X.fillRect(x | 0, y, 3 + (i % 4), 1); }
    // Talim Island on the horizon, fish pens and a bangka or two
    X.fillStyle = rgb(mix(haze, [60, 85, 90], .5).map(v => v * dk));
    const ix = (((-camX * TS * .06) % (VW * 2)) + VW * 2) % (VW * 2) - VW * .4;
    for (let x = 0; x < 90; x++) { const hh = Math.sin(x / 90 * Math.PI) * 9 + noise1(x / 7, 4) * 3; X.fillRect(ix + x, hor - hh, 1, hh + 1); }
    X.fillStyle = 'rgba(60,40,20,.55)';
    for (let i = 0; i < 26; i++) { const x = ((hash(i, 71) * VW * 2 - camX * TS * .3) % (VW * 1.5) + VW * 1.5) % (VW * 1.5), y = hor + 3 + hash(i, 72) * band * .9; X.fillRect(x | 0, y | 0, 10 + hash(i, 73) * 14 | 0, 1); }
    // far shore strip below the water when you are up high
    const shore = hor + band;
    if (shore < VH) { rect(0, shore, VW, VH - shore, rgb(mix([70, 110, 60], [20, 30, 25], sky(h)[3]))); }
  } else {
    rect(0, hor, VW, VH - hor, rgb(mix([96, 140, 74], [18, 26, 20], sky(h)[3]).map(v => v * (1 - wx.cloud * .15))));
    X.fillStyle = rgb(mix([70, 112, 58], [14, 20, 16], sky(h)[3]));
    for (let x = 0; x < VW; x += 3) { const wxp = (x - VW / 2) / TS + camX * .2; const t = noise1(wxp / 3, 8) * 5; X.fillRect(x, hor + 1, 3, t | 0); }
  }
  return hor;
}

function drawClouds(h) {
  const n = Math.round(4 + wx.cloud * 14), dark = wx.rain > .2 ? .55 : 1 - wx.cloud * .25, night = sky(h)[3];
  const base = mix([250, 250, 252], [120, 126, 136], 1 - dark), col = rgb(mix(base, [40, 44, 64], night * .9));
  X.fillStyle = col;
  for (let i = 0; i < n; i++) {
    const w = 30 + hash(i, 81) * 60, y = 8 + hash(i, 82) * VH * .3;
    const x = ((hash(i, 83) * (VW + 200) - camX * TS * (.05 + hash(i, 84) * .1) + now * (2 + wx.wind * 6)) % (VW + 200) + VW + 200) % (VW + 200) - 100;
    for (let k = 0; k < 5; k++) { const cx = x + k * w / 5, r = (6 + hash(i * 7 + k, 85) * 10) * (1 + wx.cloud * .4); circle(cx, y, r); }
    X.fillRect(x - 4, y, w + 10, 6 + wx.cloud * 6);
  }
}
function circle(cx, cy, r) { for (let dy = -r; dy <= r; dy += 2) { const w = Math.sqrt(r * r - dy * dy); X.fillRect(Math.round(cx - w), Math.round(cy + dy), Math.round(w * 2), 2); } }

// ---------- objects ----------
function drawTurbine(o) {
  const s = clamp(.55 - o.far / 500, .16, .55), hgt = 40 * s * TS, bx = SX(o.x), by = SY(o.base) + Math.round(o.far * .05);
  const hz = clamp(o.far / 300, 0, .7), tw = Math.max(1, Math.round(4 * s * 2));
  X.globalAlpha = 1 - hz * .5;
  X.fillStyle = '#e9edf0';
  for (let y = 0; y < hgt; y += 2) { const w = Math.max(1, Math.round(lerp(tw * 1.6, tw * .7, y / hgt))); X.fillRect(bx - (w >> 1), by - y - 2, w, 2); }
  const hy = by - hgt, ang = now * (.6 + wx.wind * 1.6) + o.ph, L = 20 * s * TS;
  X.fillRect(bx - 3, hy - 2, 7, 4);
  X.strokeStyle = '#f4f6f7'; X.lineWidth = Math.max(1, 2 * s * 2);
  for (let k = 0; k < 3; k++) { const a = ang + k * 2.094; X.beginPath(); X.moveTo(bx, hy); X.lineTo(bx + Math.cos(a) * L, hy + Math.sin(a) * L); X.stroke(); }
  rect(bx - 1, hy - 1, 3, 3, '#c9d0d6');
  X.globalAlpha = 1;
  glow.push({ x: bx, y: hy - 2, r: 4, c: '255,40,40', a: (Math.sin(now * 3 + o.ph) > .6 ? 1 : 0), night: 1 });
}
function window_(x, y, lit, f) {
  rect(x - 1, y - 1, 7, 8, '#f4efe1');
  if (lit) { glow.push({ x: x + 2, y: y + 3, r: 6, c: '255,200,110', win: [x, y, 5, 6] }); }
  rect(x, y, 5, 6, f ? '#3d5a73' : '#e9dfc0');
  rect(x + 2, y, 1, 6, f ? '#2b4357' : '#cdbf98'); rect(x, y + 3, 5, 1, f ? '#2b4357' : '#cdbf98');
}
function drawBld(b, h, night) {
  const L = SX(b.x0), Rr = SX(b.x1), Bm = SY(b.base), T = SY(b.top), w = Rr - L, dk = dim(b.wall, .82);
  const F = SY(b.gmin) + 2; if (F > Bm) rect(L + 1, Bm, w - 2, F - Bm, '#7d7468');
  rect(L, T, w, Bm - T, b.wall); rect(L, T, 1, Bm - T, dk); rect(Rr - 2, T, 2, Bm - T, dk); rect(L, Bm - 2, w, 2, dim(b.wall, .7));
  const litP = h > 17.8 || h < 5.5 ? .55 : h < 6.5 ? .3 : 0;
  for (let f = 0; f < b.st; f++) {
    const fy = SY(b.base + (f + 1) * FH) + 4;
    if (f > 0) rect(L, SY(b.base + f * FH), w, 1, dk);
    for (let x = L + 3, k = 0; x + 6 < Rr - 2; x += 10, k++) {
      if (f === 0 && Math.abs(x + 3 - SX(b.door) - 3) < 7) continue;
      if (f === 0 && b.store && x < L + 26) continue;
      window_(x, fy, hash(b.id * 31 + k, f + Math.floor(h)) < litP, b.kind === 41 || b.kind === 44 || hash(b.id, f) < .5);
    }
  }
  if (b.kind === 44) { rect(L + w / 2 - 4, T + 3, 8, 2, '#d62828'); rect(L + w / 2 - 1, T, 2, 8, '#d62828'); }
  if (b.kind === 40) { rect(L + (w >> 1), T - 14, 1, 8, '#5a4a3a'); rect(L + (w >> 1) - 2, T - 11, 5, 1, '#5a4a3a'); }
  // door, or a sari-sari store counter with its grille and snack packets
  const dx = SX(b.door);
  if (b.store) {
    rect(L + 2, Bm - 11, 22, 9, '#3b2b1f'); for (let k = 0; k < 10; k++) rect(L + 3 + k * 2, Bm - 10 + (k % 3), 1, 2, SHIRTS[(k + b.id) % SHIRTS.length]);
    for (let k = 0; k < 12; k++) rect(L + 2 + k * 2, Bm - 11, 1, 9, '#5d5148');
    rect(L + 2, Bm - 13, 22, 2, '#f1c40f');
  } else rect(dx, Bm - 13, 6, 13, '#5a3a22');
  if (b.kind !== 45 && b.kind !== 43 && b.kind !== 40) { rect(dx + 4, Bm - 7, 1, 1, '#e8c46a'); }
  for (const [x0, x1, y] of b.balc) { const yy = SY(y); rect(SX(x0), yy, SX(x1) - SX(x0), 1, '#4a3a2a'); rect(SX(x0), yy - 4, SX(x1) - SX(x0), 1, '#4a3a2a'); for (let x = SX(x0); x < SX(x1); x += 2) rect(x, yy - 4, 1, 4, '#4a3a2a'); }
  if (b.awn) { const [x0, x1, y, c] = b.awn, yy = SY(y); rect(SX(x0) - 1, yy, SX(x1) - SX(x0) + 2, 2, c); rect(SX(x0) - 1, yy + 2, SX(x1) - SX(x0) + 2, 1, dim(c, .7)); rect(SX(x1), yy, 1, Bm - yy, '#5a5048'); }
  // pitched corrugated roof
  const rh = SY(b.top) - SY(b.top + ROOFH);
  if (b.kind === 45 || b.kind === 43) { rect(L - 2, T - 3, w + 4, 3, b.roof); rect(L - 2, T, w + 4, 1, dim(b.roof, .6)); }
  else for (let i = 0; i < rh; i++) { const ins = (rh - i) * 2 - 3; X.fillStyle = i === 0 ? dim(b.roof, 1.15) : b.roof; X.fillRect(L + ins, T - rh + i, w - ins * 2, 1); }
  if (!(b.kind === 45 || b.kind === 43)) for (let x = L; x < Rr; x += 3) rect(x, T - 1, 1, 1, dim(b.roof, .7));
  if (b.tank !== undefined) { const tx = SX(b.tank), ty = SY(b.top + ROOFH + 1.4); rect(tx, ty, SX(b.tank + 1.2) - tx, SY(b.top + ROOFH) - ty, '#2f6db5'); rect(tx, ty + 3, SX(b.tank + 1.2) - tx, 1, '#255a96'); }
}
function flag(x, y) { rect(x, y, 12, 4, '#0038a8'); rect(x, y + 4, 12, 4, '#ce1126'); for (let i = 0; i < 4; i++) rect(x, y + i, 4 - i, 8 - i * 2 > 0 ? 8 - i * 2 : 1, '#fff'); rect(x + 1, y + 3, 2, 2, '#fcd116'); }
function drawLandmark(o, h, night) {
  const L = SX(o.x0), Rr = SX(o.x1), Bm = SY(o.base), w = Rr - L, y = v => SY(o.base + v);
  const F = SY(minG(o.x0, o.x1)) + 2; if (F > Bm && o.t !== 'floating') rect(L, Bm, w, F - Bm, '#7d7468');
  switch (o.t) {
    case 'church': {
      const stone = '#c9b48f', dk = '#a8936e';
      const nL = L + 40, wn = w - 40, cx = nL + wn / 2, ph = 22;
      rect(nL, y(9.2), wn, Bm - y(9.2), stone); // nave facade
      for (let k = 0; k < ph; k++) { const ww = Math.round(wn * (k + 1) / ph); rect(Math.round(cx - ww / 2), y(9.2) - ph + k, ww, 1, k === 0 ? dk : stone); } // pediment
      rect(nL - 1, y(9.2), wn + 2, 2, '#b29f7a');
      for (let yy = y(9.2) + 2; yy < Bm; yy += 3) for (let x = nL + ((yy / 3) % 2) * 3; x < Rr; x += 6) rect(x, yy, 1, 3, dk);
      for (const px of [nL + 2, nL + wn / 2 - 14, nL + wn / 2 + 12, Rr - 5]) rect(Math.round(px), y(9.2) + 2, 3, Bm - y(9.2) - 2, '#d8c7a2'); // pilasters
      rect(cx - 7, Bm - 26, 14, 26, '#4a2f1f'); rect(cx - 5, Bm - 30, 10, 4, '#4a2f1f'); rect(cx - 1, Bm - 24, 1, 24, '#2e1c12');
      rect(cx - 4, y(7.5), 8, 8, '#6d4f2f'); rect(cx - 3, y(7.5) + 1, 6, 6, night ? '#ffd27a' : '#8fb3c9');
      rect(cx - 1, y(9.2) - ph - 9, 2, 10, '#e8e0cf'); rect(cx - 4, y(9.2) - ph - 6, 8, 2, '#e8e0cf');
      // belfry: four stages, arched openings, a bell
      rect(L, y(16), 40, Bm - y(16), stone);
      for (let yy = y(16); yy < Bm; yy += 3) for (let x = L + ((yy / 3) % 2) * 3; x < L + 40; x += 6) rect(x, yy, 1, 3, dk);
      for (const v of [4, 7.6, 11.2, 14.8]) { rect(L - 2, y(v), 44, 2, '#b29f7a'); }
      for (const v of [6, 9.6, 13.2]) { rect(L + 14, y(v) - 6, 12, 12, '#2a1f18'); rect(L + 16, y(v) - 8, 8, 2, '#2a1f18'); }
      rect(L + 18, y(13.2) - 5, 5, 5, '#c8a640'); rect(L + 4, y(16) - 6, 32, 6, stone); rect(L + 19, y(16) - 16, 2, 10, '#e8e0cf'); rect(L + 15, y(16) - 13, 10, 2, '#e8e0cf');
      if (night) glow.push({ x: L + 70, y: Bm - 20, r: 30, c: '255,200,120' });
      break;
    }
    case 'hall': {
      rect(L, y(7.6), w, Bm - y(7.6), '#efe9da'); rect(L - 2, y(7.6) - 4, w + 4, 4, '#d9d2c0');
      for (const v of [2.4, 4.8]) { rect(L, y(v), w, 2, '#cfc6b0'); for (let x = L; x < Rr; x += 2) rect(x, y(v) - 5, 1, 5, '#9c947f'); rect(L, y(v) - 5, w, 1, '#9c947f'); }
      for (let x = L + 4; x < Rr - 4; x += 16) rect(x, y(7.6), 4, Bm - y(7.6), '#fbf8ef');
      for (let f = 0; f < 3; f++) for (let x = L + 10; x < Rr - 8; x += 16) window_(x, y(2.4 * (f + 1)) + 6, night && hash(x, f) < .5, 1);
      rect(L + w / 2 - 20, y(7.6) + 2, 40, 6, '#1d3557');
      rect(L + w / 2 - 7, Bm - 16, 14, 16, '#6b4a2b');
      rect(SX(o.x0 + 17.1), y(12.8), 1, y(7.6) - y(12.8), '#d8d8d8'); flag(SX(o.x0 + 17.2) + 1, y(12.8) + 1 + Math.round(Math.sin(now * 4) * .6));
      break;
    }
    case 'parola': {
      for (let yy = y(12.5); yy < Bm; yy++) { const k = Math.floor((Bm - yy) / 10) % 2; const ww = Math.round(lerp(28, 18, (Bm - yy) / (Bm - y(12.5)))); rect(L + 20 - (ww >> 1), yy, ww, 1, k ? '#c0392b' : '#f4f1ea'); }
      for (const v of [4.5, 8.5]) rect(L + 6, y(v), 28, 2, '#5b5b5b');
      rect(L, y(12.5), 40, 2, '#3f3f3f'); for (let x = L; x < L + 40; x += 3) rect(x, y(12.5) - 4, 1, 4, '#3f3f3f'); rect(L, y(12.5) - 4, 40, 1, '#3f3f3f');
      rect(L + 13, y(14.2), 14, y(12.5) - y(14.2), '#ffe9a3'); rect(L + 11, y(14.6), 18, 3, '#9b2c2c'); rect(L + 18, y(15.4), 4, 3, '#9b2c2c');
      if (night) glow.push({ x: L + 20, y: y(13.4), r: 40, c: '255,240,190', beam: 1 });
      break;
    }
    case 'market': {
      for (let x = L; x <= Rr; x += 24) rect(x, y(4.2), 2, Bm - y(4.2), '#6a6a6a');
      rect(L - 4, y(4.2) - 4, w + 8, 4, '#3d6fa3'); rect(L - 4, y(4.2), w + 8, 1, '#24476e');
      for (let k = 0; k < 9; k++) { const sx = L + 6 + k * 23; rect(sx, Bm - 8, 16, 2, '#8a6a45'); rect(sx + 1, Bm - 6, 1, 6, '#6a4a2a'); rect(sx + 14, Bm - 6, 1, 6, '#6a4a2a');
        for (let i = 0; i < 7; i++) rect(sx + 1 + i * 2, Bm - 10, 2, 2, ['#e63946', '#ffb703', '#6a994e', '#f4a261', '#b5838d'][(i + k) % 5]); rect(sx + 3, y(4.2) + 2, 2, 6, '#e9c46a'); }
      for (let k = 0; k < 5; k++) { const bx = SX(o.x0 + 2 + k * 5); rect(bx, SY(o.base + 1.2), SX(o.x0 + 3.4 + k * 5) - bx, SY(o.base) - SY(o.base + 1.2), '#a0703c'); rect(bx, SY(o.base + .6), 11, 1, '#7a5228'); }
      break;
    }
    case 'oval': { rect(L, Bm - 3, w, 3, '#b86e45'); for (let x = L; x < Rr; x += 8) rect(x, Bm - 3, 4, 1, '#f4efe1'); rect(SX(o.x0 + 9), y(2.2), 32, 2, '#7a5a3a'); rect(SX(o.x0 + 9), y(2.2), 2, Bm - y(2.2), '#7a5a3a'); rect(SX(o.x0 + 13) - 2, y(2.2), 2, Bm - y(2.2), '#7a5a3a'); break; }
    case 'floating': {
      rect(L - 10, Bm - 4, w + 20, 10, '#3e78b2'); for (let x = L + 4; x < Rr; x += 10) rect(x, y(3.6), 2, Bm - y(3.6) + 4, '#6b4a2b');
      rect(L + 12, y(3.6), w - 24, 2, '#8a6a45'); rect(L + 10, y(3.6) - 2, w - 20, 2, '#d9b36a');
      for (let i = 0; i < 10; i++) rect(L + 8 + i, y(3.6) - 12 + i, w - 16 - i * 2, 1, '#c9a45a');
      break;
    }
    case 'viewpoint': { rect(L + 8, y(1.5), 64, 2, '#8a6a45'); for (let x = L + 8; x < L + 72; x += 10) rect(x, y(1.5), 2, Bm - y(1.5), '#6b4a2b'); rect(L + 8, y(1.5) - 7, 64, 1, '#6b4a2b'); for (let x = L + 8; x < L + 72; x += 4) rect(x, y(1.5) - 7, 1, 7, '#6b4a2b'); rect(L + 30, y(1.5) - 4, 10, 2, '#a07850'); break; }
    case 'arch': { rect(L, y(5.6), 6, Bm - y(5.6), '#d9d2c0'); rect(Rr - 6, y(5.6), 6, Bm - y(5.6), '#d9d2c0'); rect(L - 2, y(5.6) - 2, w + 4, 8, '#2f6b3a'); rect(L + 4, y(5.6) + 1, w - 8, 2, '#f4efe1'); break; }
    case 'visitor': {
      rect(L, y(4.6), w, Bm - y(4.6), '#f0ede4'); rect(L - 2, y(4.6) - 3, w + 4, 3, '#2f7f86'); rect(SX(o.x0 + 9), y(2.3), SX(o.x0 + 13) - SX(o.x0 + 9), 2, '#8a6a45');
      for (let x = L + 4; x < Rr - 6; x += 12) window_(x, y(4.6) + 5, night, 1); rect(L + 30, Bm - 14, 10, 14, '#3b5d7a'); break;
    }
    case 'summit': {
      for (let i = 0; i < 4; i++) rect(L + 14 - i * 3, Bm - 4 - i * 3, 36 - (3 - i) * 3, 4, ['#7d776c', '#8e877b', '#a29a8b', '#b3ab9b'][i]);
      rect(L + 30, y(5), 1, Bm - y(5), '#d8d8d8'); flag(L + 31, y(5) + 1 + Math.round(Math.sin(now * 5) * .7));
      rect(L + 2, Bm - 14, 14, 8, '#8a6a45'); rect(L + 8, Bm - 6, 2, 6, '#6b4a2b');
      break;
    }
    case 'hospital': {
      rect(L, y(4.8), w, Bm - y(4.8), '#f4f6f4'); rect(L - 2, y(4.8) - 3, w + 4, 3, '#2f7f86'); rect(L, y(2.3), w, 2, '#c8d4d0');
      for (let f = 0; f < 2; f++) for (let x = L + 6; x < Rr - 6; x += 12) window_(x, y(2.4 * (f + 1)) + 6, night && hash(x, f) < .6, 1);
      rect(L + w / 2 - 6, y(4.8) + 3, 12, 3, '#d62828'); rect(L + w / 2 - 1.5, y(4.8) - 1, 3, 11, '#d62828'); rect(L + w / 2 - 6, Bm - 14, 12, 14, '#6fa8b8');
      break;
    }
  }
}
function drawTree(o, night) {
  const x = SX(o.x), b = SY(o.base), top = SY(o.base + o.h), s = o.s;
  if (o.t === 'palm') {
    for (let yy = b; yy > top; yy--) rect(x + Math.round(Math.sin((b - yy) / 18) * 3), yy, 2, 1, (yy % 4) ? '#8a6d4a' : '#6e563a');
    const tx = x + Math.round(Math.sin((b - top) / 18) * 3) + 1, sw = Math.sin(now * (1 + wx.wind * 3) + o.x) * (1 + wx.wind * 2);
    X.fillStyle = '#3f8f3a';
    for (let k = 0; k < 7; k++) { const a = -Math.PI / 2 + (k - 3) * .52, L = 14 + (k % 2) * 3; for (let i = 0; i < L; i++) X.fillRect(tx + Math.round(Math.cos(a) * i + sw * i / L), top + Math.round(Math.sin(a) * i * .55 + i * i / L * .45), 2, 1); }
    rect(tx - 2, top + 1, 2, 2, '#7a5a2a'); rect(tx + 1, top + 2, 2, 2, '#7a5a2a');
    return;
  }
  // acacia / mango: trunk and a lumpy crown wide enough to stand on
  const cw = Math.round((2.2 + hash(o.x | 0, 8) * 1.6) * TS), ct = SY(o.base + o.h + 1.6);
  rect(x - 2, top, 4, b - top, '#6e4a2e'); rect(x - 1, top, 1, b - top, '#8a6040');
  const g1 = s < .5 ? '#3f7d3a' : '#4d8a34', g2 = s < .5 ? '#2f6530' : '#3a6f2a', g3 = '#6aa84f';
  X.fillStyle = g2; circle(x - cw * .5, ct + 9, 7); circle(x + cw * .5, ct + 9, 7); circle(x, ct + 10, 9);
  X.fillStyle = g1; circle(x - cw * .35, ct + 5, 7); circle(x + cw * .35, ct + 5, 7); circle(x, ct + 4, 8);
  X.fillStyle = g3; for (let i = 0; i < 6; i++) X.fillRect(x - cw * .6 + hash(o.x | 0, 40 + i) * cw * 1.2, ct + 1 + hash(o.x | 0, 50 + i) * 8, 3, 1);
  rect(x - cw, ct, cw * 2, 1, g1);
}
function drawProp(o, h, night) {
  const x = SX(o.x), b = SY(o.base);
  switch (o.t) {
    case 'lamp': rect(x, b - 34, 2, 34, '#4b4f55'); rect(x, b - 34, 8, 2, '#4b4f55'); rect(x + 5, b - 32, 4, 2, night ? '#ffe9b0' : '#d0d4d8'); break;
    case 'banana': rect(x, b - 12, 3, 12, '#7fa35a'); X.fillStyle = '#5c9a3e'; for (let k = 0; k < 5; k++) { const a = -2.6 + k * .55; for (let i = 0; i < 10; i++) X.fillRect(x + 1 + Math.round(Math.cos(a) * i), b - 12 + Math.round(Math.sin(a) * i * .6 + i * i * .04), 3, 1); } break;
    case 'bamboo': for (let k = 0; k < 6; k++) { const bx = x - 6 + k * 2 + (k % 2), hh = 30 + hash(o.x | 0, k) * 22; for (let yy = 0; yy < hh; yy++) rect(bx + Math.round(Math.sin(now + k) * yy / hh * wx.wind * 2), b - yy, 1, 1, yy % 7 ? '#8fb34a' : '#5f7d2e'); rect(bx - 2, b - hh + 4, 5, 1, '#6c9a3a'); } break;
    case 'bush': X.fillStyle = '#3f7d3a'; circle(x, b - 3, 4); circle(x + 4, b - 2, 3); X.fillStyle = '#5a9b45'; circle(x - 1, b - 4, 2); break;
    case 'boulder': rect(x - 6, b - 8, 13, 9, '#8d8a83'); rect(x - 5, b - 9, 10, 2, '#a7a39a'); rect(x - 6, b - 2, 13, 2, '#6f6c66'); break;
    case 'crates': rect(x - 5, b - 8, 10, 8, '#a0703c'); rect(x - 5, b - 4, 10, 1, '#7a5228'); if (hash(o.x | 0, 5) < .5) { rect(x - 4, b - 16, 9, 8, '#b58048'); rect(x - 4, b - 12, 9, 1, '#7a5228'); } break;
    case 'hoop': rect(x, b - 29, 2, 29, '#4b4f55'); rect(x, b - 29, 10, 1, '#4b4f55'); rect(x + 1, b - 31, 11, 6, '#f4efe1'); rect(x + 4, b - 27, 5, 2, '#d62828'); rect(x + 4, b - 24, 6, 1, '#e76f51'); break;
    case 'tank': { const t = SY(o.base + 6), m = SY(o.base + 3.4); rect(x - 8, t, 16, m - t, '#2f6db5'); rect(x - 8, t + 4, 16, 1, '#255a96'); rect(x - 7, m, 1, b - m, '#5a5a5a'); rect(x + 6, m, 1, b - m, '#5a5a5a'); for (let yy = m; yy < b; yy += 5) rect(x - 7, yy, 14, 1, '#6a6a6a'); break; }
    case 'billboard': { const t = SY(o.base + 6), m = SY(o.base + 3.2); rect(x - 10, m, 2, b - m, '#5a5a5a'); rect(x + 8, m, 2, b - m, '#5a5a5a'); rect(x - 16, t, 32, m - t, '#f4efe1'); rect(x - 15, t + 1, 30, m - t - 2, ['#e63946', '#2a9d8f', '#ffb703', '#457b9d'][(o.s * 4) | 0]); rect(x - 12, t + 5, 18, 3, '#fff'); rect(x - 12, t + 11, 12, 2, '#fff'); break; }
    case 'chicken': { const bob = Math.sin(now * 6 + o.x) > .7 ? 1 : 0; rect(x, b - 4 + bob, 4, 3, o.s < .5 ? '#f4efe1' : '#a0522d'); rect(x + 3, b - 6 + bob, 2, 2, o.s < .5 ? '#f4efe1' : '#a0522d'); rect(x + 4, b - 7 + bob, 1, 1, '#d62828'); rect(x + 5, b - 5 + bob, 1, 1, '#e9a23b'); rect(x + 1, b - 1, 1, 1, '#e9a23b'); break; }
    case 'carabao': { rect(x - 8, b - 9, 16, 6, '#4a4a52'); rect(x + 7, b - 10, 5, 4, '#4a4a52'); rect(x + 6, b - 12, 2, 2, '#d8d0c0'); rect(x + 11, b - 12, 2, 2, '#d8d0c0'); for (const lx of [-7, -4, 3, 6]) rect(x + lx, b - 3, 2, 3, '#3b3b42'); break; }
    case 'egret': rect(x, b - 6, 4, 3, '#fbfbf6'); rect(x + 3, b - 9, 1, 4, '#fbfbf6'); rect(x + 4, b - 9, 2, 1, '#e9a23b'); rect(x + 1, b - 3, 1, 3, '#2b2b2b'); break;
    case 'bench': rect(x - 6, b - 4, 12, 2, '#8a6a45'); rect(x - 5, b - 2, 1, 2, '#5a4a3a'); rect(x + 4, b - 2, 1, 2, '#5a4a3a'); break;
    case 'boat': { const bb = b - 6 + Math.round(Math.sin(now * 2 + o.x)); rect(x - 14, bb, 28, 3, '#f4efe1'); rect(x - 12, bb + 3, 24, 1, '#2a9d8f'); rect(x - 22, bb + 1, 44, 1, '#8a6a45'); rect(x - 1, bb - 12, 1, 12, '#6b4a2b'); break; }
    case 'tomb': { const t = SY(o.base + o.h); rect(x - 7, t, 14, b - t + 4, o.s < .5 ? '#e9e5dc' : '#d6d0c4'); rect(x - 7, t, 14, 1, '#bdb6a8'); rect(x - 1, t + 2, 3, 1, '#9e978a'); if (o.s < .3) { rect(x, t - 5, 1, 5, '#9e978a'); rect(x - 2, t - 4, 5, 1, '#9e978a'); } break; }
    case 'kubo': { const fl = SY(o.base + 1.5), rf = SY(o.base + 4); for (const dx of [-13, -5, 4, 12]) rect(x + dx, fl, 2, b - fl, '#6b4a2b'); rect(x - 15, fl, 30, 2, '#8a6a45'); rect(x - 13, rf + 5, 26, fl - rf - 5, '#c9a45a'); for (let xx = x - 13; xx < x + 13; xx += 3) rect(xx, rf + 5, 1, fl - rf - 5, '#a8843f'); rect(x - 3, fl - 9, 6, 9, '#5a3a22');
      for (let i = 0; i < 8; i++) rect(x - 15 + i, rf + 6 - i, 30 - i * 2, 1, i % 2 ? '#b8923f' : '#c9a24a'); break; }
    case 'shed': { const t = SY(o.base + 2.8); rect(x - 13, t, 26, 3, '#2a9d8f'); rect(x - 12, t + 3, 2, b - t - 3, '#5a5a5a'); rect(x + 10, t + 3, 2, b - t - 3, '#5a5a5a'); rect(x - 9, b - 5, 18, 2, '#8a6a45'); rect(x - 7, t - 8, 14, 7, '#ffd23f'); rect(x - 5, t - 6, 10, 1, '#1d3557'); rect(x - 5, t - 4, 6, 1, '#1d3557'); break; }
  }
}

// ---------- vehicles & people ----------
function drawVehicle(v, night) {
  const L = SX(v.x), Rr = SX(v.x + v.len), Bm = SY(v.base), T = SY(v.roofY), w = Rr - L, f = v.vx > 0 ? 1 : -1;
  const wheel = (cx) => { rect(cx - 3, Bm - 6, 7, 6, '#1b1b1b'); rect(cx - 1, Bm - 4, 3, 2, '#9a9a9a'); const k = Math.floor(v.wheel * 3) % 2; rect(cx - (k ? 2 : 0), Bm - 3 - (k ? 0 : 2), k ? 5 : 1, k ? 1 : 5, '#6a6a6a'); };
  const fx = (a, ww) => f > 0 ? L + a : Rr - a - ww; // x within the body, measured from the back
  if (v.type === 'jeep') {
    rect(L, T + 3, w, Bm - T - 7, v.col); rect(L, T + 1, w, 2, '#d9dde2'); rect(L, T, w, 1, '#9aa1a8');
    for (let i = 0; i < 4; i++) rect(fx(6 + i * 9, 7), T + 5, 7, 6, '#1e2a36');
    rect(L, T + 13, w, 2, '#e63946'); rect(L, T + 16, w, 1, '#ffd23f');
    rect(fx(w, 10), T + 9, 10, Bm - T - 13, v.col); rect(fx(w + 7, 3), T + 9, 3, 6, '#cfd3d8'); rect(fx(w + 4, 3), T + 4, 2, 5, '#9aa1a8');
    rect(fx(-2, 3), Bm - 8, 3, 4, '#cfd3d8');
    wheel(fx(10, 0)); wheel(fx(w - 4, 0));
    if (night) glow.push({ x: fx(w + 9, 0), y: Bm - 9, r: 14, c: '255,240,200' });
  } else if (v.type === 'trike') {
    rect(L, T + 2, 16, Bm - T - 8, v.col); rect(L + 1, T, 14, 2, dim(v.col, .7)); rect(fx(2, 10), T + 4, 10, 6, '#1e2a36');
    rect(fx(16, 10), Bm - 12, 10, 3, '#2b2b2b'); rect(fx(22, 2), Bm - 16, 2, 6, '#4b4f55');
    wheel(fx(6, 0)); wheel(fx(24, 0));
    if (night) glow.push({ x: fx(27, 0), y: Bm - 13, r: 10, c: '255,240,200' });
  } else {
    rect(L, Bm - 11, w, 7, v.col); rect(fx(8, 22), T, 22, Bm - 11 - T, v.col); rect(fx(10, 8), T + 2, 8, 5, '#26394d'); rect(fx(20, 8), T + 2, 8, 5, '#26394d');
    wheel(fx(8, 0)); wheel(fx(w - 8, 0));
    if (night) { glow.push({ x: fx(w + 2, 0), y: Bm - 9, r: 14, c: '255,240,200' }); }
  }
}
function drawPerson(x, b, o) {
  const k = o.kid ? 2 : 0, step = o.moving ? Math.floor(o.anim) % 4 : 0, f = o.face;
  const r = (dx, dy, w, h, c) => rect(f > 0 ? x - 4 + dx : x + 4 - dx - w, b - 14 + k + dy, w, h, c);
  if (o.umb) { rect(x - 7, b - 21 + k, 14, 2, o.umb); rect(x - 5, b - 22 + k, 10, 1, o.umb); rect(x, b - 19 + k, 1, 6, '#333'); }
  r(2, 0, 5, 2, o.hair || '#1b1b1b'); r(1, 1, 2, 3, o.hair || '#1b1b1b');
  r(2, 2, 5, 3, o.skin); r(5, 3, 1, 1, '#111');
  r(1, 5, 6, 4 - (k ? 1 : 0), o.shirt); r(1, 9 - (k ? 1 : 0), 6, 2, o.pants || '#264b8c');
  const ly = 11 - (k ? 1 : 0);
  if (step === 1) { r(1, ly, 2, 2, o.skin); r(5, ly, 2, 1, o.skin); }
  else if (step === 3) { r(2, ly, 2, 1, o.skin); r(5, ly, 2, 2, o.skin); }
  else { r(2, ly, 2, 2, o.skin); r(5, ly, 2, 2, o.skin); }
  r(1, 13 - k, 3, 1, '#7a4a2a'); r(5, 13 - k, 3, 1, '#7a4a2a');
}
function drawPlayer() {
  const x = SX(P.x), b = SY(P.y);
  for (const g of P.ghosts) { X.globalAlpha = g.t * 2; drawPerson(SX(g.x), SY(g.y), { face: g.face, skin: '#ffe9b0', shirt: '#ffe9b0', hair: '#ffe9b0', pants: '#ffe9b0' }); }
  X.globalAlpha = 1;
  if (P.bike) { rect(x - 9, b - 5, 5, 5, '#222'); rect(x + 4, b - 5, 5, 5, '#222'); rect(x - 7, b - 3, 1, 1, '#aaa'); rect(x + 6, b - 3, 1, 1, '#aaa'); rect(x - 6, b - 6, 12, 1, '#d62828'); rect(x + 3 * P.face, b - 9, 1, 3, '#888'); }
  const state = P.dashT > 0 ? 'dash' : P.wallC && !P.onG && P.vy < 0 ? 'wall' : !P.onG ? (P.vy > 0 ? 'jump' : 'fall') : Math.abs(P.vx) > .5 ? 'run' : 'idle';
  const f = P.face, sq = P.land > 0 ? 1 : 0;
  const r = (dx, dy, w, h, c) => rect(f > 0 ? x - 4 + dx : x + 4 - dx - w, b - 14 + dy + (dy > 6 ? 0 : sq), w, h, c);
  const skin = '#c68c5a', shirt = '#ffb703', pants = '#1d3557';
  r(1, 0, 7, 2, '#d62828'); r(6, 2, 3, 1, '#a61e1e'); r(1, 2, 1, 2, '#1b1b1b');           // cap
  r(2, 2, 5, 3, skin); r(5, 3, 1, 1, '#111');                                                 // face
  r(1, 5, 6, 4, shirt); r(1, 5, 6, 1, '#ffd166');                                             // shirt
  if (state === 'wall') { r(7, 1, 2, 4, skin); } else if (state === 'jump') { r(6, 3, 2, 3, skin); r(0, 5, 2, 2, skin); }
  else if (state === 'run') { const a = Math.floor(P.anim) % 4; r(a < 2 ? 6 : 0, 6, 2, 2, skin); } else r(3, 6, 2, 3, skin);
  r(1, 9, 6, 2, pants);
  if (P.bike) { r(2, 11, 2, 2, skin); r(5, 11, 2, 1, skin); }
  else if (state === 'run') { const a = Math.floor(P.anim) % 4; if (a === 0) { r(0, 11, 2, 2, skin); r(6, 11, 2, 1, skin); } else if (a === 2) { r(1, 11, 2, 1, skin); r(5, 11, 3, 2, skin); } else { r(2, 11, 2, 2, skin); r(4, 11, 2, 2, skin); } r(0, 13, 3, 1, '#7a4a2a'); r(5, 13, 3, 1, '#7a4a2a'); }
  else if (state === 'jump' || state === 'fall' || state === 'dash') { r(2, 11, 5, 1, skin); r(1, 12, 2, 1, '#7a4a2a'); r(6, 12, 2, 1, '#7a4a2a'); }
  else { r(2, 11, 2, 2, skin); r(5, 11, 2, 2, skin); r(1, 13, 3, 1, '#7a4a2a'); r(5, 13, 3, 1, '#7a4a2a'); }
}
function drawSuman(it) {
  const x = SX(it.x), y = SY(it.y) + Math.round(Math.sin(now * 3 + it.id) * 1.5);
  rect(x - 3, y - 2, 7, 4, '#5f9e3a'); rect(x - 2, y - 3, 5, 1, '#78b84d'); rect(x, y - 2, 1, 4, '#d8c38a'); rect(x - 4, y - 1, 1, 2, '#3f7a28'); rect(x + 4, y - 1, 1, 2, '#3f7a28');
  if ((now * 4 + it.id) % 3 < .3) rect(x + 3, y - 5, 1, 1, '#fff');
}

function drawGround(h) {
  const night = sky(h)[3], wet = wx.wet;
  const shade = (hex) => hex;
  for (let px = 0; px < VW; px++) {
    const wxp = camX + (px - VW / 2) / TS, c = clamp(Math.floor(wxp), stg.s0, stg.s1 - 1), g = GT[c];
    const top = SY(gh(clamp(wxp, stg.s0 + .01, stg.s1 - .01)));
    if (top >= VH) continue;
    const trail = /footway|path|track|pedestrian|steps/.test(HW[c] || '');
    let y = top;
    const band = (hgt, col) => { if (y < VH) { X.fillStyle = col; X.fillRect(px, y, 1, hgt); } y += hgt; };
    if (g === 3) { // bridge deck over the river
      band(1, '#cfc8b8'); band(3, '#55585e'); band(2, '#a49d90');
      X.fillStyle = (px % 6 < 2) ? '#cfc8b8' : 'rgba(0,0,0,0)'; X.fillRect(px, top - 6, 1, 6); if (px % 6 === 0) rect(px, top - 7, 1, 7, '#b9b2a2'); rect(px, top - 7, 1, 1, '#d8d2c4');
      band(18, '#3a76b0'); X.fillStyle = 'rgba(255,255,255,.3)'; if ((px + Math.floor(now * 8)) % 9 === 0) X.fillRect(px, top + 9 + (px % 3) * 3, 1, 1);
      band(VH, '#5a4430'); continue;
    }
    if (g === 1) { // rice paddy behind the road
      const ph = 3 + (hash(c, 31) * 2 | 0); X.fillStyle = (px + c) % 3 ? '#8cc152' : '#6aa33b'; X.fillRect(px, top - ph, 1, ph);
    }
    if (g === 0 || g === 2 || g === 5) { const t = hash(Math.floor(wxp * 4), 33); if (t < .3) rect(px, top - 2, 1, 2, g === 2 ? '#4e8a32' : '#5fa83f'); }
    if (trail) { band(1, g === 2 ? '#6c9a3a' : '#7fb04a'); band(3, '#9c7a4e'); band(2, '#86663f'); }
    else {
      band(1, g === 4 ? '#b8b2a6' : '#8a8f6a');
      const asph = wet > .3 ? '#2f3238' : '#45484e';
      band(3, asph);
      if (wet > .4 && hash(Math.floor(wxp * 2), 35) < .15) rect(px, top + 1, 1, 1, '#7d9bbd');
      band(1, '#6b6e73');
    }
    if (g === 7) { band(2, '#c9b98d'); for (let k = 0; k < 5 && y < VH; k++) band(3, ((px >> 2) + k) % 2 ? '#8f8a80' : '#7a756c'); }
    const soil = g === 2 ? '#6e4a2e' : g === 8 ? '#7d7468' : '#7a5233', soil2 = g === 2 ? '#5e3e26' : g === 8 ? '#6a625a' : '#684528';
    if (y < VH) { X.fillStyle = soil; X.fillRect(px, y, 1, VH - y); }
    const wpx = Math.floor(wxp * TS), wy0 = Math.floor(camY * TS + VH * .5); // world pixel coords (y up)
    X.fillStyle = soil2;
    for (let k = Math.floor((wy0 - VH) / 14); k <= Math.floor((wy0 - y) / 14); k++) {
      const sy = wy0 - (k * 14 + Math.round(noise1(wpx / 23, k) * 5)); if (sy > y + 2 && sy < VH) X.fillRect(px, sy, 1, 1 + (hash(wpx >> 3, k) < .3));
    }
    for (let k = 0; k < 2; k++) { const py = y + 4 + Math.floor(hash(wpx, k + 70) * (VH - y)); if (hash(wpx, k + 80) < .06 && py < VH) rect(px, py, 1, 1, '#9a8a70'); }
  }
}

function lightLayer(h) {
  const [r, g, b, a0] = sky(h);
  const a = clamp(a0 + (1 - a0) * (wx.cloud * .12 + wx.rain * .12) * (a0 < .3 ? 1 : .3), 0, .85);
  if (a < .02) return 0;
  LX.globalCompositeOperation = 'source-over'; LX.clearRect(0, 0, VW, VH);
  LX.fillStyle = `rgba(${r | 0},${g | 0},${b | 0},${a})`; LX.fillRect(0, 0, VW, VH);
  LX.globalCompositeOperation = 'destination-out';
  for (const l of glow) {
    if (l.a === 0) continue;
    const rg = LX.createRadialGradient(l.x, l.y, 0, l.x, l.y, l.r); rg.addColorStop(0, 'rgba(0,0,0,.95)'); rg.addColorStop(1, 'rgba(0,0,0,0)');
    LX.fillStyle = rg; LX.beginPath(); LX.arc(l.x, l.y, l.r, 0, 7); LX.fill();
  }
  X.drawImage(LC, 0, 0);
  return a;
}

function render() {
  const h = gameHour(), night = h < 5.6 || h > 18.4;
  glow = [];
  drawSky(h);
  drawFar(h);
  drawClouds(h);
  const x0 = camX - VW / 2 / TS - 4, x1 = camX + VW / 2 / TS + 4;
  const objs = [];
  for (let k = Math.floor((x0 - 48) / BK); k <= Math.floor(x1 / BK); k++) if (k >= 0 && k < NB) for (const o of B[k].draw) {
    const ox1 = o.x1 !== undefined ? o.x1 : o.x + 3;
    if (ox1 > x0 - (o.t === 'turbine' ? 30 : 0) && o.x < x1 + (o.t === 'turbine' ? 30 : 0) && o.x >= stg.s0 - 1 && o.x < stg.s1 + 1) objs.push(o);
  }
  objs.sort((a, b) => a.z - b.z);
  for (const o of objs) {
    if (o.t === 'turbine') drawTurbine(o);
    else if (o.t === 'bld') drawBld(o, h, night);
    else if (o.t === 'tree' || o.t === 'palm') drawTree(o, night);
    else if (SPECIAL_T.has(o.t)) drawLandmark(o, h, night);
    else drawProp(o, h, night);
    if (o.t === 'lamp' && night) glow.push({ x: SX(o.x) + 7, y: SY(o.base) - 30, r: 26, c: '255,214,140', lamp: 1 });
  }
  for (const v of vehicles) if (v.x + v.len > x0 && v.x < x1) drawVehicle(v, night);
  drawGround(h);
  // stage ends: barricade
  for (const e of DEADENDS) if (e > x0 - 2 && e < x1 + 2) { const ex = SX(e), ey = SY(GH[clamp(e - (e === stg.s1 ? 1 : 0), 0, N - 1)]); for (let i = 0; i < 3; i++) rect(ex - 10, ey - 6 - i * 4, 20, 2, i % 2 ? '#f4efe1' : '#e63946'); rect(ex - 9, ey - 14, 2, 14, '#6b4a2b'); rect(ex + 7, ey - 14, 2, 14, '#6b4a2b'); }
  for (const it of near('item', x0, x1)) if (!it.got) drawSuman(it);
  for (const n of npcs) if (n.x > x0 && n.x < x1) drawPerson(SX(n.x), SY(gh(n.x)), { face: n.face, moving: !!n.vx, anim: n.anim, shirt: n.shirt, skin: n.skin, kid: n.kid, umb: wx.rain > .25 ? ['#e63946', '#1d3557', '#ffb703', '#2a9d8f'][(n.x * 7 | 0) % 4] : null });
  drawPlayer();
  for (const p of parts) rect(SX(p.x), SY(p.y), 1, 1, p.col);
  // rain, splashes
  if (wx.rain > .02) {
    const n = Math.round(wx.rain * 260), slant = (wx.wind * 3 + 1) * windDir();
    X.fillStyle = 'rgba(190,210,235,.55)';
    for (let i = 0; i < n; i++) {
      const sp = 260 + hash(i, 3) * 120, y = ((hash(i, 1) * VH + now * sp) % (VH + 20)) - 10, x = ((hash(i, 2) * VW * 1.3 + now * sp * slant * .15 - camX * TS) % (VW * 1.3) + VW * 1.3) % (VW * 1.3) - VW * .15;
      X.fillRect(x | 0, y | 0, 1, 4);
      if (i % 4 === 0) { const gx = camX + (x - VW / 2) / TS, gy = SY(gh(gx)); if (Math.abs(y - gy) < 4) X.fillRect((x | 0) - 1, gy - 1, 3, 1); }
    }
  }
  // lights after dark
  const a = lightLayer(h);
  if (a > .15) {
    X.globalCompositeOperation = 'lighter';
    for (const l of glow) {
      if (l.a === 0) continue;
      if (l.win) { X.fillStyle = `rgba(${l.c},.9)`; X.fillRect(...l.win); }
      const rg = X.createRadialGradient(l.x, l.y, 0, l.x, l.y, l.r); rg.addColorStop(0, `rgba(${l.c},${.35 * a})`); rg.addColorStop(1, `rgba(${l.c},0)`);
      X.fillStyle = rg; X.fillRect(l.x - l.r, l.y - l.r, l.r * 2, l.r * 2);
    }
    X.globalCompositeOperation = 'source-over';
  }
  if (wx.fog > .02) { const fg = X.createLinearGradient(0, 0, 0, VH); fg.addColorStop(0, `rgba(215,220,225,${wx.fog * .35})`); fg.addColorStop(1, `rgba(225,228,232,${wx.fog * .8})`); X.fillStyle = fg; X.fillRect(0, 0, VW, VH); }
  if (wx.flash > 0) { X.fillStyle = `rgba(235,240,255,${wx.flash * .55})`; X.fillRect(0, 0, VW, VH); }
  renderOverlay(h, x0, x1);
}
const SPECIAL_T = new Set(Object.values(SPECIAL).map(s => s.t));
function label(x, y, text, col, bg, size) {
  OX.font = `${size || 11}px ui-monospace,Menlo,monospace`;
  const w = OX.measureText(text).width + 8, hh = (size || 11) + 6;
  OX.fillStyle = bg || 'rgba(16,18,26,.8)'; OX.fillRect(x - w / 2, y - hh, w, hh);
  OX.fillStyle = col || '#f4efe1'; OX.fillText(text, x - w / 2 + 4, y - 5);
  return w;
}
function renderOverlay(h, x0, x1) {
  OX.setTransform(1, 0, 0, 1, 0, 0); OX.clearRect(0, 0, O.width, O.height);
  OX.textAlign = 'left'; OX.textBaseline = 'alphabetic';
  const S = Z * DPR; OX.setTransform(DPR, 0, 0, DPR, 0, 0);
  const ox = x => SX(x) * Z, oy = y => SY(y) * Z;
  const used = [];
  const shown = signs.filter(s => s.x > x0 && s.x < x1 && (s.big || Math.abs(s.x - P.x) < (s.n[0] === '→' ? 6 : 12)))
    .sort((a, b) => Math.abs(a.x - P.x) - Math.abs(b.x - P.x)).slice(0, 5); // the nearest few, so plazas don't drown in labels
  for (const s of shown) {
    let y = oy(gh(s.x) + (s.big ? 3 : 2.6)), x = ox(s.x);
    for (const u of used) if (Math.abs(u[0] - x) < 120 && Math.abs(u[1] - y) < 18) y = u[1] - 20;
    used.push([x, y]);
    label(x, y, s.n, s.big ? '#ffd36b' : s.shop ? '#ffe9b0' : '#cfe8ff', 'rgba(16,18,26,.78)', s.big ? 12 : 11);
  }
  for (const j of J) if (j.c > x0 && j.c < x1) { // side roads: ▲ far side, ▼ near side
    const close = Math.abs(j.c + .5 - P.x) < 2.5, g = GH[j.c], nm = b => b.r.n || ({ footway: 'footpath', path: 'trail', track: 'farm track', service: 'service road' })[b.r.h] || 'side street';
    if (j.up) label(ox(j.c + .5), oy(g + (close ? 5.4 : 4.6)), (close ? '▲ hold: ' : '↑ ') + nm(j.up), close ? '#ffd23f' : '#cfe8ff', 'rgba(16,18,26,.85)', close ? 12 : 10);
    if (j.down) label(ox(j.c + .5), oy(g - 1.4) + (close ? 22 : 16), (close ? '▼ hold: ' : '↓ ') + nm(j.down), close ? '#ffd23f' : '#cfe8ff', 'rgba(16,18,26,.85)', close ? 12 : 10);
  }
  for (const n of npcs) if (n.sayT > 0 && n.x > x0 && n.x < x1) label(ox(n.x), oy(gh(n.x) + 2.4), n.say, '#1b1b1b', 'rgba(250,248,240,.92)', 11);
  if (wx.wet > .45 && P.onG && Math.abs(P.vx) > 3 && !P.plat) label(ox(P.x), oy(P.y + 2.6), 'Madulas!', '#cfe8ff', 'rgba(16,18,26,.6)', 10);
  if (toast.t > 0) { OX.globalAlpha = Math.min(1, toast.t); label(innerWidth / 2, innerHeight * .3, toast.text, '#ffd36b', 'rgba(16,18,26,.85)', 18); OX.globalAlpha = 1; }
}


// ---------------- junctions, stepping off, frame ----------------
let camX = 0, camY = 0, shake = 0, look = 0, acc = 0, upT = 0, downT = 0;
function act(side) { // side +1 = up (far side of the street), -1 = down (near side)
  const j = J.filter(j => Math.abs(j.c + .5 - P.x) < 2.5).sort((a, b) => Math.abs(a.c - P.x) - Math.abs(b.c - P.x))[0];
  const br = j && (side > 0 ? j.up : j.down);
  if (br) { const nm = br.r.n || 'side street'; startSwing('side', () => build(chain(br.a, br.b, br.r), br.a, 0, 0, br.r.n), nm); return; }
  // no road that way: step off the street onto the tilted map, on that side
  const c = clamp(P.x | 0, 0, N - 1), [x, y] = colPos(P.x);
  let fx = DY[c], fy = -DX[c]; const n = Math.hypot(fx, fy) || 1; fx = fx / n * side; fy = fy / n * side;
  let spot = null;
  for (let k = 1; k < 16 && !spot; k += .5) { const px = x + fx * k, py = y + fy * k; if (!roadish(tile(px | 0, py | 0)) && !hits(px, py)) spot = [px, py]; }
  if (!spot) spot = freeSpot(x + fx * 3, y + fy * 3);
  exitSide(spot[0], spot[1], side > 0);
}
function frame(dt) {
  P.bike = player.bike;
  acc += dt; let n = 0;
  while (acc >= TICK && n < 6) { physics(); acc -= TICK; n++; }
  if (n === 6) acc = 0;
  const h = gameHour();
  updateNPCs(dt, h); updateVehicles(dt);
  P.anim += dt * Math.abs(P.vx) * 1.1; P.land = Math.max(0, P.land - dt);
  for (const g of P.ghosts) g.t -= dt; while (P.ghosts.length && P.ghosts[0].t <= 0) P.ghosts.shift();
  for (let i = parts.length - 1; i >= 0; i--) { const p = parts[i]; p.t -= dt; p.vy -= p.g * dt; p.x += p.vx * dt; p.y += p.vy * dt; if (p.t <= 0) parts.splice(i, 1); }
  if (P.onG && Math.abs(P.vx) > 9 && Math.random() < .3) puff(P.x - P.face * .3, P.y, 1);
  shake = Math.max(0, shake - dt);
  look = lerp(look, P.face * (3 + Math.abs(P.vx) * .35), 1 - Math.exp(-dt * 2));
  camX = lerp(camX, P.x + look, 1 - Math.exp(-dt * 6));
  const off = VH * .2 / TS, ty = P.onG ? P.y + off : (P.y + off < camY - 3 ? P.y + off + 3 : P.y + off > camY + 4 ? P.y + off - 4 : camY);
  camY = lerp(camY, ty, 1 - Math.exp(-dt * (P.onG ? 5 : 3)));
  // keep the map position in step, so the HUD, minimap and stepping off all use real coordinates
  const [px, py] = colPos(P.x); player.x = px; player.y = py; player.moving = Math.abs(P.vx) > .5;
  const c = clamp(P.x | 0, 0, N - 1), fx = DX[c] * P.face, fy = DY[c] * P.face;
  player.dir = Math.abs(fx) > Math.abs(fy) ? (fx < 0 ? 1 : 2) : (fy < 0 ? 3 : 0);
}
function draw() {
  const sk = shake > 0 ? (Math.random() - .5) * shake * 6 : 0;
  camX += sk / TS; render(); camX -= sk / TS;
}
function key(k, down) {
  if (down) { if (k === ' ' || k === 'z' || k === 'k') pressed.jump = true; if (k === 'x' || k === 'j' || k === 'c') pressed.dash = true; }
  else if (k === ' ' || k === 'z' || k === 'k') pressed.jumpUp = true;
}
function enterAt(x, y) { const e = nearestEdge(x, y, 6); return e ? (() => build(chain(e.a, e.b, e.r), null, x, y)) : null; }
return { enterAt, frame, draw, key, act, physics, roadName, near, reset() { NODES = null; NID = 0; }, get P() { return P; }, get J() { return J; }, get N() { return N; }, get name() { return roadName(P.x); } };
})();
