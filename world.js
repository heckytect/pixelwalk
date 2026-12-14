// Builds a map for any spot on Earth, live in the browser: the same steps as tools/build_map.py, fed by
// OpenStreetMap vector tiles (OpenFreeMap, OpenMapTiles schema) and Terrarium elevation tiles instead of saved files.
'use strict';
const World = (() => {
const T = 4, SPAN = 3200; // metres per tile; metres across the square loaded around the player
const TILEJSON = 'https://tiles.openfreemap.org/planet';
// tile ids: keep in sync with index.html and tools/build_map.py
const GRASS = 1, PADDY = 2, HILL = 3, LAKE = 5, RIVER = 6, ROAD_MAJOR = 8, ROAD = 9, PATH = 10, PAVED = 11,
  CEMETERY = 13, PARK = 14, PITCH = 15, POOL = 16, SCHOOLYARD = 17, ROCK = 18, BRIDGE = 20,
  BLD = 32, CHURCH = 40, SCHOOL_B = 41, CIVIC = 42, MARKET = 43, HOSPITAL = 44;
const TMP = 60;

// ---- Mapbox Vector Tile reader (protobuf): { layerName: [{ type, p: props, g: [[[x, y], ...], ...] }] }, coords 0..1 of the tile
function mvt(buf) {
  const b = new Uint8Array(buf), td = new TextDecoder(), out = {};
  let p = 0;
  const vint = () => { let v = 0, s = 0, c; do { c = b[p++]; v += (c & 0x7f) * 2 ** s; s += 7; } while (c & 0x80); return v; };
  const skip = w => { if (w === 0) vint(); else if (w === 1) p += 8; else if (w === 2) { const n = vint(); p += n; } else if (w === 5) p += 4; };
  const packed = () => { const e = vint() + p, a = []; while (p < e) a.push(vint()); return a; };
  const zz = n => (n % 2 ? -(n + 1) / 2 : n / 2);
  while (p < b.length) {
    const k = vint(); if (k >> 3 !== 3) { skip(k & 7); continue; }
    const end = vint() + p, keys = [], vals = [], feats = []; let name = '', ext = 4096;
    while (p < end) {
      const f = vint(), id = f >> 3;
      if (id === 1) { const n = vint(); name = td.decode(b.subarray(p, p + n)); p += n; }
      else if (id === 3) { const n = vint(); keys.push(td.decode(b.subarray(p, p + n))); p += n; }
      else if (id === 4) { const e = vint() + p; let v = null;
        while (p < e) { const g = vint(), t = g >> 3;
          if (t === 1) { const n = vint(); v = td.decode(b.subarray(p, p + n)); p += n; }
          else if (t === 2) { v = new DataView(b.buffer, b.byteOffset + p, 4).getFloat32(0, true); p += 4; }
          else if (t === 3) { v = new DataView(b.buffer, b.byteOffset + p, 8).getFloat64(0, true); p += 8; }
          else if (t === 4 || t === 5) v = vint(); else if (t === 6) v = zz(vint()); else if (t === 7) v = !!vint(); else skip(g & 7); }
        vals.push(v); }
      else if (id === 2) { const e = vint() + p, ft = { type: 0, tags: [], geo: [] };
        while (p < e) { const g = vint(), t = g >> 3; if (t === 2) ft.tags = packed(); else if (t === 3) ft.type = vint(); else if (t === 4) ft.geo = packed(); else skip(g & 7); }
        feats.push(ft); }
      else if (id === 5) ext = vint();
      else skip(f & 7);
    }
    out[name] = feats.map(ft => {
      const pr = {}; for (let i = 0; i < ft.tags.length; i += 2) pr[keys[ft.tags[i]]] = vals[ft.tags[i + 1]];
      const g = []; let x = 0, y = 0, ring = null;
      for (let i = 0; i < ft.geo.length;) {
        const c = ft.geo[i++], cmd = c & 7, n = c >> 3;
        if (cmd === 7) { if (ring && ring.length) ring.push(ring[0]); continue; }
        for (let j = 0; j < n; j++) { x += zz(ft.geo[i++]); y += zz(ft.geo[i++]); if (cmd === 1) g.push(ring = []); ring.push([x / ext, y / ext]); }
      }
      return { type: ft.type, p: pr, g };
    });
  }
  return out;
}

let tileUrl = null;
async function tile(z, x, y) {
  if (!tileUrl) tileUrl = (await (await fetch(TILEJSON)).json()).tiles[0];
  const r = await fetch(tileUrl.replace('{z}', z).replace('{x}', x).replace('{y}', y));
  if (!r.ok) throw new Error('map tiles unavailable (' + r.status + ')');
  return mvt(await r.arrayBuffer());
}
const mx = (lo, z) => (lo + 180) / 360 * 2 ** z;
const my = (la, z) => { const s = Math.sin(la * Math.PI / 180); return (.5 - Math.log((1 + s) / (1 - s)) / (4 * Math.PI)) * 2 ** z; };
const unLat = (y, z) => Math.atan(Math.sinh(Math.PI * (1 - 2 * y / 2 ** z))) * 180 / Math.PI;
const unLon = (x, z) => x / 2 ** z * 360 - 180;

// Terrarium tiles (AWS open data): height = R*256 + G + B/256 - 32768 metres
async function elevGrid(la0, la1, lo0, lo1, n) {
  const z = 12, S = 256 * 2 ** z, px = lo => mx(lo, z) * 256, py = la => my(la, z) * 256;
  const X0 = Math.floor(px(lo0) / 256), X1 = Math.floor((px(lo1) + 1) / 256), Y0 = Math.floor(py(la1) / 256), Y1 = Math.floor((py(la0) + 1) / 256);
  const tiles = new Map(), cv = document.createElement('canvas'); cv.width = cv.height = 256;
  const g = cv.getContext('2d', { willReadFrequently: true }), jobs = [];
  for (let x = X0; x <= X1; x++) for (let y = Y0; y <= Y1; y++) jobs.push(
    fetch(`https://s3.amazonaws.com/elevation-tiles-prod/terrarium/${z}/${x}/${y}.png`).then(r => r.blob()).then(createImageBitmap)
      .then(b => { g.drawImage(b, 0, 0); tiles.set(x + ',' + y, g.getImageData(0, 0, 256, 256).data); }));
  await Promise.all(jobs);
  const h = (X, Y) => {
    X = Math.min(Math.max(X, X0 * 256), X1 * 256 + 255); Y = Math.min(Math.max(Y, Y0 * 256), Y1 * 256 + 255);
    const d = tiles.get((X >> 8) + ',' + (Y >> 8)), i = (((Y & 255) << 8) + (X & 255)) * 4;
    return Math.max(0, d[i] * 256 + d[i + 1] + d[i + 2] / 256 - 32768); // sea floor reads as sea level
  };
  const bil = (X, Y) => { const x = Math.floor(X - .5), y = Math.floor(Y - .5), tx = X - .5 - x, ty = Y - .5 - y;
    return (h(x, y) * (1 - tx) + h(x + 1, y) * tx) * (1 - ty) + (h(x, y + 1) * (1 - tx) + h(x + 1, y + 1) * tx) * ty; };
  const lats = [], lons = [], el = [];
  for (let i = 0; i < n; i++) { lats.push(la0 + (la1 - la0) * i / (n - 1)); lons.push(lo0 + (lo1 - lo0) * i / (n - 1)); }
  for (const la of lats) for (const lo of lons) el.push(Math.round(bil(px(lo), py(la))));
  return { lats, lons, el };
}

const KIND = { place_of_worship: 'Place of worship', townhall: 'Town hall', town_hall: 'Town hall', museum: 'Museum', attraction: 'Attraction',
  viewpoint: 'Viewpoint', castle: 'Castle', monument: 'Monument', memorial: 'Memorial', lighthouse: 'Lighthouse', library: 'Library',
  university: 'University', college: 'College', hospital: 'Hospital', stadium: 'Stadium', zoo: 'Zoo', theatre: 'Theatre', marketplace: 'Market' };
const BLDKIND = { place_of_worship: CHURCH, school: SCHOOL_B, college: SCHOOL_B, university: SCHOOL_B, townhall: CIVIC, town_hall: CIVIC, hospital: HOSPITAL, marketplace: MARKET };
const HWY = { motorway: 'motorway', trunk: 'trunk', primary: 'primary', secondary: 'secondary', tertiary: 'tertiary', minor: 'residential', service: 'service', track: 'track' };
const RW = { motorway: [2, ROAD_MAJOR], trunk: [1.7, ROAD_MAJOR], primary: [1.7, ROAD_MAJOR], secondary: [1.6, ROAD_MAJOR], tertiary: [1.3, ROAD],
  residential: [1, ROAD], service: [.7, ROAD], pedestrian: [1, PAVED], footway: [.5, PATH], path: [.5, PATH], track: [.7, PATH] };
const RANK = ['track', 'path', 'footway', 'pedestrian', 'service', 'residential', 'tertiary', 'secondary', 'primary', 'trunk', 'motorway'];

async function build(lat, lon, status) {
  const dLa = SPAN / 2 / 110574, dLo = SPAN / 2 / (111320 * Math.cos(lat * Math.PI / 180));
  const LA0 = lat - dLa, LA1 = lat + dLa, LO0 = lon - dLo, LO1 = lon + dLo;
  const KX = Math.cos((LA0 + LA1) / 2 * Math.PI / 180) * 111320 / T, KY = 110574 / T;
  const W = Math.floor((LO1 - LO0) * KX) + 1, H = Math.floor((LA1 - LA0) * KY) + 1;
  status('Downloading the streets around you…');
  const Z = 14, tx0 = Math.floor(mx(LO0, Z)), tx1 = Math.floor(mx(LO1, Z)), ty0 = Math.floor(my(LA1, Z)), ty1 = Math.floor(my(LA0, Z));
  const jobs = [];
  for (let x = tx0; x <= tx1; x++) for (let y = ty0; y <= ty1; y++) jobs.push(tile(Z, x, y).then(t => ({ t, x, y })));
  const [tiles, EL, over] = await Promise.all([Promise.all(jobs),
    elevGrid(LA0, LA1, LO0, LO1, 41).catch(() => ({ lats: [LA0, LA1], lons: [LO0, LO1], el: [0, 0, 0, 0] })), // flat if those tiles fail
    tile(10, Math.floor(mx(lon, 10)), Math.floor(my(lat, 10))).catch(() => ({}))]);
  status('Drawing the map…');
  await new Promise(r => setTimeout(r)); // let the status text paint

  // every feature, in map-tile coordinates (x east, y south, 1 = 4 m)
  const toXY = (tx, ty, z) => ([u, v]) => [(unLon(tx + u, z) - LO0) * KX, (LA1 - unLat(ty + v, z)) * KY];
  const L = {}; // layer -> [{ p, g, box: [x0, y0, x1, y1] of its own tile, so lines can be cut at tile edges }]
  for (const { t, x, y } of tiles) {
    const f = toXY(x, y, Z), [bx0, by1] = f([0, 1]), [bx1, by0] = f([1, 0]);
    for (const k in t) for (const ft of t[k]) (L[k] = L[k] || []).push({ p: ft.p, type: ft.type, g: ft.g.map(r => r.map(f)), box: [bx0, by0, bx1, by1] });
  }
  const lay = k => L[k] || [];
  const g = new Uint8Array(W * H).fill(GRASS);

  function fillPoly(rings, val) { // even-odd scanline fill at tile centres; returns tiles covered
    const rows = new Map();
    for (const pts of rings) for (let k = 0; k + 1 < pts.length; k++) {
      const [x1, y1] = pts[k], [x2, y2] = pts[k + 1];
      if (y1 === y2) continue;
      const lo = Math.min(y1, y2), hi = Math.max(y1, y2);
      for (let r = Math.max(0, Math.ceil(lo - .5)); r <= Math.min(H - 1, Math.floor(hi - .5)); r++) {
        const yc = r + .5; if (yc < lo || yc >= hi) continue;
        let xs = rows.get(r); if (!xs) rows.set(r, xs = []); xs.push(x1 + (yc - y1) * (x2 - x1) / (y2 - y1));
      }
    }
    let n = 0;
    for (const [r, xs] of rows) {
      xs.sort((a, b) => a - b);
      for (let k = 0; k + 1 < xs.length; k += 2) {
        const c0 = Math.max(0, Math.ceil(xs[k] - .5)), c1 = Math.min(W - 1, Math.floor(xs[k + 1] - .5));
        if (c1 >= c0) { g.fill(val, r * W + c0, r * W + c1 + 1); n += c1 - c0 + 1; }
      }
    }
    if (!n && rings[0] && rings[0].length) { // tiny footprint: still mark one tile
      const r0 = rings[0], x = r0.reduce((s, q) => s + q[0], 0) / r0.length, y = r0.reduce((s, q) => s + q[1], 0) / r0.length;
      if (x >= 0 && x < W && y >= 0 && y < H) g[(y | 0) * W + (x | 0)] = val;
    }
    return n;
  }
  function stampLine(pts, hw, val, waterTo) {
    const R = Math.ceil(hw);
    for (let k = 1; k < pts.length; k++) {
      const [x1, y1] = pts[k - 1], [x2, y2] = pts[k];
      if (Math.max(x1, x2) < -R || Math.min(x1, x2) > W + R || Math.max(y1, y2) < -R || Math.min(y1, y2) > H + R) continue;
      const steps = Math.max(1, Math.floor(Math.hypot(x2 - x1, y2 - y1) * 2));
      for (let s = 0; s <= steps; s++) {
        const x = x1 + (x2 - x1) * s / steps, y = y1 + (y2 - y1) * s / steps;
        for (let dy = -R; dy <= R; dy++) { const r = Math.floor(y) + dy; if (r < 0 || r >= H) continue;
          for (let dx = -R; dx <= R; dx++) { const c = Math.floor(x) + dx;
            if (c < 0 || c >= W || (c + .5 - x) ** 2 + (r + .5 - y) ** 2 > hw * hw) continue;
            const i = r * W + c;
            if (waterTo && (g[i] === LAKE || g[i] === RIVER || g[i] === BRIDGE)) g[i] = waterTo;
            else if (g[i] < 32 || !waterTo) g[i] = val;
          } }
      }
    }
  }
  const E = EL, elev = (la, lo) => {
    let fy = (la - E.lats[0]) / (E.lats[1] - E.lats[0]), fx = (lo - E.lons[0]) / (E.lons[1] - E.lons[0]);
    fy = Math.min(Math.max(fy, 0), E.lats.length - 1.001); fx = Math.min(Math.max(fx, 0), E.lons.length - 1.001);
    const i = fy | 0, j = fx | 0, ty = fy - i, tx = fx - j, n = E.lons.length, v = (a, b) => E.el[a * n + b];
    return (v(i, j) * (1 - tx) + v(i, j + 1) * tx) * (1 - ty) + (v(i + 1, j) * (1 - tx) + v(i + 1, j + 1) * tx) * ty;
  };

  // 1. ground by 32 m blocks: built-up -> yard grass, high ground -> hill grass
  const B = 8, BW = Math.floor(W / B) + 1, BH = Math.floor(H / B) + 1;
  let dev = new Uint8Array(BW * BH);
  const mark = pts => { for (const [x, y] of pts) if (x >= 0 && x < W && y >= 0 && y < H) dev[((y | 0) >> 3) * BW + ((x | 0) >> 3)] = 1; };
  for (const f of lay('building')) f.g.forEach(mark);
  for (const f of lay('transportation')) if (['primary', 'secondary', 'tertiary', 'minor', 'service'].includes(f.p.class)) f.g.forEach(mark);
  for (let k = 0; k < 2; k++) { const d2 = dev.slice();
    for (let by = 0; by < BH; by++) for (let bx = 0; bx < BW; bx++) if (dev[by * BW + bx]) for (const [ny, nx] of [[by - 1, bx], [by + 1, bx], [by, bx - 1], [by, bx + 1]])
      if (ny >= 0 && ny < BH && nx >= 0 && nx < BW) d2[ny * BW + nx] = 1;
    dev = d2; }
  const base = E.el.slice().sort((a, b) => a - b)[Math.floor(E.el.length * .05)]; // "high" is relative to the area's low ground
  for (let by = 0; by < BH; by++) for (let bx = 0; bx < BW; bx++) {
    const v = !dev[by * BW + bx] && elev(LA1 - (by * B + 4) / KY, LO0 + (bx * B + 4) / KX) > base + 35 ? HILL : GRASS;
    for (let r = by * B; r < Math.min(H, by * B + B); r++) g.fill(v, r * W + bx * B, r * W + Math.min(W, bx * B + B));
  }

  // 2. land cover and land use
  const COVER = { farmland: PADDY, wood: HILL, rock: ROCK, sand: ROCK, wetland: GRASS };
  for (const f of lay('landcover')) { let v = COVER[f.p.class];
    if (f.p.class === 'grass') v = /park|garden|village_green|recreation_ground|grass/.test(f.p.subclass) ? PARK : HILL;
    if (v) fillPoly(f.g, v); }
  const USE = { cemetery: CEMETERY, school: SCHOOLYARD, university: SCHOOLYARD, college: SCHOOLYARD, kindergarten: SCHOOLYARD, pitch: PITCH, stadium: PITCH,
    track: PITCH, industrial: ROCK, quarry: ROCK, railway: ROCK, hospital: PAVED, playground: PARK, theme_park: PARK, zoo: PARK };
  for (const f of lay('landuse')) if (USE[f.p.class]) fillPoly(f.g, USE[f.p.class]);
  for (const f of lay('park')) if (f.p.class === 'park' || f.p.class === 'garden') fillPoly(f.g, PARK);

  // 3. water: sea and lakes, ponds and rivers
  for (const f of lay('water')) {
    if (f.p.class === 'swimming_pool') fillPoly(f.g, POOL);
    else if (f.p.class === 'ocean' || f.p.class === 'lake') fillPoly(f.g, LAKE);
    else if (fillPoly(f.g, RIVER) > 3000) fillPoly(f.g, LAKE);
  }
  for (const f of lay('waterway')) { const w = { river: 1.3, stream: .7, canal: .8, ditch: .5, drain: .5 }[f.p.class];
    if (w && f.p.brunnel !== 'tunnel') f.g.forEach(l => stampLine(l, w, RIVER)); }

  // 4. roads (over water -> bridge), cut at their own tile's edges so each piece is drawn and joined once
  const hwOf = p => p.class === 'path' ? (p.subclass === 'pedestrian' ? 'pedestrian' : p.subclass === 'footway' || p.subclass === 'steps' ? 'footway' : 'path') : HWY[p.class];
  const clip = (l, [x0, y0, x1, y1]) => { // Liang-Barsky, segment by segment: the pieces of a line inside a box
    const out = []; let cur = null;
    for (let k = 1; k < l.length; k++) {
      const [ax, ay] = l[k - 1], [bx, by] = l[k], dx = bx - ax, dy = by - ay; let t0 = 0, t1 = 1, ok = true;
      for (const [p, q] of [[-dx, ax - x0], [dx, x1 - ax], [-dy, ay - y0], [dy, y1 - ay]]) {
        if (p === 0) { if (q < 0) ok = false; } else { const r = q / p; if (p < 0) { if (r > t1) ok = false; else if (r > t0) t0 = r; } else { if (r < t0) ok = false; else if (r < t1) t1 = r; } }
      }
      if (!ok) { cur = null; continue; }
      const A = [ax + dx * t0, ay + dy * t0], Bp = [ax + dx * t1, ay + dy * t1];
      if (!cur || t0 > 0) out.push(cur = [A]);
      cur.push(Bp); if (t1 < 1) cur = null;
    }
    return out.filter(c => c.length > 1);
  };
  const roads = [];
  for (const f of lay('transportation')) {
    const h = hwOf(f.p); if (!h || f.p.brunnel === 'tunnel' || f.type !== 2) continue;
    for (const l of f.g) for (const c of clip(l, f.box)) roads.push({ h, p: c.map(([x, y]) => [Math.round(x * 10) / 10, Math.round(y * 10) / 10]) });
  }
  for (const rank of RANK) for (const r of roads) if (r.h === rank) stampLine(r.p, RW[rank][0], RW[rank][1], BRIDGE);
  joinRoads(roads);
  // names: the nearest named line of the transportation_name layer
  const NB = 16, nb = new Map(), key = (x, y) => Math.floor(x / NB) + ',' + Math.floor(y / NB);
  for (const f of lay('transportation_name')) { const n = f.p.name; if (n) for (const l of f.g) for (let k = 1; k < l.length; k++) {
    const s = [l[k - 1], l[k], n], q = key((l[k - 1][0] + l[k][0]) / 2, (l[k - 1][1] + l[k][1]) / 2); (nb.get(q) || nb.set(q, []).get(q)).push(s); } }
  const segD = ([ax, ay], [bx, by], x, y) => { const dx = bx - ax, dy = by - ay, t = Math.max(0, Math.min(1, ((x - ax) * dx + (y - ay) * dy) / (dx * dx + dy * dy || 1))); return Math.hypot(ax + dx * t - x, ay + dy * t - y); };
  for (const r of roads) {
    const m = r.p[r.p.length >> 1], m2 = r.p[(r.p.length >> 1) - 1] || r.p[1], x = (m[0] + m2[0]) / 2, y = (m[1] + m2[1]) / 2;
    let best = '', bd = 3;
    for (let i = -1; i <= 1; i++) for (let j = -1; j <= 1; j++) for (const s of nb.get((Math.floor(x / NB) + i) + ',' + (Math.floor(y / NB) + j)) || []) { const d = segD(s[0], s[1], x, y); if (d < bd) { bd = d; best = s[2]; } }
    r.n = best;
  }

  // 5. buildings, and the special ones by the place inside them
  for (const f of lay('building')) fillPoly(f.g, BLD + (Math.abs(Math.round(f.g[0][0][0] * 7 + f.g[0][0][1] * 13)) % 8));
  const pois = [], seen = new Set();
  for (const f of lay('poi')) {
    const n = f.p.name, [x, y] = f.g[0][0]; if (!n || seen.has(n) || x < 0 || x >= W || y < 0 || y >= H) continue; seen.add(n);
    const k = f.p.subclass || f.p.class || 'place', poi = { n, x: Math.round(x * 10) / 10, y: Math.round(y * 10) / 10, k };
    if (KIND[k]) poi.d = KIND[k]; // by the OSM tag itself: class 'hospital' also covers clinics
    pois.push(poi);
    const bk = BLDKIND[k] || BLDKIND[f.p.class], i0 = (y | 0) * W + (x | 0);
    if (bk && g[i0] >= 32 && g[i0] < 40) { const st = [i0]; let c = 0; // recolour the whole building it sits in
      while (st.length && c++ < 6000) { const i = st.pop(); if (g[i] < 32 || g[i] >= 40) continue; g[i] = bk; const cx = i % W;
        if (cx > 0) st.push(i - 1); if (cx < W - 1) st.push(i + 1); if (i >= W) st.push(i - W); if (i < W * (H - 1)) st.push(i + W); } }
  }

  // 6. place names: neighbourhoods inside, and the town it all belongs to
  const brgy = [];
  for (const f of lay('place')) { const [x, y] = f.g[0][0]; if (f.p.name && x >= 0 && x < W && y >= 0 && y < H && f.p.class !== 'country' && f.p.class !== 'state')
    brgy.push({ n: f.p.name, x: Math.round(x), y: Math.round(y), c: f.p.class }); }
  const f10 = toXY(Math.floor(mx(lon, 10)), Math.floor(my(lat, 10)), 10), cx = W / 2, cy = H / 2;
  const towns = (over.place || []).filter(f => /city|town|village/.test(f.p.class) && f.p.name).map(f => { const [x, y] = f10(f.g[0][0]); return { n: f.p.name, d: Math.hypot(x - cx, y - cy) }; });
  const inside = brgy.filter(b => /city|town|village/.test(b.c)).map(b => ({ n: b.n, d: Math.hypot(b.x - cx, b.y - cy) }));
  const town = inside.concat(towns).sort((a, b) => a.d - b.d)[0];
  const area = town ? town.n : `${lat.toFixed(3)}, ${lon.toFixed(3)}`;

  const meta = { W, H, T, bbox: [LA0, LA1, LO0, LO1], pois, brgy, sitios: [], turbines: [], pens: [], town: [0, 0, W, 0, W, H, 0, H],
    roads: roads.map(r => ({ n: r.n, h: r.h, p: r.p.flat() })), elev: EL, generic: true, area, tropic: Math.abs(lat) < 25 };
  return { meta, grid: g };
}

// Pieces of one street cut at tile edges, and side streets whose junction vertex was simplified away, end a little apart:
// snap each loose end onto the nearest vertex, or into the nearest segment, so the street graph (side.js) connects.
function joinRoads(roads) {
  const C = 2, cell = new Map(), seg = new Map(), add = (m, k, e) => (m.get(k) || m.set(k, []).get(k)).push(e);
  const deg = new Map(), vk = q => q[0] + ',' + q[1];
  roads.forEach((r, ri) => r.p.forEach((q, i) => {
    deg.set(vk(q), (deg.get(vk(q)) || 0) + 1); add(cell, Math.floor(q[0] / C) + ',' + Math.floor(q[1] / C), [ri, i]);
    if (i) { const a = r.p[i - 1]; // a segment goes in every cell its box touches: long straight ones must be found from their middle
      for (let cx = Math.floor(Math.min(a[0], q[0]) / C); cx <= Math.floor(Math.max(a[0], q[0]) / C); cx++)
        for (let cy = Math.floor(Math.min(a[1], q[1]) / C); cy <= Math.floor(Math.max(a[1], q[1]) / C); cy++) add(seg, cx + ',' + cy, [ri, i]); }
  }));
  const around = m => (x, y, f) => { const seen = new Set(); for (let i = -1; i <= 1; i++) for (let j = -1; j <= 1; j++) for (const e of m.get((Math.floor(x / C) + i) + ',' + (Math.floor(y / C) + j)) || []) { const k = e[0] * 1e5 + e[1]; if (!seen.has(k)) { seen.add(k); f(e); } } };
  const near = around(cell), nearSeg = around(seg);
  const inserts = [];
  roads.forEach((r, ri) => [0, r.p.length - 1].forEach(end => {
    const q = r.p[end]; if (deg.get(vk(q)) > 1) return; // already shared
    let best = null, bd = .8;
    near(q[0], q[1], ([rj, j]) => { if (rj === ri) return; const v = roads[rj].p[j], d = Math.hypot(v[0] - q[0], v[1] - q[1]); if (d < bd) { bd = d; best = { v }; } });
    nearSeg(q[0], q[1], ([rj, j]) => { // segment j-1..j of another road
      if (rj === ri) return; const a = roads[rj].p[j - 1], b = roads[rj].p[j], dx = b[0] - a[0], dy = b[1] - a[1];
      const t = ((q[0] - a[0]) * dx + (q[1] - a[1]) * dy) / (dx * dx + dy * dy || 1); if (t <= 0 || t >= 1) return;
      const v = [Math.round((a[0] + dx * t) * 10) / 10, Math.round((a[1] + dy * t) * 10) / 10], d = Math.hypot(v[0] - q[0], v[1] - q[1]);
      if (d < bd - .2) { bd = d; best = { v, rj, j, t }; } });
    if (best) { r.p[end] = best.v; if (best.rj !== undefined) inserts.push(best); }
  }));
  inserts.sort((a, b) => b.j - a.j || b.t - a.t).forEach(s => roads[s.rj].p.splice(s.j, 0, s.v));
}

return { build, mvt };
})();
