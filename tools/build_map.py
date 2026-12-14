"""Builds the Pililla tile map from OpenStreetMap + SRTM data.

Inputs  (data/): all.json, pililla.json, relfull.json (OSM via Overpass, ODbL), elev.json (SRTM30m via opentopodata)
Outputs (data/): data.js (zlib tile grid + meta, loaded by index.html)
                 map.png  (8-bit grayscale, 1 px = 1 tile = 4 m, value = tile id)
                 meta.json (POIs, turbines, road names, barangays, elevation grid, fish pens)
Run: python3 tools/build_map.py
"""
import json, math, zlib, struct, random, os

D = os.path.join(os.path.dirname(__file__), '..', 'data')
LA0, LA1, LO0, LO1, T = 14.366, 14.522, 121.262, 121.388, 4.0
KX = math.cos(math.radians((LA0 + LA1) / 2)) * 111320 / T
KY = 110574 / T
W, H = int((LO1 - LO0) * KX) + 1, int((LA1 - LA0) * KY) + 1

# tile ids (keep in sync with index.html)
GRASS, PADDY, HILL, LAKE, RIVER, ROAD_MAJOR, ROAD, PATH, PAVED = 1, 2, 3, 5, 6, 8, 9, 10, 11
CEMETERY, PARK, PITCH, POOL, SCHOOLYARD, ROCK, BRIDGE = 13, 14, 15, 16, 17, 18, 20
BLD, CHURCH, SCHOOL_B, CIVIC, MARKET, HOSPITAL, ROOF, INDUSTRIAL = 32, 40, 41, 42, 43, 44, 45, 46

g = bytearray([GRASS]) * (W * H)
xy = lambda lat, lon: ((lon - LO0) * KX, (LA1 - lat) * KY)


def fill_poly(rings, val, only=None):
    """Even-odd scanline fill, sampled at tile centres. only: set of ids that may be overwritten."""
    rows = {}
    for ring in rings:
        pts = [xy(a, o) for a, o in ring]
        for (x1, y1), (x2, y2) in zip(pts, pts[1:] + pts[:1]):
            if y1 == y2:
                continue
            lo, hi = min(y1, y2), max(y1, y2)
            for r in range(max(0, math.ceil(lo - 0.5)), min(H - 1, math.floor(hi - 0.5)) + 1):
                yc = r + 0.5
                if lo <= yc < hi:
                    rows.setdefault(r, []).append(x1 + (yc - y1) * (x2 - x1) / (y2 - y1))
    n = 0
    for r, xs in rows.items():
        xs.sort()
        for a, b in zip(xs[::2], xs[1::2]):
            c0, c1 = max(0, math.ceil(a - 0.5)), min(W - 1, math.floor(b - 0.5))
            for c in range(c0, c1 + 1) if only else ():
                if g[r * W + c] in only:
                    g[r * W + c] = val
            if not only and c1 >= c0:
                g[r * W + c0:r * W + c1 + 1] = bytes([val]) * (c1 - c0 + 1)
            n += max(0, c1 - c0 + 1)
    if n == 0 and rings and rings[0]:  # tiny footprint: still mark one tile
        cx = sum(p[0] for p in rings[0]) / len(rings[0]); cy = sum(p[1] for p in rings[0]) / len(rings[0])
        x, y = map(int, xy(cx, cy))
        if 0 <= x < W and 0 <= y < H:
            g[y * W + x] = val


def stamp_line(pts, hw, val, water_to=None):
    pts = [xy(a, o) for a, o in pts]
    R = math.ceil(hw)
    for (x1, y1), (x2, y2) in zip(pts, pts[1:]):
        steps = max(1, int(math.hypot(x2 - x1, y2 - y1) * 2))
        for s in range(steps + 1):
            x, y = x1 + (x2 - x1) * s / steps, y1 + (y2 - y1) * s / steps
            for dy in range(-R, R + 1):
                r = int(y) + dy
                if not 0 <= r < H:
                    continue
                for dx in range(-R, R + 1):
                    c = int(x) + dx
                    if 0 <= c < W and (c + 0.5 - x) ** 2 + (r + 0.5 - y) ** 2 <= hw * hw:
                        i = r * W + c
                        if water_to and g[i] in (LAKE, RIVER, BRIDGE):
                            g[i] = water_to
                        elif g[i] < 32 or not water_to:
                            g[i] = val


def geom(e):
    return [(p['lat'], p['lon']) for p in e.get('geometry', []) if p]


def rel_rings(r, role):
    segs = [geom(m) for m in r['members'] if m['type'] == 'way' and m.get('role') == role and m.get('geometry')]
    out = []
    while segs:
        ring = segs.pop(0)
        grown = True
        while grown and ring[0] != ring[-1]:
            grown = False
            for i, s in enumerate(segs):
                if s[0] == ring[-1]: ring += s[1:]; segs.pop(i); grown = True; break
                if s[-1] == ring[-1]: ring += s[::-1][1:]; segs.pop(i); grown = True; break
        out.append(ring)
    return out


A = json.load(open(os.path.join(D, 'all.json')))['elements']
NODES = json.load(open(os.path.join(D, 'pililla.json')))['elements']
REL = json.load(open(os.path.join(D, 'relfull.json')))['elements']
EL = json.load(open(os.path.join(D, 'elev.json')))
ways = [e for e in A if e['type'] == 'way']


def elev(lat, lon):
    la, lo, el = EL['lats'], EL['lons'], EL['el']
    fy = (lat - la[0]) / (la[1] - la[0]); fx = (lon - lo[0]) / (lo[1] - lo[0])
    fy = min(max(fy, 0), len(la) - 1.001); fx = min(max(fx, 0), len(lo) - 1.001)
    i, j = int(fy), int(fx); ty, tx = fy - i, fx - j
    v = lambda a, b: el[a * len(lo) + b]
    return (v(i, j) * (1 - tx) + v(i, j + 1) * tx) * (1 - ty) + (v(i + 1, j) * (1 - tx) + v(i + 1, j + 1) * tx) * ty


# --- 1. ground by 32 m blocks: developed -> grass yard, lowland -> rice paddy, upland -> hill grass
B = 8
BW, BH = W // B + 1, H // B + 1
dev = bytearray(BW * BH)
for e in ways:
    t = e['tags']
    if 'building' in t or t.get('highway') in ('primary', 'secondary', 'tertiary', 'residential', 'unclassified', 'service', 'primary_link'):
        for a, o in geom(e):
            x, y = xy(a, o)
            if 0 <= x < W and 0 <= y < H:
                dev[int(y) // B * BW + int(x) // B] = 1
for _ in range(2):  # dilate
    d2 = bytearray(dev)
    for by in range(BH):
        for bx in range(BW):
            if dev[by * BW + bx]:
                for ny, nx in ((by - 1, bx), (by + 1, bx), (by, bx - 1), (by, bx + 1)):
                    if 0 <= ny < BH and 0 <= nx < BW: d2[ny * BW + nx] = 1
    dev = d2
for by in range(BH):
    lat = LA1 - (by * B + B / 2) / KY
    row = []
    for bx in range(BW):
        lon = LO0 + (bx * B + B / 2) / KX
        e = elev(lat, lon)
        row.append(HILL if e > 35 else GRASS if dev[by * BW + bx] else PADDY)
    for r in range(by * B, min(H, by * B + B)):
        for bx, v in enumerate(row):
            c0 = bx * B
            if c0 < W: g[r * W + c0:r * W + min(W, c0 + B)] = bytes([v]) * (min(W, c0 + B) - c0)

# --- 2. landuse / leisure / amenity areas
LANDUSE = {'farmland': PADDY, 'meadow': HILL, 'orchard': GRASS, 'forest': HILL, 'residential': GRASS, 'industrial': ROCK,
           'retail': GRASS, 'commercial': GRASS, 'cemetery': CEMETERY, 'religious': PAVED}
for e in ways:
    t = e['tags']; ring = geom(e)
    if len(ring) < 3: continue
    v = LANDUSE.get(t.get('landuse'))
    if t.get('natural') in ('grassland',): v = HILL
    if t.get('natural') == 'bare_rock': v = ROCK
    if t.get('leisure') in ('park', 'resort'): v = PARK
    if t.get('leisure') in ('pitch', 'sports_centre'): v = PITCH
    if t.get('amenity') in ('school', 'university'): v = SCHOOLYARD
    if t.get('amenity') in ('marketplace', 'parking', 'fuel', 'townhall', 'place_of_worship', 'hospital'): v = PAVED
    if v and 'building' not in t: fill_poly([ring], v)
for e in ways:
    if e['tags'].get('leisure') == 'swimming_pool': fill_poly([geom(e)], POOL)
# open-air markets: rows of tarp stalls (2 tiles deep) with aisles, inside each marketplace area
TMP = 60
for e in ways:
    t = e['tags']
    if t.get('amenity') == 'marketplace' and 'building' not in t:
        fill_poly([geom(e)], TMP)
idx = [i for i in range(len(g)) if g[i] == TMP]
for i in idx:
    x, y = i % W, i // W
    g[i] = MARKET if (y % 4 in (1, 2) and x % 7 != 0) else PAVED

# --- 3. water: Laguna de Bay (relation with islands), ponds, rivers
lake = next(e for e in REL if e['tags'].get('name') == 'Laguna de Bay')
fill_poly(rel_rings(lake, 'outer') + rel_rings(lake, 'inner'), LAKE)
for e in ways:
    t = e['tags']
    if t.get('natural') == 'water': fill_poly([geom(e)], RIVER)
    w = {'river': 1.3, 'stream': 0.7, 'canal': 0.8, 'ditch': 0.5}.get(t.get('waterway'))
    if w: stamp_line(geom(e), w, RIVER)

# --- 4. roads (over water -> bridge / wharf)
RW = {'trunk': (1.7, ROAD_MAJOR), 'primary': (1.7, ROAD_MAJOR), 'primary_link': (1.2, ROAD_MAJOR), 'secondary': (1.6, ROAD_MAJOR),
      'tertiary': (1.3, ROAD), 'residential': (1.0, ROAD), 'unclassified': (1.0, ROAD), 'service': (0.7, ROAD),
      'pedestrian': (1.0, PAVED), 'footway': (0.5, PATH), 'path': (0.5, PATH), 'track': (0.7, PATH)}
for rank in ('track', 'path', 'footway', 'pedestrian', 'service', 'unclassified', 'residential', 'tertiary', 'primary_link', 'secondary', 'primary', 'trunk'):
    for e in ways:
        if e['tags'].get('highway') == rank:
            hw, v = RW[rank]
            stamp_line(geom(e), hw, v, water_to=BRIDGE)

# --- 5. buildings
pois = []
def kind_of(t):
    if t.get('building') == 'church' or t.get('amenity') == 'place_of_worship': return CHURCH
    if t.get('building') == 'school' or t.get('amenity') in ('school', 'university'): return SCHOOL_B
    if t.get('building') == 'civic' or t.get('amenity') == 'townhall': return CIVIC
    if t.get('amenity') == 'marketplace': return MARKET
    if t.get('amenity') == 'hospital': return HOSPITAL
    if t.get('building') in ('roof',): return ROOF
    if t.get('building') in ('industrial', 'storage_tank'): return INDUSTRIAL
    return None
for e in ways:
    t = e['tags']
    if 'building' not in t: continue
    k = kind_of(t) or (BLD + e['id'] % 8)
    fill_poly([geom(e)], k)

# --- 6. points of interest
DESC = {
    'Saint Mary Magdalene Parish Church': 'Spanish-era stone church. Pililla got leave to build a church in 1599; this one was finished in 1673.',
    'Pililia Municipal Hall': 'Seat of the municipal government, beside the Ynares plaza.',
    'Pililla Wind Farm': 'Alternergy\'s wind farm on the Sierra Madre foothills: 27 turbines, 54 MW, running since 2016.',
    'Pililla Wind Farm Visitor Center': 'Visitor stop in Sitio Bugarin, Halayhayin, with a view down to Laguna de Bay.',
    'Overlooking Laguna De Bay': 'Roadside viewpoint on Manila East Road. Talim Island sits out on the lake.',
    'Pililia Public Market': 'Palengke of the poblacion: fish from the lake, vegetables, kakanin.',
    'Mount Sembrano': 'Highest peak around Pililla and Jala-Jala (about 700 m), a popular day hike.',
    'Pililla Parola': 'The lakeside lighthouse park in Wawa.',
    'Pililla Oval Park': 'Town oval and park, busy on weekend mornings.',
    'University of Rizal System Pililla': 'Pililla campus of the state university.',
    'Bulawan Floating Restaurant': 'Floating restaurant on Laguna de Bay.',
    'Lyger Animal Sanctuary': 'Animal sanctuary up the hills of Halayhayin.',
    'Ynares Community Hospital': 'Community hospital of the town.',
}
seen = set()
def add_poi(name, lat, lon, kind):
    x, y = xy(lat, lon)
    if name in seen or not (0 <= x < W and 0 <= y < H): return
    seen.add(name)
    p = {'n': name, 'x': round(x, 1), 'y': round(y, 1), 'k': kind}
    if name in DESC: p['d'] = DESC[name]
    pois.append(p)
for e in ways:
    t = e['tags']
    if 'name' in t and not t.get('highway') and not t.get('waterway'):
        pts = geom(e)
        add_poi(t['name'], sum(p[0] for p in pts) / len(pts), sum(p[1] for p in pts) / len(pts),
                t.get('amenity') or t.get('leisure') or t.get('building') or t.get('landuse') or 'place')
for e in NODES:
    t = e.get('tags', {})
    if e['type'] == 'node' and 'name' in t and t.get('place') not in ('quarter', 'village', 'town', 'hamlet', 'neighbourhood') and 'admin_level' not in t:
        add_poi(t['name'], e['lat'], e['lon'], t.get('amenity') or t.get('shop') or t.get('tourism') or t.get('leisure') or 'place')

brgy = [{'n': t['name'], 'x': round(xy(e['lat'], e['lon'])[0]), 'y': round(xy(e['lat'], e['lon'])[1])}
        for e in NODES if e['type'] == 'node' for t in [e['tags']] if t.get('admin_level') == '10']
brgy.append({'n': 'Imatong', 'x': round(xy(14.4824, 121.3066)[0]), 'y': round(xy(14.4824, 121.3066)[1])})  # PhilAtlas
sitios = [{'n': t['name'], 'x': round(xy(e['lat'], e['lon'])[0]), 'y': round(xy(e['lat'], e['lon'])[1])}
          for e in NODES if e['type'] == 'node' for t in [e['tags']] if t.get('place') in ('quarter', 'hamlet', 'neighbourhood') and t.get('admin_level') != '10']
turbines = [[round(xy(e['lat'], e['lon'])[0], 1), round(xy(e['lat'], e['lon'])[1], 1)] for e in A if e['type'] == 'node' and e['tags'].get('power') == 'generator']
roads = []
for e in ways:
    t = e['tags']
    if t.get('highway'):  # every road, named or not: each one can be entered as a side-view street
        pts = [xy(a, o) for a, o in geom(e)]
        roads.append({'n': t.get('name', ''), 'h': t['highway'], 'p': [v for p in pts for v in (round(p[0], 1), round(p[1], 1))]})
town = max(rel_rings(next(e for e in REL if e['tags'].get('name') == 'Pililla'), 'outer'), key=len)
town = [v for a, o in town[::4] for v in map(round, xy(a, o))]

# --- 7. fish pens: rectangles of bamboo in the lake, a short way off the shore
random.seed(7)
pens = []
lakeblk = lambda bx, by: g[min(H - 1, by * B + 4) * W + min(W - 1, bx * B + 4)] == LAKE
for _ in range(40000):
    bx, by = random.randrange(BW), random.randrange(BH)
    if not lakeblk(bx, by): continue
    near = any(not lakeblk(bx + dx, by) for dx in range(3, 7) if bx + dx < BW)  # shore 100-200 m to the east
    far = all(lakeblk(bx + dx, by + dy) for dx in (-1, 0, 1, 2) for dy in (-1, 0, 1, 2) if 0 <= bx + dx < BW and 0 <= by + dy < BH)
    if near and far:
        r = [bx * B, by * B, random.randint(10, 30), random.randint(8, 24)]
        if all(abs(r[0] - q[0]) > 34 or abs(r[1] - q[1]) > 30 for q in pens): pens.append(r)
    if len(pens) > 90: break

# --- write PNG (grayscale 8-bit, tile id per pixel)
raw = b''.join(b'\x00' + bytes(g[r * W:(r + 1) * W]) for r in range(H))
chunk = lambda tag, data: struct.pack('>I', len(data)) + tag + data + struct.pack('>I', zlib.crc32(tag + data) & 0xffffffff)
png = b'\x89PNG\r\n\x1a\n' + chunk(b'IHDR', struct.pack('>IIBBBBB', W, H, 8, 0, 0, 0, 0)) + chunk(b'IDAT', zlib.compress(raw, 9)) + chunk(b'IEND', b'')
open(os.path.join(D, 'map.png'), 'wb').write(png)
meta = {'W': W, 'H': H, 'T': T, 'bbox': [LA0, LA1, LO0, LO1], 'pois': pois, 'brgy': brgy, 'sitios': sitios, 'turbines': turbines,
        'roads': roads, 'town': town, 'pens': pens, 'elev': {'lats': EL['lats'], 'lons': EL['lons'], 'el': EL['el']}}
json.dump(meta, open(os.path.join(D, 'meta.json'), 'w'), separators=(',', ':'))
import base64
open(os.path.join(D, 'data.js'), 'w').write('window.MAPZ="' + base64.b64encode(zlib.compress(bytes(g), 9)).decode() + '";\nwindow.META=' + json.dumps(meta, separators=(',', ':')) + ';\n')
print('grid', W, H, 'png', len(png), 'pois', len(pois), 'turbines', len(turbines), 'pens', len(pens), 'roads', len(roads))
