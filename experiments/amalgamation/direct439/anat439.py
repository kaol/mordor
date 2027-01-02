"""§34.3z⁴³⁹ SAMPLES ONLY: stored models with a simple sigma, HU_0 and XE on sigma. Per edge: witnesses y in R_2 with
lam_c v lam_e <= a(y), split by route: y in R_1; a-route y <= a(z), z in R_1; b-route F(x,y) <= x, x in R_1."""
import json, sys, glob
from collections import Counter
sys.path.insert(0, '.')
from vrf405 import load
from vrf438 import check
st = Counter(); seen = set()
for fn in sorted(glob.glob('../bank/*.json')):
    if fn.endswith('index.json'): continue
    try:
        m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
        if not m.get('sigma') or m.get('k') != 2: continue
        key = json.dumps(m['F'])[:3000] + str(sorted(m['S']))
        if key in seen: continue
        r = check(m)
    except Exception:
        continue
    if not (r.get('HU0') and r.get('XE_sigma') and r.get('sigma_cycle') and r.get('sigma_edges')): continue
    seen.add(key)
    L = load(m); F, le, h, n, top, bot = L['F'], L['le'], L['h'], L['n'], L['top'], L['bot']
    def lam(q):
        w = top
        while h[w] > 3: w = F[q][w]
        return w
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    def nxt(R):
        up = set(R) | {a(x) for x in R} | {w for x in R for w in range(n) if le[F[x][w]][x]}
        return {z for z in range(n) if any(le[z][w] for w in up)}
    R1 = nxt({bot}); R2 = nxt(R1)
    A = {y for y in range(n) if any(le[y][a(z)] for z in R1)}
    Bs = {y for y in range(n) if any(le[F[x][y]][x] for x in R1)}
    sig = {int(k): v for k, v in m['sigma'].items()}
    br = 'top' if r['Jtop'] else 'nottop'
    st[br, 'models'] += 1; st[br, 'EGS'] += r['EGS']
    per = []
    for c, e in sig.items():
        j = [y for y in R2 if le[lam(c)][a(y)] and le[lam(e)][a(y)]]
        per.append((bool(j), any(y in A for y in j), any(y in Bs and y not in A for y in j), any(y in R1 for y in j)))
    st[br, 'every edge has a witness (EGA)'] += all(p[0] for p in per)
    st[br, 'some edge has an a-route witness'] += any(p[1] for p in per)
    st[br, 'some edge has a witness only via b-route'] += any(p[0] and not p[1] for p in per)
    st[br, 'some edge has a flat witness'] += any(p[3] for p in per)
    st[br, 'fraction of edges with witness < 1/2'] += sum(p[0] for p in per) * 2 < len(per)
print('SAMPLES ONLY')
for k, v in sorted(st.items()): print(v, k)
