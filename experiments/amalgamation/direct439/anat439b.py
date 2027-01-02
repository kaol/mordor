"""§34.3z⁴³⁹ SAMPLES ONLY: per sigma-edge c->e (atom m = c meet e), which canonical points y are witnesses
(y in R_2, lam_c v lam_e <= a(y)), and for b-route witnesses which flat x pins y (F(x,y) <= x)."""
import json, sys, glob
from collections import Counter
sys.path.insert(0, '.')
from vrf405 import load
from vrf438 import check
st = Counter(); seen = set(); ne = 0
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
    def mt(x, y):
        lb = [z for z in range(n) if le[z][x] and le[z][y]]; return next(z for z in lb if all(le[w][z] for w in lb))
    def jn(x, y):
        ub = [z for z in range(n) if le[x][z] and le[y][z]]; return next(z for z in ub if all(le[z][w] for w in ub))
    def nxt(R):
        up = set(R) | {a(x) for x in R} | {w for x in R for w in range(n) if le[F[x][w]][x]}
        return {z for z in range(n) if any(le[z][w] for w in up)}
    R1 = nxt({bot}); R2 = nxt(R1)
    sig = {int(k): v for k, v in m['sigma'].items()}
    br = 'top' if r['Jtop'] else 'nottop'
    for c, e in sig.items():
        ne += 1
        M = mt(c, e); J = jn(lam(c), lam(e))
        W = [y for y in R2 if le[J][a(y)]]
        if not W: st[br, 'edge without witness'] += 1; continue
        cand = {'m': M, 'c': c, 'e': e, 'lam_c': lam(c), 'lam_e': lam(e), 'J=lam_c v lam_e': J, 'F(m,top)': F[M][top],
                'F(bot,J)': F[bot][J], 'F(m,J)': F[M][J], 'a(m)': a(M), 'F(c,J)': F[c][J], 'F(e,J)': F[e][J]}
        for k, y in cand.items(): st[br, 'witness: ' + k] += y in W
        st[br, 'J itself is a witness or below one (J <= some witness)'] += any(le[J][y] for y in W)
        st[br, 'some witness <= J'] += any(le[y][J] for y in W)
        st[br, 'some witness >= m'] += any(le[M][y] for y in W)
        st[br, 'some witness pinned by m-free flat x <= c or e'] += any(le[F[x][y]][x] and (le[x][c] or le[x][e]) for y in W for x in R1)
        st[br, 'edges'] += 1
print('SAMPLES ONLY, edges', ne)
for k, v in sorted(st.items()): print(v, k)
