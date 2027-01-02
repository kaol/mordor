"""§34.3z⁴³⁹ brute force: vrf438 plus EGA (every sigma-edge has a witness in R_2), EGRa (some edge has a witness in
R_1 u down a(R_1)), EGQa (every edge has one)."""
import json, sys
sys.path.insert(0, '.')
from vrf405 import load
from vrf438 import check as c438
def check(m):
    r = c438(m); L = load(m); F, le, h, n, top, bot = L['F'], L['le'], L['h'], L['n'], L['top'], L['bot']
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
    A = R1 | {y for y in range(n) if any(le[y][a(z)] for z in R1)}
    sig = {int(k): v for k, v in m['sigma'].items()}
    has = lambda c, e, R: any(le[lam(c)][a(y)] and le[lam(e)][a(y)] for y in R)
    r['EGA'] = all(has(c, e, R2) for c, e in sig.items())
    r['EGRa'] = any(has(c, e, A) for c, e in sig.items())
    r['EGQa'] = all(has(c, e, A) for c, e in sig.items())
    def mt(x, y):
        lb = [z for z in range(n) if le[z][x] and le[z][y]]; return next(z for z in lb if all(le[w][z] for w in lb))
    def jn(x, y):
        ub = [z for z in range(n) if le[x][z] and le[y][z]]; return next(z for z in ub if all(le[z][w] for w in ub))
    def hasI(c, e, R):
        M, Jj = mt(c, e), jn(lam(c), lam(e)); return any(le[M][y] and le[y][Jj] and le[Jj][a(y)] for y in R)
    r['EGI'] = all(hasI(c, e, R2) for c, e in sig.items()); r['EGJ'] = all(hasI(c, e, R1) for c, e in sig.items())
    return r
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        r = check(m)
        print(p.split('/')[-1], {k: r.get(k) for k in ('Jtop', 'HU0', 'XE_sigma', 'sigma_cycle', 'sigma_edges', 'EGS', 'EGF', 'EGA', 'EGRa', 'EGQa', 'EGI', 'EGJ')})
