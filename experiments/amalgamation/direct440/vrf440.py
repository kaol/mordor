"""§34.3z⁴⁴⁰ brute force (no sigma needed): all row-graph edges c -> e with m = c meet e an atom and HT at m (F(m,B) not
<= m for every B >= m, h(B) >= 4); per edge whether some y in R_2 (R_1) has lam_c v lam_e <= a(y). Also HU_0."""
import json, sys
sys.path.insert(0, '.')
from vrf405 import load
def check(m):
    L = load(m); F, le, h, n, top, bot = L['F'], L['le'], L['h'], L['n'], L['top'], L['bot']
    def lam(q):   # first element of height <= 3 on the descent; None if the descent stalls above height 3
        w = top
        while h[w] > 3:
            if F[q][w] == w: return None
            w = F[q][w]
        return w
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    def mt(x, y):
        lb = [z for z in range(n) if le[z][x] and le[z][y]]; return next(z for z in lb if all(le[w][z] for w in lb))
    def nxt(R):
        up = set(R) | {a(x) for x in R} | {w for x in R for w in range(n) if le[F[x][w]][x]}
        return {z for z in range(n) if any(le[z][w] for w in up)}
    R1 = nxt({bot}); R2 = nxt(R1)
    ht = lambda s: all(not le[F[s][B]][s] for B in range(n) if le[s][B] and h[B] >= 4)
    rows = [q for q in range(n) if h[q] == 2 and lam(q) is not None and h[lam(q)] == 3 and le[q][lam(q)] and lam(q) != q]
    bad, badF = [], []
    for c in rows:
        for e in rows:
            if e == c or not le[e][lam(c)] or lam(e) == lam(c): continue
            M = mt(c, e)
            if h[M] != 1 or not ht(M): continue
            ok2 = any(le[lam(c)][a(y)] and le[lam(e)][a(y)] for y in R2)
            ok1 = any(le[lam(c)][a(y)] and le[lam(e)][a(y)] for y in R1)
            if not ok2: bad.append((c, e))
            if not ok1: badF.append((c, e))
    return {'HU0': ht(bot), 'edges_HTm_without_R2_witness': bad, 'edges_HTm_without_R1_witness': badF[:5]}
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        print(p.split('/')[-1], check(m))
