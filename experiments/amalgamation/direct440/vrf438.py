"""§34.3z⁴³⁸ worker brute force, from the statement: vrf436.check plus EGS (some sigma-edge c -> e and y in R_2 with
lam_c v lam_e <= a(y)) and EGF (the same with y in R_1).  R_1, R_2 computed directly: R_{j+1} = down(R_j u a(R_j) u
{w : F(x,w) <= x, x in R_j})."""
import json, sys
sys.path.insert(0, '.')
from vrf405 import load
from vrf436 import check as c436
def check(m):
    r = c436(m); L = load(m); F, le, h, n, top, bot = L['F'], L['le'], L['h'], L['n'], L['top'], L['bot']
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
    sig = {int(k): v for k, v in m['sigma'].items()}
    def eg(R): return any(le[lam(c)][a(y)] and le[lam(e)][a(y)] for c, e in sig.items() for y in R)
    r['EGS'] = eg(R2); r['EGF'] = eg(R1)
    return r
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        r = check(m)
        print(p.split('/')[-1], {k: r.get(k) for k in ('Jtop', 'HU0', 'HU1', 'XE_sigma', 'sigma_cycle', 'sigma_edges', 'HubStage', 'EGS', 'EGF')})
