"""§34.3z⁴³⁴ brute force: vrf433.check plus, on sigma: XDE (d an atom -> F(d, lam_c v lam_e) not <= d for every sigma-edge
c -> e with d <= c or d <= e), XDO (only d <= c), XD2 (XDR only when d lies in two sigma-rows), rows_d = #sigma-rows >= d."""
import json, sys
sys.path.insert(0, '.')
from vrf405 import load
from vrf433 import check as c433
def check(m):
    r = c433(m); L = load(m); F, le, h, n, top = L['F'], L['le'], L['h'], L['n'], L['top']
    def lam(q):
        w = top
        while h[w] > 3: w = F[q][w]
        return w
    def jn(x, y):
        ub = [z for z in range(n) if le[x][z] and le[y][z]]; return next(z for z in ub if all(le[z][w] for w in ub))
    d = r['d']; sig = {int(k): v for k, v in m['sigma'].items()}
    pin = lambda B: h[B] >= 4 and le[d][B] and le[F[d][B]][d]
    at = h[d] == 1
    r['rows_d'] = sum(1 for c in sig if le[d][c])
    r['XDE'] = not at or not any(pin(jn(lam(c), lam(e))) for c, e in sig.items() if le[d][c] or le[d][e])
    r['XDO'] = not at or not any(pin(jn(lam(c), lam(e))) for c, e in sig.items() if le[d][c])
    r['XD2'] = not at or r['rows_d'] < 2 or r['XDR']
    r['edge_col_h'] = sorted({h[jn(lam(c), lam(e))] for c, e in sig.items()})
    return r
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        r = check(m)
        print(p.split('/')[-1], {k: r.get(k) for k in ('Jtop', 'HU0', 'HU1', 'XE_sigma', 'sigma_cycle', 'sigma_edges', 'hd', 'rows_d', 'XDA', 'XDR', 'XDE', 'XDO', 'XD2', 'edge_col_h', 'HubStage')})
