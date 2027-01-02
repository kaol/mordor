"""§34.3z⁴³⁶ worker brute force: vrf435.check plus HO2 (d an atom in two sigma-rows -> for every sigma-row c >= d with
sigma-predecessor p: lam_c meet F(d, U_c) not <= d, U_c = meet of the T >= lam_c v lam_p with F(d,T) <= T)."""
import json, sys
sys.path.insert(0, '.')
from vrf405 import load
from vrf435 import check as c435
def check(m):
    r = c435(m); L = load(m); F, le, h, n, top = L['F'], L['le'], L['h'], L['n'], L['top']
    def lam(q):
        w = top
        while h[w] > 3: w = F[q][w]
        return w
    def meet_all(S):
        lb = [z for z in range(n) if all(le[z][s] for s in S)]; return next(z for z in lb if all(le[w][z] for w in lb))
    d = r['d']; sig = {int(k): v for k, v in m['sigma'].items()}; pred = {e: c for c, e in sig.items()}
    ok = True
    if h[d] == 1 and r['rows_d'] >= 2:
        for c in sig:
            if not le[d][c]: continue
            l0, l1 = lam(c), lam(pred[c])
            U = meet_all([T for T in range(n) if le[l0][T] and le[l1][T] and le[F[d][T]][T]])
            if le[meet_all([l0, F[d][U]])][d]: ok = False
    r['HO2'] = ok
    return r
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        r = check(m)
        print(p.split('/')[-1], {k: r.get(k) for k in ('Jtop', 'HU0', 'HU1', 'XE_sigma', 'sigma_cycle', 'sigma_edges', 'hd', 'rows_d', 'XD2', 'XH2', 'XHP', 'HO2', 'HubStage')})
