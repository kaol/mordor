"""§34.3z⁴³⁵ brute force: vrf434.check plus XDH (d an atom -> no pin F(d,B) <= d at a column B, h(B) >= 4, with
lam_c <= B <= hingeTop(d, lam_c, lam_p) for a sigma-row c >= d and its sigma-predecessor p; hingeTop = meet of the T >=
lam_c v lam_p with F(d,T) <= T) and XH2 (XDH imposed only when d lies in two sigma-rows); d_edge_atom."""
import json, sys
sys.path.insert(0, '.')
from vrf405 import load
from vrf434 import check as c434
def check(m):
    r = c434(m); L = load(m); F, le, h, n, top = L['F'], L['le'], L['h'], L['n'], L['top']
    def lam(q):
        w = top
        while h[w] > 3: w = F[q][w]
        return w
    def meet_all(S):
        lb = [z for z in range(n) if all(le[z][s] for s in S)]; return next(z for z in lb if all(le[w][z] for w in lb))
    def mt(x, y): return meet_all([x, y])
    d = r['d']; sig = {int(k): v for k, v in m['sigma'].items()}; pred = {e: c for c, e in sig.items()}
    at = h[d] == 1
    bad = False
    for c in sig:
        if not le[d][c]: continue
        l0, l1 = lam(c), lam(pred[c])
        top_ = meet_all([T for T in range(n) if le[l0][T] and le[l1][T] and le[F[d][T]][T]])
        for B in range(n):
            if h[B] >= 4 and le[l0][B] and le[B][top_] and le[F[d][B]][d]: bad = True
    r['XDH'] = not at or not bad
    badp = False
    rd = [c for c in sig if le[d][c]]
    for c in rd:
        for c2 in rd:
            if c2 == c or lam(c) == lam(c2): continue
            l0, l1 = lam(c), lam(c2)
            top_ = meet_all([T for T in range(n) if le[l0][T] and le[l1][T] and le[F[d][T]][T]])
            for B in range(n):
                if h[B] >= 4 and le[l0][B] and le[B][top_] and le[F[d][B]][d]: badp = True
    r['XHP'] = not at or not badp
    r['pair_meet_h'] = sorted({h[mt(lam(c), lam(c2))] for c in rd for c2 in rd if c2 != c and lam(c) != lam(c2)})
    r['XH2'] = not at or r['rows_d'] < 2 or r['XDH']
    r['d_edge_atom'] = any(mt(c, e) == d for c, e in sig.items())
    return r
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        r = check(m)
        print(p.split('/')[-1], {k: r.get(k) for k in ('Jtop', 'HU0', 'HU1', 'XE_sigma', 'sigma_cycle', 'sigma_edges', 'hd', 'rows_d', 'd_edge_atom', 'XDR', 'XD2', 'XDH', 'XH2', 'XHP', 'pair_meet_h', 'HubStage')})
