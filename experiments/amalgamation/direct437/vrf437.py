"""§34.3z⁴³⁷ brute force: vrf436.check plus HubUc (d an atom in two sigma-rows and some flat z <= U_c, c a sigma-row through
d, routes u: u <= a(z) or F(z,u) <= z) and HubFd (the same with z <= F(d, U_c)); guard2 = d an atom in two sigma-rows."""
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
    def meet_all(S):
        lb = [z for z in range(n) if all(le[z][s] for s in S)]; return next(z for z in lb if all(le[w][z] for w in lb))
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    d, u = r['d'], r['u']; sig = {int(k): v for k, v in m['sigma'].items()}; pred = {e: c for c, e in sig.items()}
    route = lambda z: F[bot][z] == bot and (le[u][a(z)] or le[F[z][u]][z])
    rd = [c for c in sig if le[d][c]]
    r['guard2'] = h[d] == 1 and len(rd) >= 2
    Us = [meet_all([T for T in range(n) if le[lam(c)][T] and le[lam(pred[c])][T] and le[F[d][T]][T]]) for c in rd]
    r['HubUc'] = any(route(z) and any(le[z][U] for U in Us) for z in range(n))
    r['HubFd'] = any(route(z) and any(le[z][F[d][U]] for U in Us) for z in range(n))
    return r
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        r = check(m)
        print(p.split('/')[-1], {k: r.get(k) for k in ('Jtop', 'HU0', 'HU1', 'XE_sigma', 'sigma_cycle', 'sigma_edges', 'guard2', 'HO2', 'HubStage', 'HubUc', 'HubFd')})
