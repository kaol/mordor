"""§34.3z⁴³³ worker brute force: vrf432.check plus, on the chosen cycle sigma: XDR (d an atom -> F(d,B) not <= d for every
B with h(B) >= 4 above lam_c of a sigma-row c >= d), XDL (same with lam_c >= d), s_u = join of the edge atoms below u and
whether s_u in R_2, HubBelow (some flat z <= u routes u)."""
import json, sys
sys.path.insert(0, '.')
from vrf405 import load
from vrf432 import check as c432
def check(m):
    r = c432(m); L = load(m); F, le, h, n, bot, top = L['F'], L['le'], L['h'], L['n'], L['bot'], L['top']
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    def b(y):
        x = bot
        while F[x][y] != x: x = F[x][y]
        return x
    def lam(q):
        w = top
        while h[w] > 3: w = F[q][w]
        return w
    def jn(x, y):
        ub = [z for z in range(n) if le[x][z] and le[y][z]]; return next(z for z in ub if all(le[z][w] for w in ub))
    def mt(x, y):
        lb = [z for z in range(n) if le[z][x] and le[z][y]]; return next(z for z in lb if all(le[w][z] for w in lb))
    down = lambda S: {x for x in range(n) if any(le[x][s] for s in S)}
    R = [down({bot})]
    for j in range(2):
        R.append(down(set(R[j]) | {a(x) for x in R[j]} | {y for y in range(n) if b(y) in R[j]}))
    u, d = r['u'], r['d']
    sig = {int(k): v for k, v in (m.get('sigma') or {}).items()}
    pin = lambda B: h[B] >= 4 and le[d][B] and le[F[d][B]][d]
    rows = list(sig)
    r['XDR'] = h[d] != 1 or not any(pin(B) for c in rows if le[d][c] for B in range(n) if le[lam(c)][B])
    r['XDT'] = h[d] != 1 or not le[F[d][top]][d]
    r['XDL'] = h[d] != 1 or not any(pin(B) for c in rows if le[d][lam(c)] for B in range(n) if le[lam(c)][B])
    su = bot
    for c in rows:
        e = mt(c, sig[c])
        if le[e][u]: su = jn(su, e)
    r['su_in_R2'] = su in R[2]
    R1 = R[1]
    r['HubBelow'] = any(le[z][u] and (le[u][a(z)] or le[F[z][u]][z]) for z in R1)
    return r
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        r = check(m)
        print(p.split('/')[-1], {k: r.get(k) for k in ('Jtop', 'HU0', 'HU1', 'XE_sigma', 'sigma_cycle', 'sigma_edges', 'hu', 'hd', 'XDA', 'XDL', 'XDR', 'XDT', 'HubStage', 'su_in_R2', 'HubBelow', 'AU', 'BU')})
