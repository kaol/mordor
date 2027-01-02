"""§34.3z⁴³¹ worker brute force for the hub statements on J_C = top, written from the definitions (not from brief431):
exact stages R_0..R_2 (R_{j+1} = down(R_j u a(R_j) u {y : b(y) in R_j})), u = F(bot,top), d = F(bot,u),
HubStage = u in R_2, XDA = (d an atom -> HT at d), BU = b(u) in R_1, AU = u <= a(z) for some z in R_1,
UF = F(u,top) = top, CGS_top = some y in R_2 with F(y,top) = top; plus vrf430.check (XE on the chosen cycle sigma)."""
import json, sys
sys.path.insert(0, '.')
from vrf405 import load
from vrf430 import check as c430
def check(m):
    r = c430(m); L = load(m); F, le, h, n, bot, top = L['F'], L['le'], L['h'], L['n'], L['bot'], L['top']
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    def b(y):
        x = bot
        while F[x][y] != x: x = F[x][y]
        return x
    down = lambda S: {x for x in range(n) if any(le[x][s] for s in S)}
    R = [down({bot})]
    for j in range(2):
        G = set(R[j]) | {a(x) for x in R[j]} | {y for y in range(n) if b(y) in R[j]}
        R.append(down(G))
    u = F[bot][top]; d = F[bot][u]
    HT = lambda s_: all(not le[F[s_][B]][s_] for B in range(n) if h[B] >= 4 and le[s_][B])
    r.update(u=u, d=d, hd=h[d], HubStage=u in R[2], XDA=(h[d] != 1) or HT(d), BU=b(u) in R[1],
             AU=any(le[u][a(z)] for z in R[1]), UFw=F[u][top] == top,
             CGStop=any(F[y][top] == top for y in R[2]), u_in_R1=u in R[1], top_in_R2=top in R[2])
    sig = {int(k): v for k, v in (m.get('sigma') or {}).items()}
    if sig:                                    # sigma: every step a row-graph edge, one cycle through all of S
        def lam(q):
            w = top
            while h[w] > 3: w = F[q][w]
            return w
        edge = lambda b0, b1: b1 != b0 and h[b0] == 2 and h[b1] == 2 and le[b0][lam(b0)] and b0 != lam(b0) \
            and le[b1][lam(b0)] and lam(b1) != lam(b0)
        c0 = next(iter(sig)); seen = [c0]; c = sig[c0]
        while c != c0 and c not in seen: seen.append(c); c = sig[c]
        r.update(sigma_cycle=(c == c0 and sorted(seen) == sorted(m['S'])), sigma_edges=all(edge(c, sig[c]) for c in sig))
    return r
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        print(p.split('/')[-1], check(m))
