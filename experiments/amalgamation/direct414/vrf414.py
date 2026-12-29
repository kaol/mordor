"""§34.3z⁴¹⁴ independent brute force (vrf405.load, not lm412): for a model {sets, F, S}, a row c and a flag, check
(1) world: HU_0, S closed, J != top; (2) the restricted hinge outputs at c: at every item (p -> e inside S, lam_e !<= lam_p,
atom t <= p ^ e) kept by the flag, e <= F(t,T) v t for every T >= lam_p v lam_e with F(t,T) <= T; (3) AdjFloor and
EdgeFloor at c (floor(c,y): h(y) >= 4, y <= J, every atom below F(t,y) for all atoms t lies below c)."""
import json, sys
sys.path.insert(0, '../verdict405'); from vrf405 import load
def check(m, c, flag):
    S = m['S']; L = load(m); F, le, h, n, lam, jn = L['F'], L['le'], L['h'], L['n'], L['lam'], L['join']
    top = max(range(n), key=lambda u: h[u]); bot = min(range(n), key=lambda u: h[u]); ats = [t for t in range(n) if h[t] == 1]
    edge = lambda p, e: e != p and le[e][lam(p)] and lam(e) != lam(p)
    J = bot
    for q in S: J = jn(J, lam(q))
    hu0 = all(F[bot][B] != bot for B in range(n) if h[B] >= 4)
    closed = all(any(edge(p, q) for p in S) for q in S) and all(any(edge(q, e) for e in S) for q in S)
    def keep(p, e, t):
        adj = c in (p, e) or edge(e, c) or edge(c, p)
        return {'HOat': le[t][c], 'HOna': not le[t][c], 'HOnb': adj, 'HOco': c not in (p, e) and not adj, 'HOinc': c in (p, e), 'HO': True}[flag]
    fails = []
    for p in S:
        for e in S:
            if not edge(p, e) or le[lam(e)][lam(p)]: continue
            A = jn(lam(p), lam(e))
            for t in ats:
                if not (le[t][p] and le[t][e]) or not keep(p, e, t): continue
                for T in range(n):
                    if le[A][T] and le[F[t][T]][T] and not le[e][jn(F[t][T], t)]: fails.append((p, e, t, T)); break
    def wit(y): return h[y] >= 4 and le[y][J] and all(le[a][c] for a in ats if all(le[a][F[t][y]] for t in ats))
    E = [(a, b) for a in S for b in S if edge(a, b)]
    ef = any(wit(jn(lam(a), lam(b))) for (a, b) in E)
    af = any(wit(jn(lam(a), lam(b))) for (a, b) in E if c in (a, b) or edge(b, c) or edge(c, a))
    return dict(HU0=hu0, closed=closed, Jtop=(J == top), restricted_HO_fails=fails, EdgeFloor=ef, AdjFloor=af)
if __name__ == '__main__':
    m = json.load(open(sys.argv[1])); print(sys.argv[1], check(m, int(sys.argv[2]), sys.argv[3]))
