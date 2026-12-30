"""§34.3z⁴¹² brute force, written from the statements (lattice via verdict405/vrf405.load), extending vrf410:
PHub (every row c of S has an atom a <= c with a <= F(bot,J)); RowFloor (every row c of S has some y <= J, h(y) >= 4,
such that every atom a with a <= F(t,y) for all atoms t lies below c); JPre (F(t,J) <= J at every item atom t);
AOut (c <= F(t, lam_p v lam_c) v t at every item)."""
import json, sys
sys.path.insert(0, '../verdict405'); from vrf405 import load
from vrf410 import check as check410
def check(m, S):
    r = check410(m, S)
    L = load(m); F, le, h, n, lam, jn = L['F'], L['le'], L['h'], L['n'], L['lam'], L['join']
    edge = lambda p, c: c != p and le[c][lam(p)] and lam(c) != lam(p)
    J = r['J']; ats = [t for t in range(n) if h[t] == 1]
    items = [(p, c, t) for p in S for c in S if edge(p, c) for t in ats if le[t][p] and le[t][c]]
    r['PHub_fail'] = [c for c in S if not any(le[a][c] and le[a][F[0][J]] for a in ats)]
    def floor_ok(c):
        for y in range(n):
            if h[y] >= 4 and le[y][J]:
                common = [a for a in ats if all(le[a][F[t][y]] for t in ats)]
                if all(le[a][c] for a in common): return True
        return False
    r['RowFloor_fail'] = [c for c in S if not floor_ok(c)]
    r['JPre_fail'] = sorted({(p, c, t) for (p, c, t) in items if not le[F[t][J]][J]})
    r['AOut_fail'] = [(p, c, t) for (p, c, t) in items if not le[c][jn(F[t][jn(lam(p), lam(c))], t)]]
    return r
if __name__ == '__main__':
    d = json.load(open(sys.argv[1])); m = d[int(sys.argv[3])] if len(sys.argv) > 3 and isinstance(d, list) else d
    S = json.loads(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2] != '-' else m['S']
    r = check(m, S); keep = ['n','J','HU0','closed','sources','HO_fail','JOut_fail','AllLow_fail','PJ','OAF_violations','distributive','PHub_fail','RowFloor_fail','JPre_fail','AOut_fail']
    print({k: r[k] for k in keep})

def cross(m, S):
    """EdgeCross at every item: some q in {p, c} has a descent step w0 -> F(q,w0) (w0 on q's descent above its line)
    with lam_p v lam_c <= w0 and F(q,w0) <= J. RowCross: some q in S has a step with J <= w0 and F(q,w0) <= J."""
    L = load(m); F, le, h, n, lam, jn = L['F'], L['le'], L['h'], L['n'], L['lam'], L['join']
    top = max(range(n), key=lambda u: h[u])
    def desc(q):
        ws = [top]
        while h[ws[-1]] > 3: ws.append(F[q][ws[-1]])
        return ws
    edge = lambda p, c: c != p and le[c][lam(p)] and lam(c) != lam(p)
    J = 0
    for c in S: J = jn(J, lam(c))
    ats = [t for t in range(n) if h[t] == 1]
    steps = lambda q: [(w, F[q][w]) for w in desc(q)[:-1]]
    items = [(p, c, t) for p in S for c in S if edge(p, c) for t in ats if le[t][p] and le[t][c]]
    ec = [(p, c, t) for (p, c, t) in items if not any(le[jn(lam(p), lam(c))][w] and le[v][J] for q in (p, c) for (w, v) in steps(q))]
    rc = any(le[J][w] and le[v][J] for q in S for (w, v) in steps(q))
    return dict(EdgeCross_fail=ec, RowCross=rc)
