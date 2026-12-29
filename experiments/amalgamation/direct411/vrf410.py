"""§34.3z⁴¹⁰ brute force, written from the statements (lattice from verdict405/vrf405.load).
For a model and S: closedness, HU_0, J, every x with F(x,J) <= x and J !<= x, and at every hinge item (edge p -> c inside
S: c <= lam_p, lam_c != lam_p; atom t <= p ^ c): JOut (c <= F(t,J) v t), HO (the output at every F_t-prefixed
T >= lam_p v lam_c), AllLow (least such T <= J); PJ (F(bot,J) <= J); OAF (no nonempty C within S and atom s below every
row of C with every row of C having a successor and a predecessor in C); distributivity of the lattice."""
import json, sys, itertools
sys.path.insert(0, '../verdict405'); from vrf405 import load
def check(m, S):
    L = load(m); F, le, h, n, lam, jn = L['F'], L['le'], L['h'], L['n'], L['lam'], L['join']
    top = max(range(n), key=lambda u: h[u])
    edge = lambda p, c: c != p and le[c][lam(p)] and lam(c) != lam(p)
    assert all(h[c] == 2 and le[c][lam(c)] and lam(c) != c for c in S), 'rows'
    assert all(any(edge(c, e) for e in S) for c in S), 'S successor-closed'
    srcs = [c for c in S if not any(edge(p, c) for p in S)]
    hu0 = all(not le[F[0][B]][0] for B in range(n) if h[B] >= 4)
    J = 0
    for c in S: J = jn(J, lam(c))
    xs = [x for x in range(n) if le[F[x][J]][x] and not le[J][x]]
    ats = [t for t in range(n) if h[t] == 1]
    items = [(p, c, t) for p in S for c in S if edge(p, c) for t in ats if le[t][p] and le[t][c]]
    out = lambda t, c, T: le[c][jn(F[t][T], t)]
    def U(t, p, c):
        cand = [T for T in range(n) if le[jn(lam(p), lam(c))][T] and le[F[t][T]][T]]
        mn = [T for T in cand if all(le[T][T2] for T2 in cand)]; assert len(mn) == 1; return mn[0]
    jout = [it for it in items if not out(it[2], it[1], J)]
    ho = [it for it in items if not all(out(it[2], it[1], T) for T in range(n) if le[jn(lam(it[0]), lam(it[1]))][T] and le[F[it[2]][T]][T])]
    low = [it for it in items if not le[U(it[2], it[0], it[1])][J]]
    pj = le[F[0][J]][J]
    oaf_viol = []
    for s0 in ats:
        up = [c for c in S if le[s0][c]]
        for r in range(1, len(up) + 1):
            for C in itertools.combinations(up, r):
                if all(any(edge(c, e) for e in C) and any(edge(p, c) for p in C) for c in C): oaf_viol.append((s0, C))
    meet = lambda a, b: max((u for u in range(n) if le[u][a] and le[u][b]), key=lambda u: h[u])
    dist = all(meet(a, jn(b, c)) == jn(meet(a, b), meet(a, c)) for a in range(n) for b in range(n) for c in range(n))
    edges_no_atom = [(p, c) for p in S for c in S if edge(p, c) and not any(le[t][p] and le[t][c] for t in ats)]
    return dict(n=n, top=top, J=J, hJ=h[J], HU0=hu0, closed=not srcs, sources=srcs, xs=xs, items=len(items),
                JOut_fail=jout, HO_fail=ho, AllLow_fail=low, PJ=pj, OAF_violations=oaf_viol, distributive=dist,
                change_edges=edges_no_atom)
if __name__ == '__main__':
    d = json.load(open(sys.argv[1])); m = d[int(sys.argv[3])] if len(sys.argv) > 3 and isinstance(d, list) else d
    S = json.loads(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2] != '-' else m['S']
    print(check(m, S))
