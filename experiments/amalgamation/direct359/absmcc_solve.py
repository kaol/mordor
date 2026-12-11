from pysat.solvers import Cadical153
k = 2
def solve(L, lines, s, ht):
    n = L.n; le = L.le; h = L.rank; jn = L.join
    ids = {}; S = Cadical153(); add = S.add_clause
    def v(*key):
        if key not in ids: ids[key] = len(ids) + 1
        return ids[key]
    g = lambda A, w: v('g', A, w); U = lambda A, u: v('U', A, u)
    for A in range(n):
        add([g(A, w) for w in range(n)])
        for w in range(n):
            for w2 in range(w + 1, n): add([-g(A, w), -g(A, w2)])
        for u in range(n):
            ls = [g(A, w) for w in range(n) if le[u][w]]
            add([-U(A, u)] + ls); [add([U(A, u), -l]) for l in ls]
    for A in range(n):
        for A2 in L.covers_up[A]:
            for u in range(n): add([-U(A, u), U(A2, u)])
    for lam in lines:
        for w in range(n):
            if not le[w][lam]: add([-g(lam, w)])
        for A in range(n):
            if le[A][lam]: continue
            for w in range(n):
                if le[A][jn[w][lam]]: add([-g(A, w)])
    if ht:
        for B in range(n):
            if h[B] >= k + 2:
                for w in range(n):
                    if le[w][s]: add([-g(B, w)])
    if not S.solve(): return None
    m = set(l for l in S.get_model() if l > 0)
    return [next(w for w in range(n) if ids[('g', A, w)] in m) for A in range(n)]

