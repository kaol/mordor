#!/usr/bin/env python3
"""brief403 bf403.py: independent brute-force library + analyser, written from the brief's statements only
(no import of tight_probe, lat401, vrf*, any tester).

Model JSON: keys sets (int bitmasks, order = subset order), F (n x n table, F[x][y]), optional k (default 2), S.
Computes heights (longest chain from bot), landings lam_q (first point of height <= k+1 on (F q)^i top),
rows (h q = k, q < lam_q), edges c->e (e != c, e <= lam_c, lam_e != lam_c), the maximal successor-closed row set
(core) and all its successor-closed subsets on request, a(x) (gfp of row x by Kleene from top), b(y) (lfp of
column y from bot), stages R_0..R_3, HU_j, and for a cycle set S: J = join of lines, p = F(bot,J), JFlat, JoinPost0.
usage: bf403.py model.json [...]      (analyses the core and every minimal successor-closed set)
"""
import json, sys, itertools

class M:
    def __init__(s, m):
        s.sets = m['sets']; F = m['F']
        if isinstance(F, str): F = json.loads(F)
        s.F = F; s.k = m.get('k', 2); n = s.n = len(s.sets)
        le = s.le = [[(s.sets[i] & ~s.sets[j]) == 0 for j in range(n)] for i in range(n)]
        s.bot = next(i for i in range(n) if all(le[i][j] for j in range(n)))
        s.top = next(i for i in range(n) if all(le[j][i] for j in range(n)))
        def lub(i, j):
            ub = [x for x in range(n) if le[i][x] and le[j][x]]
            lst = [x for x in ub if all(le[x][y] for y in ub)]; assert len(lst) == 1; return lst[0]
        def glb(i, j):
            lb = [x for x in range(n) if le[x][i] and le[x][j]]
            gst = [x for x in lb if all(le[y][x] for y in lb)]; assert len(gst) == 1; return gst[0]
        s.jn = [[lub(i, j) for j in range(n)] for i in range(n)]
        s.mt = [[glb(i, j) for j in range(n)] for i in range(n)]
        for x in range(n):
            for x2 in range(n):
                if le[x][x2]:
                    for y in range(n):
                        assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'F not monotone'
        h = [None] * n
        def H(x):
            if h[x] is None:
                bl = [y for y in range(n) if y != x and le[y][x]]
                h[x] = 0 if not bl else 1 + max(H(y) for y in bl)
            return h[x]
        for x in range(n): H(x)
        s.h = h
        s.A = [s._a(x) for x in range(n)]; s.B = [s._b(y) for y in range(n)]
        R = [{s.bot}]
        for _ in range(4):
            D = R[-1]; gen = set(D) | {s.A[x] for x in D} | {y for y in range(n) if s.B[y] in D}
            R.append({w for w in range(n) if any(le[w][g] for g in gen)})
        s.R = R
        s.lam = [s._lam(q) for q in range(n)]
        s.rows = [q for q in range(n) if h[q] == s.k and s.lam[q] is not None and le[q][s.lam[q]] and s.lam[q] != q]
    def _a(s, x):
        v = s.top
        while s.F[x][v] != v: v = s.F[x][v]
        return v
    def _b(s, y):
        v = s.bot
        while s.F[v][y] != v: v = s.F[v][y]
        return v
    def desc(s, q):
        out = [s.top]
        while True:
            nx = s.F[q][out[-1]]
            if nx == out[-1]: return out
            out.append(nx)
    def _lam(s, q):
        return next((z for z in s.desc(q) if s.h[z] <= s.k + 1), None)
    def edge(s, c, e):
        return c != e and s.le[e][s.lam[c]] and s.lam[e] != s.lam[c]
    def core(s, base=None):
        X = set(s.rows if base is None else base)
        while True:
            T = {c for c in X if any(s.edge(c, e) for e in X)}
            if T == X: return sorted(X)
            X = T
    def minimal_sets(s):
        """minimal nonempty successor-closed sets = for each c in core, the forward-reachable closure is closed; take minimal ones."""
        C = s.core(); out = []
        reach = {}
        for c in C:
            seen = {c}; st = [c]
            while st:
                x = st.pop()
                for e in C:
                    if s.edge(x, e) and e not in seen: seen.add(e); st.append(e)
            reach[c] = frozenset(seen)
        # a forward closure need not be successor-closed? it is: every member has a successor in core, and successors are in closure.
        cands = set(reach.values())
        return sorted([sorted(X) for X in cands if not any(Y < X for Y in cands)])
    def HU(s, j):
        k = s.k
        return all(not s.le[s.F[x][y]][x] for x in range(s.n) if s.h[x] <= j for y in range(s.n) if s.h[y] >= k + 2 and s.le[x][y])
    def HUfail(s, j):
        k = s.k
        return [(x, y) for x in range(s.n) if s.h[x] <= j for y in range(s.n) if s.h[y] >= k + 2 and s.le[x][y] and s.le[s.F[x][y]][x]]
    def J(s, S):
        z = s.bot
        for c in S: z = s.jn[z][s.lam[c]]
        return z
    def jstats(s, S):
        J = s.J(S); F = s.F; bot = s.bot
        p = F[bot][J]
        return dict(S=sorted(S), J=J, hJ=s.h[J], p=p, hp=s.h[p], p_le_J=s.le[p][J], Fbp=F[bot][p], JFlat=F[bot][p] == bot,
                    FpJ=F[p][J], JP0=s.le[J][F[p][J]], JinR2=J in s.R[2], bJ=s.B[J], aP=s.A[p],
                    FJJ=F[J][J], J_prefixed_p=s.le[F[p][J]][J])

if __name__ == '__main__':
    for fn in sys.argv[1:]:
        d = json.load(open(fn)); ms = d if isinstance(d, list) else [d]
        for i, m in enumerate(ms):
            if 'F' not in m: continue
            mm = M(m)
            print(fn, i, 'n', mm.n, 'HU0', mm.HU(0), 'HU1', mm.HU(1), 'core', mm.core(), 'u', mm.F[mm.bot][mm.top])
            for S in mm.minimal_sets() + ([mm.core()] if mm.core() else []):
                print('   ', mm.jstats(S))
