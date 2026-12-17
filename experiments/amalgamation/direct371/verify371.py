"""§34.3z³⁷¹ brute force from the statements (not from tg2.py). For each model and each chordless exit-up cycle Z of
height-k rows with t = ⨅Z of height k-2 and HT-up at t (no y >= t, h y >= k+2, F(t,y) <= t), report:
  AF  some cycle line λ_c with F(t, λ_c) ≰ t        (refutes AllFlat)
  TE  no triple                                        (refutes TripleExists)
  PT  a triple x (middle row b) with F(x, d_b) ≰ x, d_b = last descent point of b of height >= k+2  (refutes PenultTriple)
and at each triple the HT witnesses y (h y >= k+2, y >= x, F(x,y) <= x)."""
import json, sys
import tight_probe as tp; ss = tp.ss
for fn in sys.argv[1:]:
    for M in json.load(open(fn)):
        F = M['F']; k = M['k']; L = ss.Lat(M['sets']); n = L.n; le = L.le; h = L.rank; top = L.top; mt = L.meet
        def desc(x):
            u = top; ds = [u]
            for _ in range(n + 2):
                if h[u] <= k + 1: return ds
                u = F[x][u]; ds.append(u)
            return None
        lam = lambda x: (desc(x) or [None])[-1]
        ht = lambda x: not any(le[x][y] and h[y] >= k + 2 and le[F[x][y]][x] for y in range(n))
        X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
        E = {c: {e for e in X if e != c and le[e][lam(c)] and lam(e) != lam(c)} for c in X}
        out = []
        def dfs(p):
            for e in E[p[-1]]:
                if e == p[0] and len(p) >= 3:
                    if all(p[j] not in E[p[i]] for i in range(len(p)) for j in range(len(p)) if j not in (i, (i + 1) % len(p))): out.append(p)
                elif e > p[0] and e not in p and len(p) < 7: dfs(p + [e])
        for s in X: dfs([s])
        for Z in out:
            m = len(Z); t = Z[0]
            for q in Z: t = mt[t][q]
            if h[t] != k - 2 or not ht(t): continue
            em = [mt[Z[i]][Z[(i + 1) % m]] for i in range(m)]
            tri = [(i, em[i]) for i in range(m) if em[i] == em[(i + 1) % m]]
            af = [c for c in Z if not le[F[t][lam(c)]][t]]
            pt = [(x, Z[(i + 1) % m], desc(Z[(i + 1) % m])[-2], F[x][desc(Z[(i + 1) % m])[-2]]) for i, x in tri if not le[F[x][desc(Z[(i + 1) % m])[-2]]][x]]
            wit = {x: [y for y in range(n) if h[y] >= k + 2 and le[x][y] and le[F[x][y]][x]] for i, x in tri}
            print(fn.split('/')[-1][:40], M.get('col'), M.get('idx'), 'Z', Z, 't', t, 'em', em, '| AF', af, 'TE', not tri, 'PT', pt, '| HT witnesses at triples', wit)
