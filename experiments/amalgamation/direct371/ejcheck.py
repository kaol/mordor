"""§34.3z³⁷¹ brute force (from the statements): for each model, each chordless depth-2 cycle with HT-up at t, at every
run of length >= 2 (value x) print the start join (λ_{prev} ⊔ λ_{start}) and end join (λ_{end-1} ⊔ λ_{end}), whether
F(x, ·) of each is <= x, HT at x, and the HT witnesses at x."""
import json, sys
import tight_probe as tp; ss = tp.ss
for fn in sys.argv[1:]:
    for M in json.load(open(fn)):
        if M['col'][:2] not in ('EJ', 'TX', 'SJ', 'BJ'): continue
        F = M['F']; k = M['k']; L = ss.Lat(M['sets']); n = L.n; le = L.le; h = L.rank; top = L.top; mt = L.meet; jn = L.join
        def desc(x):
            u = top; ds = [u]
            for _ in range(n + 2):
                if h[u] <= k + 1: return ds
                u = F[x][u]; ds.append(u)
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
            print(M['col'], M['idx'], 'Z', Z, 't', t, 'em', em, 'lams', [lam(c) for c in Z])
            for i in range(m):
                x = em[i]
                if em[(i - 1) % m] == x or em[(i + 1) % m] != x: continue   # i = first edge of a run
                j = i
                while em[(j + 1) % m] == x: j += 1
                s0, e0 = Z[i % m], Z[(j + 1) % m]       # start row, end row
                SJ = jn[lam(Z[(i - 1) % m])][lam(s0)]; EJ = jn[lam(Z[j % m])][lam(e0)]
                W = [w for w in range(n) if h[w] >= k + 2 and le[x][w] and le[F[x][w]][x]]
                print('   run x', x, 'len', j - i + 1, 'start', s0, 'SJ', SJ, h[SJ], le[F[x][SJ]][x], 'end', e0, 'EJ', EJ, h[EJ], le[F[x][EJ]][x], 'HT@x', ht(x), 'W', W)
