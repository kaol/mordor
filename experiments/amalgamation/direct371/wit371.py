"""§34.3z³⁷¹ samples only: for every depth-2 chordless cycle with HT-up at t in the given models, at each triple x list
the HT witnesses y and tag them: Lj = λ_{z_{i-1}} ⊔ λ_{z_i} for a row z_i >= x (adjacent-line join), Dz = a descent point
of a cycle row z >= x; also report whether some adjacent-line join over a row >= x has height exactly k+2."""
import json, sys
import tight_probe as tp; ss = tp.ss
for fn in sys.argv[1:]:
    Ms = json.load(open(fn)); Ms = Ms if isinstance(Ms, list) else [Ms]
    for M in Ms:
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
            for x in sorted({em[i] for i in range(m) if em[i] == em[(i + 1) % m]}):
                W = [y for y in range(n) if h[y] >= k + 2 and le[x][y] and le[F[x][y]][x]]
                LJ = {jn[lam(Z[i - 1])][lam(Z[i])]: Z[i] for i in range(m) if le[x][Z[i]]}
                tags = [(y, ('L%d' % LJ[y] if y in LJ else '') + ''.join('D%d' % z for z in Z if le[x][z] and y in desc(z))) for y in W]
                print(fn.split('/')[-1][:34], M.get('col'), M.get('idx'), 'triple', x, 'em', em, 'LJ heights', {y: h[y] for y in LJ}, 'witnesses', tags)
