"""§34.3z³⁶⁸ samples only: in HU_{k-1} cycle models, where is F(⊥,⊤) relative to the bridges and the cycle's landings?"""
import json, sys
import tight_probe as tp; ss = tp.ss
for fn in sys.argv[1:]:
    D = json.load(open(fn)); Ms = D if isinstance(D, list) else [D]
    for M in Ms:
        F = M['F']; k = M.get('k', 3); L = ss.Lat(M['sets']); n = L.n; le = L.le; h = L.rank; top = L.top
        hu = all(not le[F[x][y]][x] for x in range(n) if h[x] <= k - 1 for y in range(n) if h[y] >= k + 2 and le[x][y])
        def lam(x):
            u = top
            for _ in range(n + 2):
                if h[u] <= k + 1: return u
                u = F[x][u]
        Xs = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
        E = {c: [e for e in Xs if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in Xs}
        V = set(Xs)
        while True:
            T = {c for c in V if any(e in V for e in E[c])}
            if T == V: break
            V = T
        if not V or not hu: continue
        t0 = F[0][top]; br = [r for r in range(n) if h[r] == k and F[0][r] == 0 and F[r][top] == top]
        d0 = [top]
        while F[0][d0[-1]] != d0[-1]: d0.append(F[0][d0[-1]])
        print(fn.split('/')[-1][:34], 'F(⊥,⊤)', t0, 'h', h[t0], 'bridge?', t0 in br, 'bridges ≤ F(⊥,⊤)', [r for r in br if le[r][t0]],
              'row ⊥ descent', [(u, h[u]) for u in d0], 'cycle lams ≥ F(⊥,⊤)?', all(le[t0][lam(c)] for c in V), 'F(⊥,⊤) ≤ some cycle lam', any(le[t0][lam(c)] for c in V))
