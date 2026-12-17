"""§34.3z³⁷² anatomy (samples only): for each chordless depth-2 cycle with HT at t over columns above a cycle line,
run the level-k hinge at s = t for each consecutive pair (L0, L1) = (λ_i, λ_{i+1}) and (λ_{i+1}, λ_i), b = z_{i+1}:
U = least F t-prefixed above L0, L1; w = a least-height element of [L0, U] with F t w ⊔ L0 <= w, h w > k+1;
ψ = F t w ⊔ t. Report ψ (height) against em_i, em_{i+1}, and whether z_{i+1} <= D = F t T ⊔ t."""
import json, sys
sys.path.insert(0, '.'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
import tight_probe as tp; ss = tp.ss
for fn in sys.argv[1:]:
    Ms = json.load(open(fn)); Ms = Ms if isinstance(Ms, list) else [Ms]
    for M in Ms:
        F = M['F']; k = M['k']; L = ss.Lat(M['sets']); n = L.n; le = L.le; h = L.rank; top = L.top; mt = L.meet; jn = L.join
        def desc(x):
            u = top
            for _ in range(n + 2):
                if h[u] <= k + 1: return u
                u = F[x][u]
        X = [q for q in range(n) if h[q] == k and desc(q) is not None and le[q][desc(q)] and desc(q) != q]
        lam = {q: desc(q) for q in X}
        E = {c: {e for e in X if e != c and le[e][lam[c]] and lam[e] != lam[c]} for c in X}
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
            if h[t] != k - 2: continue
            phi = lambda y: F[t][y]
            lines = [lam[q] for q in Z]
            if any(le[phi(y)][t] for y in range(n) if h[y] >= k + 2 and any(le[l][y] for l in lines)): continue
            def lpp(bs):
                P = [y for y in range(n) if all(le[b][y] for b in bs) and le[phi(y)][y]]
                r = top
                for y in P: r = mt[r][y]
                return r
            T = lpp(lines); D = jn[phi(T)][t]
            em = [mt[Z[i]][Z[(i + 1) % m]] for i in range(m)]
            rep = []
            for i in range(m):
                b = Z[(i + 1) % m]; psis = []
                for L0, L1 in ((lines[i], lines[(i + 1) % m]), (lines[(i + 1) % m], lines[i])):
                    U = lpp([L0, L1])
                    cand = [w for w in range(n) if le[L0][w] and le[w][U] and le[jn[phi(w)][L0]][w] and h[w] > k + 1]
                    hmin = min(h[w] for w in cand)
                    psis.append(sorted({jn[phi(w)][t] for w in cand if h[w] == hmin}))
                rep.append((b, [[(p, h[p], 'em_i' if p == em[i] else 'em_i+1' if p == em[(i + 1) % m] else '') for p in ps] for ps in psis], 'z<=D' if le[b][D] else 'z!<=D'))
            print(fn.split('/')[-1][:36], 'Z', Z, 't', t, 'em', em, 'triples', [i for i in range(m) if em[i] == em[(i + 1) % m]])
            for r in rep: print('    ', r)
