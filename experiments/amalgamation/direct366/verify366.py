"""§34.3z³⁶⁶: brute-force check (written from the statements): HU_{k-1}; bridges (r with F(⊥,r)=⊥, F(r,⊤)=⊤) by height;
full landings λ_q (F(λ_q,⊤)=⊤) and whether they lie in R_{k-2}; and an exit-up cycle among height-k rows q < λ_q."""
import json, sys
import tight_probe as tp; ss = tp.ss
for fn in sys.argv[1:]:
    M = json.load(open(fn)); M = M[0] if isinstance(M, list) else M
    F = M['F']; k = M.get('k', 3); L = ss.Lat(M['sets']); n = L.n; le = L.le; h = L.rank; top = L.top
    for x in range(n):
        for z in range(n):
            if le[x][z]:
                for y in range(n): assert le[F[x][y]][F[z][y]] and le[F[y][x]][F[y][z]]
    def a(x):
        v = top
        while F[x][v] != v: v = F[x][v]
        return v
    def b(y):
        v = 0
        while F[v][y] != v: v = F[v][y]
        return v
    A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
    R = [{w for w in range(n) if le[w][0]}]
    for _ in range(k):
        D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
        R.append({w for w in range(n) if any(le[w][g] for g in gen)})
    HU = all(not le[F[x][y]][x] for x in range(n) if h[x] <= k - 1 for y in range(n) if h[y] >= k + 2 and le[x][y])
    def lam(x):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[x][u]
    rows = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    V = set(rows)
    while True:
        T = {c for c in V if any(e in V for e in E[c])}
        if T == V: break
        V = T
    br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
    fl = sorted({lam(q) for q in rows if F[lam(q)][top] == top})
    print(fn[:40], dict(n=n, HU=HU, bridges_hk=[r for r in br if h[r] == k], bridges_hk1=[r for r in br if h[r] == k + 1],
          bridges_high=[r for r in br if h[r] >= k + 2], full_landings=fl, full_landings_in_Rk2=[z for z in fl if z in R[k - 2]], cycle=sorted(V)))
