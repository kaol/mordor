"""§34.3z³⁶⁵: brute-force check (written from the statements) of a model: HU_{k-1}; TA_j (no r in R_j with F(r,⊤)=⊤),
split into TL_j (r of height <= k-1) and TH_j (r of height >= k); TB_j (b⊤ ∉ R_j); and the exit-up cycle among
height-k rows q < λ_q (the surviving core after iterated sink removal)."""
import json, sys
import tight_probe as tp; ss = tp.ss
def check(sets, F, k, j):
    L = ss.Lat(sets); n = L.n; le = L.le; h = L.rank; top = L.top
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
    for _ in range(k + 1):
        D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
        R.append({w for w in range(n) if any(le[w][g] for g in gen)})
    high = [y for y in range(n) if h[y] >= k + 2]
    HU = all(not le[F[x][y]][x] for x in range(n) if h[x] <= k - 1 for y in high if le[x][y])
    full = [r for r in R[j] if F[r][top] == top]
    TL = not any(h[r] <= k - 1 for r in full); TH = not any(h[r] >= k for r in full)
    TB = B[top] not in R[j]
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
    return dict(n=n, H=L.height, HU=HU, TL=TL, TH=TH, TA=TL and TH, TB=TB, full=[(r, h[r]) for r in full],
                cycle=sorted(V), top_stage=min([i for i in range(len(R)) if top in R[i]] or [None]))
for fn in sys.argv[1:]:
    D = json.load(open(fn)); D = D if isinstance(D, list) else [D]
    for M in D:
        print(fn[:40], M.get('idx'), check(M['sets'], M['F'], M.get('k', 3), 1))
