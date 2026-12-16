"""§34.3z³⁶⁷: brute-force check written from the statements. Reports, for a model (sets, F, k): the heights j at which
HT-up fails (some x of height j with F(x,y) <= x at a high y >= x, h y >= k+2), the exit-up cycle core among height-k rows
q < λ_q, the atoms a above which the rows still carry a cycle (meet ≠ ⊥), and for bridge height hb in {k, k+1} whether a
cycle survives among rows with no bridge (F(⊥,r)=⊥, F(r,⊤)=⊤, h r = hb) below their landing."""
import json, sys
import tight_probe as tp; ss = tp.ss
for fn in sys.argv[1:]:
    M = json.load(open(fn)); M = M[0] if isinstance(M, list) else M
    F = M['F']; k = M.get('k', 3); L = ss.Lat(M['sets']); n = L.n; le = L.le; h = L.rank; top = L.top
    for x in range(n):
        for z in range(n):
            if le[x][z]:
                for y in range(n): assert le[F[x][y]][F[z][y]] and le[F[y][x]][F[y][z]]
    hufail = sorted({h[x] for x in range(n) for y in range(n) if h[y] >= k + 2 and le[x][y] and le[F[x][y]][x]})
    def lam(x):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[x][u]
    Xs = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in Xs if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in Xs}
    def core(V):
        V = set(V)
        while True:
            T = {c for c in V if any(e in V for e in E[c])}
            if T == V: return sorted(V)
            V = T
    above = {a: core([q for q in Xs if le[a][q]]) for a in range(n) if h[a] == 1}
    nb = {}
    for hb in (k, k + 1):
        br = [r for r in range(n) if h[r] == hb and F[0][r] == 0 and F[r][top] == top]
        nb[hb] = core([q for q in Xs if not any(le[r][lam(q)] for r in br)])
    print(fn.split('/')[-1][:44], dict(n=n, HT_up_fails_at_heights=hufail, cycle=core(Xs),
          cycle_above_atom={a: c for a, c in above.items() if c}, cycle_without_bridge_k=nb[k], cycle_without_bridge_k1=nb[k + 1]))
