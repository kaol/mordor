"""§34.3z³⁶⁶ samples only: per cycle model, which landings are full (F(ℓ,⊤)=⊤), which are bridges (also F(⊥,ℓ)=⊥),
and for each cycle edge c→e whether λ_c is full."""
import json, sys
import tight_probe as tp; ss = tp.ss
for fn in sys.argv[1:]:
    M = json.load(open(fn)); M = M[0] if isinstance(M, list) else M
    F = M['F']; k = M.get('k', 3); L = ss.Lat(M['sets']); n = L.n; le = L.le; h = L.rank; top = L.top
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
    full = lambda z: F[z][top] == top; br = lambda z: full(z) and F[0][z] == 0
    lams = sorted({lam(c) for c in V}); alll = sorted({lam(q) for q in rows})
    bridges = [r for r in range(n) if h[r] >= k and br(r)]
    print(fn[:34], 'cyc lams', [(l, 'F' if full(l) else '-', 'B' if br(l) else '-') for l in lams])
    print('   other landings', [(l, 'F' if full(l) else '-') for l in alll if l not in lams], 'bridges', bridges)
    print('   F(c,⊤) for cycle c', sorted({F[c][top] for c in V}), 'heights', sorted({h[F[c][top]] for c in V}))
