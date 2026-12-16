"""§34.3z³⁶⁶ samples only: in a cycle model under HU_{k-1}, how do the full rows r of R_{k-2} (F(r,⊤)=⊤) sit
relative to the cycle rows c and their landings λ_c, and how does r enter R_{k-2}?"""
import json, sys
import tight_probe as tp; ss = tp.ss
for fn in sys.argv[1:]:
    M = json.load(open(fn)); M = M[0] if isinstance(M, list) else M
    F = M['F']; k = M.get('k', 3); L = ss.Lat(M['sets']); n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join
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
    full = [r for r in R[k - 2] if F[r][top] == top and h[r] >= k]
    gens1 = {y for y in range(n) if B[y] in R[k - 3]} if k >= 3 else set()
    print(fn[:30], 'cycle', sorted(V), 'lams', sorted({lam(c) for c in V}))
    print('  minimal high full rows', [r for r in full if not any(le[s][r] and s != r for s in full)])
    for r in [r for r in full if not any(le[s][r] and s != r for s in full)]:
        print('   r', r, 'h', h[r], 'b(r)', B[r], 'in b^-1(R_{k-3})', r in gens1,
              'below r: cycle', [c for c in V if le[c][r]], 'lams', sorted({lam(c) for c in V if le[lam(c)][r]}),
              'F(c,r)=r for cycle c below', [c for c in V if le[c][r] and F[c][r] == r],
              'meet with cycle rows', sorted({L.meet[r][c] for c in V}))
    # is every cycle row's join with something full? the join of the cycle
    J = 0
    for c in V: J = jn[J][c]
    print('  join of cycle rows', J, 'h', h[J], 'F(J,⊤)', F[J][top], 'J in R_{k-2}', J in R[k - 2], 'J in R_{k-1}', J in R[k - 1])
