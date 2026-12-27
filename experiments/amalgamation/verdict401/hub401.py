"""§34.3z⁴⁰¹ hub401.py (worker brute force): for each model, the cycle set (greatest successor-closed set of height-2 rows),
each internal edge's join, whether it lies in R_2, and which x in R_1 put it there by the a-route (join <= a x), with the
hub u = F(⊥,⊤), a(u), F(⊥,u), and the lines' flatness. usage: python3 hub401.py FILE.json ..."""
import json, sys
for fn in sys.argv[1:]:
    m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m; S = m['sets']; F = m['F']; n = len(S); k = 2
    le = [[(S[x] & S[y]) == S[x] for y in range(n)] for x in range(n)]
    h = [0] * n
    for x in sorted(range(n), key=lambda x: bin(S[x]).count('1')): h[x] = max([h[y] + 1 for y in range(n) if y != x and le[y][x]] or [0])
    top = next(x for x in range(n) if all(le[y][x] for y in range(n)))
    join = lambda x, y: min((z for z in range(n) if le[x][z] and le[y][z]), key=lambda z: h[z])
    def a(x):
        u = top
        while F[x][u] != u: u = F[x][u]
        return u
    def b(y):
        u = 0
        while F[u][y] != u: u = F[u][y]
        return u
    R = [{w for w in range(n) if le[w][0]}]
    for _ in range(3):
        D = R[-1]; g = D | {a(x) for x in D} | {y for y in range(n) if b(y) in D}; R.append({w for w in range(n) if any(le[w][z] for z in g)})
    def lam(q):
        d = top
        for _ in range(n + 2):
            if h[d] <= k + 1: return d
            d = F[q][d]
        return None
    rows = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    V = set(rows)
    while True:
        T = {c for c in V if any(e in V for e in E[c])}
        if T == V: break
        V = T
    u = F[0][top]
    out = []
    for c in sorted(V):
        for e in E[c]:
            if e not in V: continue
            j = join(lam(c), lam(e))
            out.append((c, e, j, j in R[2], [x for x in sorted(R[1]) if le[j][a(x)]], F[0][lam(c)] == 0))
    print(fn.split('/')[-1], f'top in R2={top in R[2]} u={u} u in R1={u in R[1]} F(bot,u)={F[0][u]} a(u)={a(u)} cycle set={sorted(V)}')
    print('   edges (c, e, join, join in R2, a-witnesses in R1, line flat):', out)
    print('   hub route: every internal join <= a(u):', all(le[j][a(u)] for _, _, j, _, _, _ in out), ' some:', any(le[j][a(u)] for _, _, j, _, _, _ in out))
