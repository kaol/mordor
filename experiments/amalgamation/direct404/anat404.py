"""SAMPLES ONLY. For stored HU_1 models: u = F(⊥,⊤), whether u is flat, b(u) and F(⊥,b(u)) (b-route), flat y with
u ≤ a(y) (a-route), the column-u chain."""
import json, sys
for path in sys.argv[1:]:
    ms = json.load(open(path)); ms = ms if isinstance(ms, list) else [ms]
    for m in ms:
        sets = m['sets']; F = m['F']; n = len(sets)
        le = [[(sets[i] & sets[j]) == sets[i] for j in range(n)] for i in range(n)]
        h = [None] * n
        for i in sorted(range(n), key=lambda i: bin(sets[i]).count('1')):
            bl = [j for j in range(n) if le[j][i] and j != i]; h[i] = 0 if not bl else 1 + max(h[j] for j in bl)
        top = max(range(n), key=lambda i: h[i])
        HU1 = all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n) if h[B] >= 4 and le[s][B])
        def a(x):
            w = top
            while F[x][w] != w: w = F[x][w]
            return w
        def b(y):
            w = 0
            while F[w][y] != w: w = F[w][y]
            return w
        u = F[0][top]; flat = [y for y in range(n) if F[0][y] == 0]
        ch = [0]
        while F[ch[-1]][u] != ch[-1]: ch.append(F[ch[-1]][u])
        aw = [y for y in flat if le[u][a(y)]]
        print(path.split('/')[-1][:40], 'HU1', HU1, 'u', u, 'h', h[u], 'F(0,u)', F[0][u], '| b(u)', b(u), 'F(0,b u)', F[0][b(u)], 'chain', ch,
              '| a-route flat y:', aw[:4], '| u full', F[u][top] == top)

def witnesses(path, S=None):
    """SAMPLES ONLY: minimal flat y with u <= a(y), with heights and whether each is a row/line of the cycle core."""
    m = json.load(open(path)); m = m[0] if isinstance(m, list) else m
    sets = m['sets']; F = m['F']; n = len(sets)
    le = [[(sets[i] & sets[j]) == sets[i] for j in range(n)] for i in range(n)]
    h = [None] * n
    for i in sorted(range(n), key=lambda i: bin(sets[i]).count('1')):
        bl = [j for j in range(n) if le[j][i] and j != i]; h[i] = 0 if not bl else 1 + max(h[j] for j in bl)
    top = max(range(n), key=lambda i: h[i])
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    def lam(q):
        w = top
        for _ in range(n + 1):
            if h[w] <= 3: return w
            w = F[q][w]
    rows = [q for q in range(n) if h[q] == 2 and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    V = set(rows)
    while True:
        T = {c for c in V if any(e in V for e in E[c])}
        if T == V: break
        V = T
    lines = {lam(c) for c in V}
    u = F[0][top]; ws = [y for y in range(n) if F[0][y] == 0 and le[u][a(y)]]
    mins = [y for y in ws if not any(z != y and le[z][y] for z in ws)]
    return [(y, h[y], 'row' if y in V else 'line' if y in lines else 'atom' if h[y] == 1 else '-', a(y)) for y in mins], u, sorted(V)
if __name__ == '__main__' and 'W' in sys.argv[0:1]: pass
