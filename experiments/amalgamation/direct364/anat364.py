# §364 samples only (two banked models): anatomy of the TK_{k-1} violation that a k = 3 cycle under HU_2 forces (D1).
import json, sys
import tight_probe as tp; ss = tp.ss
for fn in sys.argv[1:]:
    M = json.load(open(fn)); k = M['k']
    L = ss.Lat(M['sets']); F = M['F']; n = L.n; le = L.le; h = L.rank; top = L.top; mt = L.meet; jn = L.join
    def a(x):
        v = top
        while F[x][v] != v: v = F[x][v]
        return v
    def b(y):
        v = 0
        while F[v][y] != v: v = F[v][y]
        return v
    A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
    R = [{0}]; how = [{0: 'bot'}]
    for _ in range(k + 1):
        D = R[-1]; nw = set(D); hw = dict(how[-1])
        for x in D:
            for w in range(n):
                if le[w][A[x]] and w not in nw: nw.add(w); hw[w] = f'a({x})'
        for y in range(n):
            if B[y] in D:
                for w in range(n):
                    if le[w][y] and w not in nw: nw.add(w); hw[w] = f'b^-1: y={y}, b y={B[y]}'
        R.append(nw); how.append(hw)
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
    core = sorted(V); m0 = top
    for c in core: m0 = mt[m0][c]
    print('==', fn.split('/')[-1], 'n', n, 'H', L.height, 'k', k)
    print(' cycle core', core, 'landings', {c: lam(c) for c in core}, 'meet', m0, 'h', h[m0])
    print(' edges', {c: [e for e in E[c] if e in V] for c in core})
    print(' edge meets', {(c, e): (mt[c][e], h[mt[c][e]]) for c in core for e in E[c] if e in V})
    viol = [(x, y) for x in R[k - 1] for y in range(n) if h[y] >= k + 2 and le[F[x][y]][x]]
    xs = sorted(set(x for x, y in viol))
    for x in xs:
        print(' TK violator x', x, 'h', h[x], 'stage', min(i for i in range(len(R)) if x in R[i]), 'entered', how[k - 1].get(x),
              'cols', [y for xx, y in viol if xx == x][:6], 'b(cols)', sorted(set(B[y] for xx, y in viol if xx == x)),
              'x>=meet', le[m0][x], 'x<=rows', [c for c in core if le[x][c]], 'x<=landings', [c for c in core if le[x][lam(c)]])
