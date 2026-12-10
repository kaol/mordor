import sys, json, glob
sys.path.insert(0, '..'); import ks_probe as K; ss = K.ss
for f in sys.argv[1:]:
  for M in json.load(open(f)):
    L = ss.Lat(M['sets']); F = M['F']; n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Z = [y for y in range(n) if phi[y] == bot]
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lam(x): return next(z for z in desc(x) if h[z] <= 2)
    def E(x, y):
        z = top
        while le[y][z]:
            z2 = F[x][z]
            if z2 == z: break
            z = z2
        return z
    hi = [y for y in range(n) if h[y] > 2]
    rel = {c: ([m for m in Z if h[m] == 2 and le[c][m]] or [c]) for c in Z if h[c] == 1}
    closed = lambda w: all(le[lam(r)][w] for c, rs in rel.items() if le[c][w] for r in rs)
    for w in [w for w in hi if w != top and le[phi[top]][w] and closed(w)]:
        for c, ms in rel.items():
            if not le[c][w]: continue
            for y in hi:
                if not le[y][w]: continue
                ft = top
                for m in ms: ft = L.meet[ft][F[m][y]]
                if le[L.meet[ft][w]][c]:
                    e = top
                    for m in ms: e = L.meet[e][E(m, y)]
                    print(M['lattice'], 'w', w, 'c', c, 'y', y, 'h(y)', h[y], 'phi(y)', phi[y], 'lines', ms,
                          [(m, 'F', F[m][y], 'Fw', L.meet[F[m][y]][w], 'E', E(m, y), 'Ew', L.meet[E(m, y)][w], 'lam', lam(m), 'desc', desc(m)) for m in ms],
                          'meetE^w', L.meet[e][w], 'h', h[L.meet[e][w]])
                    break
