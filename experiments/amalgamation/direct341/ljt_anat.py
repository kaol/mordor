import sys, json, glob
sys.path.insert(0, '..'); import ks_probe as K; ss = K.ss
for f in sorted(glob.glob('ks_LJt*.json')):
    for M in json.load(open(f)):
        M.setdefault("lattice", "?")
        L = ss.Lat(M['sets']); F = M['F']; n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
        phi = F[bot]; Z = [y for y in range(n) if phi[y] == bot]
        def lam(x):
            z = top; s = []
            while z not in s and h[z] > 2: s.append(z); z = F[x][z]
            return z
        def E(x, y):
            z = top
            while le[y][z]:
                z2 = F[x][z]
                if z2 == z: break
                z = z2
            return z
        rel = {c: ([m for m in Z if h[m] == 2 and le[c][m]] or [c]) for c in Z if h[c] == 1}
        hi = [y for y in range(n) if h[y] > 2]
        def viols(w):
            out = []
            for c, rs in rel.items():
                if not le[c][w]: continue
                for y in hi:
                    if not le[y][w]: continue
                    e = top
                    for r in rs: e = L.meet[e][E(r, y)]
                    if le[L.meet[e][w]][c]: out.append((c, y)); break
            return out
        cuts = [w for w in hi if w != top and le[phi[top]][w]]
        print('lattice', M['lattice'], 'phi(top)', phi[top], 'h', h[phi[top]], 'atoms of Z', {c: (rs, [lam(r) for r in rs]) for c, rs in rel.items()})
        for w in cuts:
            below = [c for c in rel if le[c][w]]
            print('  w', w, 'h', h[w], 'atoms below', below, 'rel landings <= w', {c: all(le[lam(r)][w] for r in rel[c]) for c in below}, 'viol', viols(w))
