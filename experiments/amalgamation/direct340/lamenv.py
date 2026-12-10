# samples only: (1) E_x(y) >= lambda(x) for high y and x in Z landing; (2) envN violators at candidate cuts: is lambda(c) (line-free) / meet of lambda(m) <= w?
import sys, json, collections
sys.path.insert(0, '..'); import ks_probe as K; ss = K.ss
st = collections.Counter()
for f in sys.argv[1:]:
    Ms = json.load(open(f)); Ms = Ms if isinstance(Ms, list) else [Ms]
    for M in Ms:
        L = ss.Lat(M['sets']); F = M['F']; n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
        phi = F[bot]; Z = [y for y in range(n) if phi[y] == bot]
        def desc(x):
            z = top; s = []
            while z not in s: s.append(z); z = F[x][z]
            return s
        def lam(x): return next((z for z in desc(x) if h[z] <= 2), None)
        def E(x, y):
            z = top
            while le[y][z]:
                z2 = F[x][z]
                if z2 == z: break
                z = z2
            return z
        hi = [y for y in range(n) if h[y] > 2]
        for x in Z:
            if x == bot or lam(x) is None: continue
            for y in hi: st['E>=lam' if le[lam(x)][E(x, y)] else 'E<lam FAIL'] += 1
        cuts = [w for w in hi if w != top and le[phi[top]][w]]
        for w in cuts:
            for c in [a for a in Z if h[a] == 1 and le[a][w]]:
                ms = [m for m in Z if h[m] == 2 and le[c][m]]
                rs = ms or [c]
                lm = top
                for r in rs: lm = L.meet[lm][lam(r)]
                for y in hi:
                    if not le[y][w]: continue
                    e = top
                    for r in rs: e = L.meet[e][E(r, y)]
                    if le[L.meet[e][w]][c]:
                        st[('viol', 'linefree' if not ms else 'lines', 'lamMeet<=w' if le[lm][w] else 'lamMeet!<=w', 'lamMeet^w<=c' if le[L.meet[lm][w]][c] else 'lamMeet^w!<=c')] += 1
print(dict(st))
