# samples only: atoms c of Z under >= 2 lines m of Z, high y with phi(y) = c, landing-closed candidate cuts w >= y
import sys, json, collections
sys.path.insert(0, '..'); import ks_probe as K; ss = K.ss
st = collections.Counter()
Ms = json.load(open(sys.argv[1]))
for M in Ms:
    L = ss.Lat(M['sets']); F = M['F']; F = json.loads(F) if isinstance(F, str) else F
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Z = [y for y in range(n) if phi[y] == bot]
    def lam(x):
        z = top; s = []
        while z not in s and h[z] > 2: s.append(z); z = F[x][z]
        return z
    if any(h[lam(x)] > 2 for x in Z) or not all(not le[lam(m)][m] for m in Z if h[m] == 2): continue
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
    cuts = [w for w in hi if w != top and le[phi[top]][w] and closed(w)]
    for c, ms in rel.items():
        if len(ms) < 2 or ms == [c]: continue
        for y in hi:
            if phi[y] != c: continue
            for m in ms: st['c<=E_m(y)' if le[c][E(m, y)] else 'c!<=E_m(y)'] += 1
            e = top
            for m in ms: e = L.meet[e][E(m, y)]
            st[('meetE', 'h%d' % h[e], 'c<=' if le[c][e] else 'c!<=')] += 1
            for w in cuts:
                if le[y][w] and le[c][w]: st[('at closed cut: meetE^w', 'h%d' % h[L.meet[e][w]])] += 1
for k, v in sorted(st.items(), key=str): print(v, k)
