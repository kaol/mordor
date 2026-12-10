# samples only: landing-closed candidate cuts (atom c of Z below w => landings of c's relevant rows <= w)
import sys, json, collections
sys.path.insert(0, '..'); import ks_probe as K; ss = K.ss
st = collections.Counter()
for f in sys.argv[1:]:
    Ms = json.load(open(f)); Ms = Ms if isinstance(Ms, list) else [Ms]
    for M in Ms:
        L = ss.Lat(M['sets']); F = M['F']; F = json.loads(F) if isinstance(F, str) else F
        n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
        phi = F[bot]; Z = [y for y in range(n) if phi[y] == bot]
        def lam(x):
            z = top; s = []
            while z not in s and h[z] > 2: s.append(z); z = F[x][z]
            return z
        if any(h[lam(x)] > 2 for x in Z) or not all(not le[lam(m)][m] for m in Z if h[m] == 2): continue
        colv, _ = K.check(L, F, frozenset(['noCG']))
        world = 'RN4world' if (colv['EC4m'] or colv['LJt'] or colv['LJm'] or colv['LJ'] or colv['EC4']) else 'other'
        def E(x, y):
            z = top
            while le[y][z]:
                z2 = F[x][z]
                if z2 == z: break
                z = z2
            return z
        rel = {c: ([m for m in Z if h[m] == 2 and le[c][m]] or [c]) for c in Z if h[c] == 1}
        hi = [y for y in range(n) if h[y] > 2]
        def cut(w):
            for c, rs in rel.items():
                if not le[c][w]: continue
                for y in hi:
                    if not le[y][w]: continue
                    e = top
                    for r in rs: e = L.meet[e][E(r, y)]
                    if le[L.meet[e][w]][c]: return False
            return True
        closed = lambda w: all(le[lam(r)][w] for c, rs in rel.items() if le[c][w] for r in rs)
        cuts = [w for w in hi if w != top and le[phi[top]][w]]
        if not cuts: continue
        cl = [w for w in cuts if closed(w)]
        st[(world, 'closed cut exists' if cl else 'NO closed cut', 'LC1 ok' if all(cut(w) for w in cl) else 'LC1 FAIL')] += 1
for k, v in sorted(st.items(), key=str): print(v, k)
