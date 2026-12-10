# samples only: Lambda* = least w >= phi(top) closed under (atom c of Z below w => landings of c's relevant rows <= w)
import sys, json, collections
sys.path.insert(0, '..'); import ks_probe as K; ss = K.ss
st = collections.Counter()
for f in sys.argv[1:]:
    Ms = json.load(open(f)); Ms = Ms if isinstance(Ms, list) else [Ms]
    for M in Ms:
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
        w = phi[top]
        while True:
            w2 = w
            for c, rs in rel.items():
                if le[c][w2]:
                    for r in rs: w2 = L.join[w2][lam(r)]
            if w2 == w: break
            w = w2
        hi = [y for y in range(n) if h[y] > 2]
        def cut(w, kind):
            for c, rs in rel.items():
                if not le[c][w]: continue
                for y in hi:
                    if not le[y][w]: continue
                    e = top
                    for r in rs: e = L.meet[e][E(r, y) if kind == 'env' else F[r][y]]
                    if le[L.meet[e][w]][c]: return False
            return True
        cand = h[w] > 2 and w != top
        anycut = [x for x in hi if x != top and le[phi[top]][x]]
        st[(f.split('/')[-1][:14], 'L*cand' if cand else ('L*top' if w == top else 'L*low'),
            ('env', cut(w, 'env')) if cand else None, ('FT', cut(w, 'FT')) if cand else None,
            'envcut_exists' if any(cut(x, 'env') for x in anycut) else 'NO envcut')] += 1
for k, v in sorted(st.items(), key=str): print(v, k)
