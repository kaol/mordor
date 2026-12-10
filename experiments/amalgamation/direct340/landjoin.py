# samples only: Lambda = phi(top) v join of landings of low Z rows; is it a high non-top element?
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
        J = phi[top]; Ja = phi[top]
        for x in Z:
            if x != bot: J = L.join[J][lam(x)]
            if x != bot and h[x] == 1 and not any(le[x][m] and h[m] == 2 for m in Z): Ja = L.join[Ja][lam(x)]
        st[('all', 'top' if J == top else f'h{h[J]}', 'linefree', 'top' if Ja == top else f'h{h[Ja]}')] += 1
print(dict(st))
# (2) is Lambda an atom cut of envN / of F / of F^T ?
st2 = collections.Counter()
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
        J = phi[top]
        for x in Z:
            if x != bot: J = L.join[J][lam(x)]
        if J == top or h[J] <= 2: st2['Lambda not a candidate cut'] += 1; continue
        hi = [y for y in range(n) if h[y] > 2]
        def cut(kind):
            for c in [a for a in Z if h[a] == 1 and le[a][J]]:
                rs = [m for m in Z if h[m] == 2 and le[c][m]] or [c]
                for y in hi:
                    if not le[y][J]: continue
                    e = top
                    for r in rs: e = L.meet[e][E(r, y) if kind == 'env' else F[r][y]]
                    if kind == 'F': e = F[c][y]
                    if le[L.meet[e][J]][c]: return False
            return True
        st2[tuple((k, cut(k)) for k in ('env', 'FT', 'F'))] += 1
print(dict(st2))
