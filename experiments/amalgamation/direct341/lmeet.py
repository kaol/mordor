# samples only: for atoms c of Z under >= 2 lines of Z, is meet of the lines' landings <= c ?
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
        for c in Z:
            if h[c] != 1: continue
            ms = [m for m in Z if h[m] == 2 and le[c][m]]
            if len(ms) < 2: continue
            mt = top
            for m in ms: mt = L.meet[mt][lam(m)]
            st[('meet<=c' if le[mt][c] else 'meet!<=c', 'meet=bot' if mt == bot else '', 'c<=meet' if le[c][mt] else '')] += 1
print(dict(st))
