# samples only: over stored W0 models, NSL, with a candidate cut: does phi(top) / Lambda / some cut work for envN?
import sys, json, collections
sys.path.insert(0, '..'); import ks_probe as K; ss = K.ss
st = collections.Counter(); bad = []
Ms = json.load(open(sys.argv[1]))
for M in Ms:
    L = ss.Lat(M['sets']); F = M['F']; F = json.loads(F) if isinstance(F, str) else F
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    colv, info = K.check(L, F, frozenset(['noCG', 'noPJ', 'noUnb']))
    phi = F[bot]; Z = [y for y in range(n) if phi[y] == bot]
    def lam(x):
        z = top; s = []
        while z not in s and h[z] > 2: s.append(z); z = F[x][z]
        return z
    if any(h[lam(x)] > 2 for x in Z): continue
    if not all(not le[lam(m)][m] for m in Z if h[m] == 2): continue      # NSL (+Tb lines)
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
    cuts = [w for w in hi if w != top and le[phi[top]][w]]
    if not cuts: continue
    Lam = phi[top]
    for x in Z:
        if x != bot: Lam = L.join[Lam][lam(x)]
    p = phi[top] in cuts and cut(phi[top]); l = Lam in cuts and cut(Lam)
    key = ('phi:' + ('cand' if phi[top] in cuts else 'low') + ('/ok' if p else ''), 'Lam:' + ('cand' if Lam in cuts else ('top' if Lam == top else 'low')) + ('/ok' if l else ''), 'some' if any(cut(w) for w in cuts) else 'NONE')
    st[key] += 1
    if not p and not l: bad.append(M)
for k, v in sorted(st.items(), key=str): print(v, k)
json.dump(bad, open('pool_neither.json', 'w')); print('neither', len(bad))
