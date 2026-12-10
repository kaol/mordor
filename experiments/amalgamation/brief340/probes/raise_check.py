# brief run 35 (samples only): RaiseLift sanity.  For each stored W0 model F build three RAISES G (same row bot, rows
# outside Z = top, every nonzero row of Z raised):
#   T : F^T   atom rows with a line of Z above := meet of those line rows; other Z rows unchanged
#   N : N(F)  line rows and line-free atom rows := descent envelopes (high columns); atoms with lines := meet of line envelopes
#   J : every nonzero Z row := J(y) = join_{x in Z} F(x, y)          (only when J lands)
# Check: G monotone; G in W0 + n1 (bank.M.w0); every mu-fixed atom of G is mu-fixed in F (RaiseLift, specific element).
import sys, collections
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else '.')
from cutlib import C, load_pool, M
st = collections.Counter()
for idx, (x, m) in enumerate(load_pool()):
    s = C(m); n, le, h, bot, top, F, meet, join = s.n, s.le, s.h, s.bot, s.top, s.F, s.meet, s.join
    Zs = s.Zs; fxF = set(q for q in m.atoms if m.fixed(q))
    def env(z, y):
        d = m.desc(z); best = top
        for j in range(len(d)):
            if le[y][d[j]]: best = meet[best][F[z][d[j]]]
        return best
    Gs = {}
    GT = [[top] * n for _ in range(n)]; GN = [[top] * n for _ in range(n)]; GJ = [[top] * n for _ in range(n)]
    Jrow = [bot] * n
    for y in range(n):
        for z in m.Z: Jrow[y] = join[Jrow[y]][F[z][y]]
    for z in m.Z:
        lines = [l for l in m.M2 if le[z][l]] if h[z] == 1 else []
        for y in range(n):
            if z == bot: GT[z][y] = GN[z][y] = GJ[z][y] = F[bot][y]; continue
            if lines:
                v = top; vn = top
                for l in lines: v = meet[v][F[l][y]]; vn = meet[vn][env(l, y) if h[y] > 2 else F[l][y]]
                GT[z][y] = v; GN[z][y] = vn
            else:
                GT[z][y] = F[z][y]; GN[z][y] = env(z, y) if h[y] > 2 else F[z][y]
            GJ[z][y] = Jrow[y]
    Gs = dict(T=GT, N=GN, J=GJ)
    for k, G in Gs.items():
        mono = all(le[G[a][y]][G[b][y]] for a in range(n) for b in range(n) if le[a][b] for y in range(n)) and \
               all(le[G[a][y]][G[a][y2]] for a in range(n) for y in range(n) for y2 in range(n) if le[y][y2])
        if not mono: st[k + ' not monotone'] += 1; continue
        mg = M(x['sets'], G)
        if not mg.w0:
            st[k + ' not W0'] += 1; continue
        st[k + ' W0'] += 1
        for q in mg.atoms:
            if mg.fixed(q): st[k + ' fixedG lifts ' + str(q in fxF)] += 1
print(dict(sorted(st.items())))
