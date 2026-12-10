# samples: global canonical roundings G >= F that make the rows of R_{k-1} G-diagonal; does G's level-k world hold, and does G-goodness transfer?
from lib import *
import collections
C = collections.Counter()
def mk(c, var):
    k = c.k; n = c.n; base = [r for r in c.R[k - 1] if (var[1] == 'all' or c.h[r] == k - 1)]
    rho = []
    for x in range(n):
        v = 0
        for r in base:
            if c.le[r][x]: v = c.jn[v][r]
        rho.append(v)
    if var[0] == 'V1': return [[c.jn[c.F[x][y]][rho[x]] for y in range(n)] for x in range(n)]
    return [[c.jn[c.F[x][y]][c.mt[rho[x]][y]] for y in range(n)] for x in range(n)]
for M in load():
    c = Ctx(M)
    if not c.world(): continue
    k = c.k
    for var in (('V1', 'all'), ('V1', 'on'), ('V2', 'all'), ('V2', 'on')):
        G = mk(c, var); g = Ctx(M, F=G)
        T1 = c.top not in g.R[k + 1] and all(c.h[z] <= k + 1 for z in g.R[k + 1])
        Gg = g.goods()
        T3 = all(x in c.R[k] and c.h[x] == k and c.good(x) for x in Gg)
        C[(var, 'T1' if T1 else '-T1', 'T3' if T3 else '-T3', 'Ggood' if Gg else 'noGgood')] += 1
for kk, v in sorted(C.items(), key=str): print(v, kk)
