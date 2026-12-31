"""SAMPLES ONLY: anatomy of witnesses on one stored model."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief420/probes')
from lib420 import M
L = M(json.load(open(sys.argv[1])))
n, le, h, F, bot, top = L.n, L.le, L.h, L.F, L.bot, L.top
flat = [y for y in range(n) if L.flat(y)]
print('S', L.S, 'rows', L.rows())
print('lam', {q: L.lam(q) for q in L.S})
print('flat', [(y, h[y]) for y in flat])
print('a(flat)', [(y, L.a(y), h[L.a(y)]) for y in flat if h[L.a(y)] >= 4])
print('u=F(bot,top)', F[bot][top], h[F[bot][top]])
for (p, c) in L.internal_edges():
    lp, lc = L.lam(p), L.lam(c); j = L.join(lp, lc); m = L.meet(p, c)
    Tm = L.hingeTop(m, lp, lc); Tb = L.hingeTop(bot, lp, lc)
    W = [y for y in flat if le[m][y] and le[j][L.a(y)]]
    Wmin = [y for y in W if not any(le[z][y] and z != y for z in W)]
    print(f'edge {p}->{c} m={m}(h{h[m]},flat={L.flat(m)}) j={j}(h{h[j]}) Tm={Tm}(h{h[Tm]}) Tb={Tb}(h{h[Tb]}) '
          f'F(m,Tm)={F[m][Tm]}(h{h[F[m][Tm]]}) F(bot,Tm)={F[bot][Tm]} a(m)={L.a(m)} Wmin={[(y,h[y],L.a(y),le[y][Tm]) for y in Wmin]}')
