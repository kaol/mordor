"""brief370 anatomy (bank models only, no search): for each chordless cycle, the meet t, the gap k - h t, the edge
meets, second-order meets, which elements of [t, ⊤] with h <= k-1 fail HT-up (and at which columns), and for each row
c the last high descent point D_c and the values F(x, D_c) for x in {t} ∪ edge meets below c."""
import sys
from bf370 import load
for fn in sys.argv[1:]:
    for M in load(fn):
        k = M.k; n = M.n; h = M.h; le = M.le; F = M.F
        C = M.core(M.nodes())
        print('==', fn.split('/')[-1], 'k', k, 'core', C)
        for cyc in M.simple_cycles(C):
            m = len(cyc); t = M.meet_of(cyc)
            em = [M.meet[cyc[i]][cyc[(i + 1) % m]] for i in range(m)]
            em2 = [M.meet[em[i]][em[(i + 1) % m]] for i in range(m)]
            fails = [(x, h[x], [y for y in range(n) if h[y] >= k + 2 and le[x][y] and le[F[x][y]][x]])
                     for x in range(n) if le[t][x] and h[x] <= k - 1 and not M.ht_up(x)]
            fails_any = sorted(x for x in range(n) if h[x] <= k - 1 and not M.ht_up(x))
            print(' cycle', cyc, 'lam', [M.lam(c) for c in cyc], 'meet', t, 'gap', k - h[t])
            print('   edge meets', em, [h[e] for e in em], ' 2nd-order', em2, [h[e] for e in em2])
            print('   HT-up fails in [t,T] at h<=k-1:', fails, '| anywhere:', fails_any, [h[x] for x in fails_any])
            for c in cyc:
                d = M.desc(c); i = next(j for j, z in enumerate(d) if h[z] <= k + 1); D = d[i - 1]
                lows = sorted({x for x in [t] + em if le[x][c]})
                print('   row', c, 'D', D, 'h', h[D], 'lam', M.lam(c), ' F(x,D) for x in', lows, '->',
                      [(F[x][D], h[F[x][D]]) for x in lows], ' F(⊥,D)=', F[M.bot][D])
