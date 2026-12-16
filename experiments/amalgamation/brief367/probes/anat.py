"""brief367 bank anatomy (no search): for each stored k = 3 cycle model, print the cycle core, its simple /
chordless cycles, meets, depths, landings, bridges, stage data.  Usage: python3 anat.py FILE..."""
import sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief367/probes')
from bf import load

for fn in sys.argv[1:]:
    m = load(fn); k = m.k; h = m.h; n = m.n; F = m.F; top = m.top; le = m.le
    print('==', fn.split('/')[-1], 'n', n, 'H', m.L.height, 'k', k, 'HU1', m.HU(1), 'HU2', m.HU(2), 'HU3', m.HU(3))
    print('  core', m.core, 'top in R', [j for j in range(len(m.R)) if top in m.R[j]][:1])
    if not m.core: continue
    cys = m.simple_cycles()
    cl = [c for c in cys if m.chordless(c)]
    print('  simple cycles', len(cys), 'chordless', len(cl), 'lengths', sorted({len(c) for c in cl}))
    for c in cl[:4]:
        mt = m.meet(c)
        print('   cyc', c, 'lam', [m.lam[x] for x in c], 'meet', mt, 'h', h[mt], 'edge meets', [m.L.meet[c[i]][c[(i+1) % len(c)]] for i in range(len(c))],
              'hts', [h[m.L.meet[c[i]][c[(i+1) % len(c)]]] for i in range(len(c))])
        print('     prev high', [m.prev_high(x) for x in c], 'F(c,top)', [F[x][top] for x in c], 'a(c)', [m.A[x] for x in c], 'b(c)', [m.B[x] for x in c])
    br = m.bridges()
    print('  bridges', [(r, h[r]) for r in br if h[r] >= k], 'below core landings', [r for r in br if h[r] == k and any(le[r][m.lam[c]] for c in m.core)])
    for r in [r for r in br if h[r] == k]:
        cs = [c for c in m.core if le[r][m.lam[c]]]
        print('   bridge', r, 'b', m.B[r], 'lines', [m.lam[c] for c in cs], 'rows', cs, 'F(c,r)', [F[c][r] for c in cs], 'F(r,lam)', [F[r][m.lam[c]] for c in cs],
              'F(r,r)', F[r][r], 'in R1', r in m.R[1], 'a(bot)', m.A[0])
    J = m.join(m.core); Jl = m.join([m.lam[c] for c in m.core])
    print('  join rows', J, h[J], 'join lams', Jl, h[Jl], 'F(J,top)', F[J][top], 'F(bot,top)', F[0][top], 'a(bot)', m.A[0], h[m.A[0]])
    print('  R1', sorted(m.R[1]), '\n  R2 hts', sorted({h[x] for x in m.R[2]}))
