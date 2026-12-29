import sys
from lm412 import *
from an412 import desc
for f in sys.argv[1:]:
    d = load(f)
    if 'F' not in d or not d.get('S'): continue
    M = Mod(d); Lt = M.L
    if not (M.cycle_ok() and M.HU0() and M.HO()): continue
    J = M.J()
    if J == Lt.top: continue
    print(f.split('/')[-1], 'J', J, 'h', Lt.h[J])
    D = {q: desc(M, q) for q in M.S}
    for q in M.S: print('   desc', q, D[q], 'heights', [Lt.h[w] for w in D[q]], 'F(q,J)', M.F[q][J], 'F(q,J)<=J', Lt.le[M.F[q][J]][J])
    for (p, c, t, U) in M.items():
        A = Lt.JN[M.lam(p)][M.lam(c)]
        dp = [w for w in D[p][:-1] if Lt.le[A][w] and Lt.le[w][J]]
        dc = [w for w in D[c][:-1] if Lt.le[A][w] and Lt.le[w][J]]
        Tp = [T for T in range(M.n) if Lt.le[A][T] and Lt.le[T][J] and M.prefixed(p, T)]
        Tc = [T for T in range(M.n) if Lt.le[A][T] and Lt.le[T][J] and M.prefixed(c, T)]
        print('   item', p, c, t, 'A', A, 'U', U, 'descpts_p in [A,J]', dp, 'descpts_c', dc, 'Fp-pre', Tp, 'Fc-pre', Tc)
