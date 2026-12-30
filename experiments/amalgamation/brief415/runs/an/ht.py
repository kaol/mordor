import sys; import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../probes'))
from m415 import *
for f in sys.argv[1:]:
    M = Model(load(f)); L = M.L; F = M.F; J = M.Jv()
    nb = lambda x: ''.join(str(u) for u in range(L.full.bit_length()) if L.sets[x] >> u & 1)
    eatoms = sorted({t for (p, c, t) in M.items()})
    print('==', f.split('/')[-1], 'J', nb(J), 'b(J)', nb(M.b(J)), 'edge atoms', eatoms)
    for t in L.atoms:
        fails = [B for B in range(L.n) if L.h[B] >= 4 and L.le[t][B] and L.le[F[t][B]][t]]
        print('  HT-up fails at atom', t, nb(t), ':', [(nb(B), 'B<=J' if L.le[B][J] else '') for B in fails][:30])
    print('  HT at bot fails:', [nb(B) for B in range(L.n) if L.h[B] >= 4 and F[L.bot][B] == L.bot])
    x = M.b(J); print('  chain:', end=' ')
    w = L.bot
    for _ in range(8):
        print(nb(w), end=' -> '); w2 = F[w][J]
        if w2 == w: break
        w = w2
    print()
    for t in L.atoms: print('   F(t,J) for t', nb(t), '=', nb(F[t][J]), ' F(t,b)=', nb(F[t][x]))
