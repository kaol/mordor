import sys; import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../probes'))
from m415 import *
for f in sys.argv[1:]:
    d = load(f); M = Model(d); L = M.L; F = M.F
    J = M.Jv()
    nb = lambda x: ''.join(str(u) for u in range(L.full.bit_length()) if L.sets[x] >> u & 1)
    print('=====', f.split('/')[-1], 'n', L.n, 'H', L.h[L.top], 'S', M.S, 'J', J, nb(J), 'hJ', L.h[J], 'atoms', [(a, nb(a)) for a in L.atoms])
    print(' coatoms', [(x, nb(x)) for x in range(L.n) if L.h[x] == L.h[L.top]-1])
    print(' world: mono', M.mono(), 'HU0', M.hu0(), 'closed', M.closed(), 'OAF', M.oaf(), 'BJ', M.bj(), 'b(J)', M.b(J))
    for q in M.S:
        print('  row', q, nb(q), 'atoms', L.atoms_below(q), 'desc', [(w, nb(w), L.h[w]) for w in M.desc(q)])
    print(' edges', M.edges())
    for (p, c, t) in M.items():
        A = M.A(p, c); U = M.htop(t, A)
        print('  item', (p, c, t), 'A', A, nb(A), 'U', U, nb(U), 'h', L.h[U], 'U<=J', L.le[U][J], 'HO', M.ho_item(p, c, t), 'JOut', M.out(c, t, J), 'F(t,U)', nb(F[t][U]), 'F(t,J)', nb(F[t][J]))
    print(' HO fails', M.ho_fails(), 'JOut fails', M.jout_fails())
    print(' RowFloor fails', M.rowfloor_fails(), 'EdgeFloor fails', M.edgefloor_fails(), 'AdjFloor fails', M.edgefloor_fails(True), 'PHub fails', M.phub_fails())
    print(' F(bot,J)', nb(F[L.bot][J]))
    for y in range(L.n):
        if L.h[y] == 4 and L.le[y][J]:
            print('   y', y, nb(y), 'F(bot,y)', nb(F[L.bot][y]), 'common', M.common(y), 'floor rows', [c for c in M.S if M.floor(c, y)])
