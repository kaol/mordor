"""brief415 up.py: rungs above BJ on a stored model (m415 lattice): JoinPost0 (J <= F(F(bot,J),J)), JFlat_tr
(F(bot,p) = bot, p = F(bot,J)), FlatCross (every column-J chain point not above J has F(bot,.) = bot), JBridge (a y with
F(bot,y) = bot and J <= F(y,J)), stages R_0..R_3 (R_{k+1} = down(R_k u a(R_k) u b^-1(R_k)), a = gfp of a row, b = lfp
of a column), J in R_2, HU_1 (HT at every atom at every high B above it)."""
import sys; import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../probes'))
from m415 import *
for f in sys.argv[1:]:
    M = Model(load(f)); L = M.L; F = M.F; J = M.Jv(); n = L.n; bot = L.bot
    def gfp_row(x):
        w = L.top
        while F[x][w] != w: w = F[x][w]
        return w
    def lfp_col(y):
        w = bot
        while F[w][y] != w: w = F[w][y]
        return w
    a = [gfp_row(x) for x in range(n)]; b = [lfp_col(y) for y in range(n)]
    R = [{bot}]
    for k in range(3):
        gen = R[-1] | {a[x] for x in R[-1]} | {y for y in range(n) if b[y] in R[-1]}
        R.append({z for z in range(n) if any(L.le[z][g] for g in gen)})
    p = F[bot][J]
    chain = [bot]
    while F[chain[-1]][J] != chain[-1]: chain.append(F[chain[-1]][J])
    hu1 = all(not L.le[F[t][B]][t] for t in L.atoms for B in range(n) if L.h[B] >= 4 and L.le[t][B])
    print(f.split('/')[-1], 'J', J, 'p=F(bot,J)', p, 'JoinPost0', L.le[J][F[p][J]], 'JFlat_tr', F[bot][p] == bot,
          'FlatCross', all(F[bot][w] == bot for w in chain if not L.le[J][w]), 'chain', chain,
          'JBridge', [y for y in range(n) if F[bot][y] == bot and L.le[J][F[y][J]]], 'J in R_2', J in R[2], 'J in R_3', J in R[3],
          'top in R_3', L.top in R[3], 'ChainCross_2', all(w in R[2] or L.le[J][w] for w in chain), 'chain in R_2', [w in R[2] for w in chain], '|R_k|', [len(r) for r in R], 'HU1', hu1)
