"""brief415 bf.py: bi-fixed world and stage data on a stored model: a(bot) (gfp of row bot), b(top) (lfp of column top),
R_1, R_2 heights, which generators put J / top into R_2 (x in R_1 with J <= x, flat x with J <= a(x), y >= J with b(y) in R_1)."""
import sys; import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../probes'))
from m415 import *
for f in sys.argv[1:]:
    M = Model(load(f)); L = M.L; F = M.F; J = M.Jv(); n = L.n; bot = L.bot; top = L.top
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    def b(y):
        w = bot
        while F[w][y] != w: w = F[w][y]
        return w
    R0 = {bot}
    g1 = R0 | {a(bot)} | {y for y in range(n) if b(y) == bot}
    R1 = {z for z in range(n) if any(L.le[z][g] for g in g1)}
    g2a = {a(x) for x in R1}; g2b = {y for y in range(n) if b(y) in R1}
    R2 = {z for z in range(n) if any(L.le[z][g] for g in R1 | g2a | g2b)}
    print(f.split('/')[-1], 'a(bot)', a(bot), 'b(top)', b(top), 'top', top, 'bi-fixed', a(bot) == bot and b(top) == top,
          'max h R1', max(L.h[z] for z in R1), 'max h R2', max(L.h[z] for z in R2),
          'J via a(R1)', [x for x in R1 if L.le[J][a(x)]][:6], 'J via b^-1(R1)', [y for y in g2b if L.le[J][y]][:6])
