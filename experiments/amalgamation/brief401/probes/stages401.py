#!/usr/bin/env python3
"""brief401 stages401.py: brute-force stages R_0..R_4 of a model (frontier §1): R_0 = {bot}, R_{k+1} = down-closure of
R_k u a(R_k) u b^{-1}(R_k), a(x) = gfp of F(x,.), b(y) = lfp of F(.,y); prints each stage, top membership, tightness
(every z in R_k has h z <= k), and the world clauses W(2): top not in R_3, R_3 tight, R_2 not tight.
usage: stages401.py model.json [...]"""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief401/probes')
from lat401 import analyse
for fn in sys.argv[1:]:
    r = analyse(json.load(open(fn))); n, le, h, F = r['n'], r['le'], r['h'], r['F']; top = r['top']; bot = 0
    def gfp(x):
        y = top
        while F[x][y] != y: y = F[x][y]
        return y
    def lfp(y):
        x = bot
        while F[x][y] != x: x = F[x][y]
        return x
    a = [gfp(x) for x in range(n)]; b = [lfp(y) for y in range(n)]
    R = [{bot}]
    for k in range(5):
        gen = set(R[-1]) | {a[x] for x in R[-1]} | {y for y in range(n) if b[y] in R[-1]}
        R.append({z for z in range(n) if any(le[z][g] for g in gen)})
    print(f'== {fn}: a(bot)={a[bot]} b(top)={b[top]}')
    for k, Rk in enumerate(R):
        print(f'   R_{k}: size {len(Rk)} top in: {top in Rk} tight: {all(h[z] <= k for z in Rk)} max h {max(h[z] for z in Rk)}')
    for j in (1, 2):
        bad = [(x, y) for x in R[j] for y in range(n) if h[y] >= 4 and le[F[x][y]][x]]
        print(f'   TK_{j} (HT on R_{j} at every high column): {"holds" if not bad else "fails at " + str(bad[:6])}')
    hu1 = [(x, y) for x in range(n) if h[x] <= 1 for y in range(n) if h[y] >= 4 and le[x][y] and le[F[x][y]][x]]
    print(f'   HU_1: {"holds" if not hu1 else "fails at " + str(hu1[:6])};  bridges (F(bot,r)=bot, F(r,top)=top): '
          f'{[x for x in range(n) if F[bot][x] == bot and F[x][top] == top]}')
    print(f'   W(2): top not in R_3 = {top not in R[3]}, R_3 tight = {all(h[z] <= 3 for z in R[3])}, R_2 not tight = {not all(h[z] <= 2 for z in R[2])}')
