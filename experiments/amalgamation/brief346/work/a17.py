# samples only: lower-cut restriction F_w = F meet w on [bot, w] (route C's restriction): stage alignment and world inheritance at level k
from lib import *
import collections
C = collections.Counter()
for M in load():
    c = Ctx(M)
    if not (c.world() and c.diagfree()): continue
    k = c.k; h = c.h; n = c.n
    any_inherit = False; all_sub = True; any_sup_fail = False
    for w in range(n):
        if w == c.top or h[w] < k + 2: continue
        dom = [x for x in range(n) if c.le[x][w]]
        Fw = [[c.mt[c.F[x][y]][w] if (c.le[x][w] and c.le[y][w]) else 0 for y in range(n)] for x in range(n)]
        # a_w, b_w on dom by Kleene from w / bot
        def aw(x):
            v = w
            for _ in range(c.H + 2): v = Fw[x][v]
            return v
        def bw(y):
            v = 0
            for _ in range(c.H + 2): v = Fw[v][y]
            return v
        A = {x: aw(x) for x in dom}; B = {y: bw(y) for y in dom}
        R = [{0}]
        for _ in range(k + 1):
            D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in dom if B[y] in D}
            R.append({z for z in dom if any(c.le[z][g] for g in gen)})
        sub = all(R[j] <= c.R[j] for j in range(k + 2))
        all_sub &= sub
        sup = all((c.R[j] & set(dom)) <= R[j] for j in range(k + 2))
        if not sup: any_sup_fail = True
        Wk = w not in R[k + 1] and all(h[z] <= k + 1 for z in R[k + 1]) and any(h[z] > k for z in R[k])
        any_inherit |= Wk
        C[('per w', 'Rw<=R' if sub else 'Rw!<=R', 'R&w<=Rw' if sup else 'R&w!<=Rw', 'Wk' if Wk else '-Wk')] += 1
    C[('model: some proper lower cut inherits W(k)', any_inherit)] += 1
for kk, v in sorted(C.items(), key=str): print(v, kk)
