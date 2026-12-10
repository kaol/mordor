from lib import *
import collections
C = collections.Counter()
for M in load():
    c = Ctx(M)
    if not c.world(): continue
    k = c.k; h = c.h
    on = [r for r in c.R[k - 1] if h[r] == k - 1]
    for r in on:
        S = rounded(c, r)
        if not S.w1(): continue
        for g in S.goods1():
            why = []
            if g not in c.R[k]: why.append('notRk')
            if h[g] != k: why.append('h=%d' % h[g])
            if not c.good(g): why.append('Fbad')
            viaA = c.le[g][S.A[g]]; viaD = g in S.desc(g)
            C[(tuple(why) or ('ok',), 'aG' if viaA else '-', 'dG' if viaD else '-', 'single' if len(on) == 1 else 'multi')] += 1
for kk, v in sorted(C.items(), key=str): print(v, kk)
