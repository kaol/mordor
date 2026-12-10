from lib import *
import collections
C = collections.Counter(); Mod = collections.Counter()
for M in load():
    c = Ctx(M)
    if not c.world(): continue
    k = c.k; h = c.h; le = c.le
    on = [r for r in c.R[k - 1] if h[r] == k - 1]
    mods = set()
    for r in on:
        S = rounded(c, r)
        hg = S.hg
        w0 = S.A[r] == r and S.w1() and any(hg[z] > 1 for z in S.R[1])
        if not w0: C['notW0'] += 1; continue
        fixed = []
        for q in S.R[1]:
            if hg[q] != 1: continue
            d = S.desc(q); lg = next(z for z in d if hg[z] <= 2)
            if S.G[r][lg] == q: fixed.append((q, lg))
        for q, lg in fixed:
            why = []
            if q not in c.R[k]: why.append('notRk')
            if h[q] != k: why.append('h%d' % h[q])
            if not c.good(q): why.append('Fbad')
            if h[lg] > k + 1: why.append('hlam%d' % h[lg])
            if c.F[r][lg] != q: why.append('Fr(lam)!=q')
            if lg != c.lam(q): why.append('lamG!=lamF')
            C[tuple(why) or ('ok',)] += 1
            mods.add(('ok' if not why or why == ['lamG!=lamF'] else 'bad'))
        C[('nfixed', min(len(fixed), 3))] += 1
    Mod[tuple(sorted(mods))] += 1
for kk, v in sorted(C.items(), key=str): print(v, kk)
print(Mod)
