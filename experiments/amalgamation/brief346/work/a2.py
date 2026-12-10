from lib import *
import collections
C = collections.Counter(); Mc = collections.Counter()
for M in load():
    c = Ctx(M)
    if not c.world(): continue
    k = c.k; on = [r for r in c.R[k - 1] if c.h[r] == k - 1]
    anyok = False
    for r in on:
        S = rounded(c, r)
        w1 = S.w1(); aGr = S.A[r] == r
        gs = S.goods1() if w1 else []
        tr = [g for g in gs if g in c.R[k] and c.h[g] == k and c.good(g)]
        ut = w1 and len(gs) > 0 and len(tr) == len(gs)
        C[('w1' if w1 else '-w1', 'aGr' if aGr else '-aGr', 'UT' if ut else ('someT' if tr else ('noT' if w1 else '')))] += 1
        anyok |= bool(tr)
    Mc[(k, anyok)] += 1
for kk, v in sorted(C.items(), key=str): print(v, kk)
print(Mc)
