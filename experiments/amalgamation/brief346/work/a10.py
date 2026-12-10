from lib import *
import collections
C = collections.Counter()
def Phi(c, q, y):
    v = 0
    for r in c.L.covers_dn[q]: v = c.jn[v][c.F[r][y]]
    return v
for i, M in enumerate(load()):
    c = Ctx(M)
    if not c.world(): continue
    k = c.k; h = c.h; le = c.le; F = c.F
    for q in c.goods():
        lm = c.lam(q); P = Phi(c, q, lm); rise = F[q][lm] == lm
        C[('rise' if rise else 'cell', 'fix' if P == q else ('Phi<q' if le[P][q] else ('Phi=lam' if P == lm else 'other')))] += 1
    # also bad q's : Phi value class
    for q in c.R[k]:
        if h[q] != k or q in c.goods(): continue
        lm = c.lam(q); P = Phi(c, q, lm)
        C[('BAD', 'Phi<=q' if le[P][q] else 'Phi>q?' if le[q][P] else 'Phi||q', 'F(q,lam)<=q' if le[F[q][lm]][q] else 'F(q,lam)!<=q')] += 1
for kk, v in sorted(C.items(), key=str): print(v, kk)
