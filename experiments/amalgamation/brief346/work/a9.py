from lib import *
import collections
C = collections.Counter(); ex = []
def Phi(c, q, y, B=None):
    v = 0
    for r in c.L.covers_dn[q]:
        if B is None or r in B: v = c.jn[v][c.F[r][y]]
    return v
for i, M in enumerate(load()):
    c = Ctx(M)
    if not c.world(): continue
    k = c.k; h = c.h; le = c.le; F = c.F
    goods = c.goods()
    fix = [q for q in goods if Phi(c, q, c.lam(q)) == q]
    if fix: continue
    for q in goods:
        lm = c.lam(q); P = Phi(c, q, lm); PB = Phi(c, q, lm, c.R[k - 1])
        rise = F[q][lm] == lm
        C[('rise' if rise else 'cell', 'Phi<q' if le[P][q] and P != q else ('Phi=lam' if P == lm else ('Phi>q' if le[q][P] else 'Phi||q')), 'PhiB=q' if PB == q else 'PhiB!=q',
           'lcInRk-1:%d/%d' % (sum(r in c.R[k - 1] for r in c.L.covers_dn[q]), len(c.L.covers_dn[q])))] += 1
    ex.append(i)
for kk, v in sorted(C.items(), key=str): print(v, kk)
print(ex)
