from lib import *
import collections
C = collections.Counter()
for M in load():
    c = Ctx(M)
    if not c.world(): continue
    k = c.k; h = c.h; le = c.le; F = c.F
    goods = c.goods()
    ji = [q for q in goods if len(c.L.covers_dn[q]) == 1]
    jicert = [q for q in ji if F[c.L.covers_dn[q][0]][c.lam(q)] == q]
    lccert = [q for q in goods if any(F[r][c.lam(q)] == q for r in c.L.covers_dn[q])]
    lcall = [q for q in goods if all(F[r][c.lam(q)] == q for r in c.L.covers_dn[q])]
    C[('JIgood' if ji else '-', 'JIcert' if jicert else '-', 'LCcert' if lccert else '-', 'LCall' if lcall else '-')] += 1
for kk, v in sorted(C.items(), key=str): print(v, kk)
