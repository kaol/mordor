from lib import *
import collections
C = collections.Counter(); D = collections.Counter()
def Phi(c, q, y):
    v = 0
    for r in c.L.covers_dn[q]: v = c.jn[v][c.F[r][y]]
    return v
for M in load():
    c = Ctx(M)
    if not c.world(): continue
    k = c.k; h = c.h; le = c.le; F = c.F
    onq = [q for q in c.R[k] if h[q] == k]
    fix = [q for q in onq if Phi(c, q, c.lam(q)) == q]
    full = lambda q: all(r in c.R[k - 1] for r in c.L.covers_dn[q])
    fixB = [q for q in fix if full(q)]
    goods = c.goods()
    assert all(q in goods for q in fix)
    fullgood = [q for q in goods if full(q)]
    nfull = [q for q in onq if full(q)]
    C[(k, 'PhiFix' if fix else '-', 'PhiFixB' if fixB else '-', 'fullGood' if fullgood else '-', 'someFull' if nfull else 'noFull')] += 1
    for q in onq:
        D[('good' if q in goods else 'bad', 'fix' if q in fix else '-', 'full' if full(q) else 'part', 'exit' if c.lam(q) not in c.R[k] else 'stay')] += 1
for kk, v in sorted(C.items(), key=str): print(v, kk)
for kk, v in sorted(D.items(), key=str): print(v, kk)
