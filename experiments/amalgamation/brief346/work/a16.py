# samples only: direct violator ViolK on L itself (R = all rows of R_k above q, w = Phi_q(top)), the hypothesis of envViol_goodK
from lib import *
import collections
C = collections.Counter()
def Phi(c, q, y):
    v = 0
    for r in c.L.covers_dn[q]: v = c.jn[v][c.F[r][y]]
    return v
def E(c, x, y):
    d = c.desc(x); v = c.top
    for j in range(len(d) - 1):
        if c.le[y][d[j]]: v = c.mt[v][d[j + 1]]
    return v
for M in load():
    c = Ctx(M)
    if not (c.world() and c.diagfree()): continue
    k = c.k; h = c.h
    onq = [q for q in c.R[k] if h[q] == k]
    full = lambda q: all(r in c.R[k - 1] for r in c.L.covers_dn[q])
    rise = any(c.le[q][c.A[q]] and c.A[q] != q for q in onq)
    def viol(q):
        R = [x for x in c.R[k] if c.le[q][x]]; w = Phi(c, q, c.top)
        for y in range(c.n):
            if h[y] < k + 2: continue
            m = c.top
            for x in R: m = c.mt[m][E(c, x, y)]
            if c.le[c.mt[m][w]][q]: return True
        return False
    vf = any(full(q) and viol(q) for q in onq); va = any(viol(q) for q in onq)
    good_nonrise = [q for q in onq if c.good(q) and not (c.le[q][c.A[q]] and c.A[q] != q)]
    C[('ViolK_full', vf)] += 1; C[('ViolK_any', va)] += 1; C[('ViolK_full or rise', vf or rise)] += 1
    C[('good nonrise q full-base', any(full(q) for q in good_nonrise))] += 1
for kk, v in sorted(C.items(), key=str): print(v, kk)
