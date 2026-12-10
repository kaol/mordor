from lib import *
import collections
C = collections.Counter()
def Phi(c, q, y):
    v = 0
    for r in c.L.covers_dn[q]: v = c.jn[v][c.F[r][y]]
    return v
for M in load():
    c = Ctx(M)
    if not c.world(): continue
    k = c.k; h = c.h; le = c.le
    onq = [q for q in c.R[k] if h[q] == k]
    U = 0
    for q in onq: U = c.jn[U][Phi(c, q, c.top)]
    C[('uniformPhiTop', 'top' if U == c.top else ('high' if h[U] > k + 1 else 'low'))] += 1
    per = [Phi(c, q, c.top) for q in onq]
    C[('perqPhiTop<top', sum(p != c.top for p in per) > 0)] += 1
    # non-full lower covers of on-time q: generation of r in R_k \ R_{k-1}
    for q in onq:
        for r in c.L.covers_dn[q]:
            if r in c.R[k - 1]: continue
            gen = []
            if any(le[r][c.A[x]] for x in c.R[k - 1]): gen.append('a')
            if c.B[r] in c.R[k - 1] or any(le[r][y] and c.B[y] in c.R[k - 1] for y in range(c.n)): gen.append('b')
            C[('nonfull lc gen', tuple(gen), 'h%d' % (h[r] - k))] += 1
for kk, v in sorted(C.items(), key=str): print(v, kk)
