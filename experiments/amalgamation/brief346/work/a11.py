from lib import *
import collections
C = collections.Counter(); bad = collections.defaultdict(list)
def Phi(c, q, y):
    v = 0
    for r in c.L.covers_dn[q]: v = c.jn[v][c.F[r][y]]
    return v
for i, M in enumerate(load()):
    c = Ctx(M)
    if not c.world(): continue
    k = c.k; h = c.h; le = c.le; F = c.F
    onq = [q for q in c.R[k] if h[q] == k]
    full = lambda q: all(r in c.R[k - 1] for r in c.L.covers_dn[q])
    rise = [q for q in onq if le[q][c.A[q]] and c.A[q] != q]
    fix = [q for q in onq if Phi(c, q, c.lam(q)) == q]
    fixB = [q for q in fix if full(q)]
    riseB = [q for q in rise if full(q)]
    st = {'PhiCert': bool(rise or fix), 'PhiFix': bool(fix), 'PhiCertB': bool(riseB or fixB), 'PhiCertBr': bool(rise or fixB)}
    for kk, v in st.items():
        C[(kk, v)] += 1
        if not v: bad[kk].append(i)
    # CellFix / StayBad audits
    for q in c.goods():
        lm = c.lam(q)
        if F[q][lm] == q and Phi(c, q, lm) != q: C['CellFix FAIL'] += 1
        if lm in c.R[k]: C['StayBad FAIL'] += 1
for kk, v in sorted(C.items(), key=str): print(v, kk)
print({k: v[:10] for k, v in bad.items()})
