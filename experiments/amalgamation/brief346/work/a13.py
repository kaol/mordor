from lib import *
import collections
C = collections.Counter()
for M in load():
    c = Ctx(M)
    if not c.world(): continue
    k = c.k; h = c.h; le = c.le
    tops = [t for t in c.R[k] if h[t] == k + 1]
    G = set(c.goods())
    st = {
      'everyTopHasGoodCover': all(any(q in G for q in c.L.covers_dn[t]) for t in tops),
      'someTopHasGoodCover': any(any(q in G for q in c.L.covers_dn[t]) for t in tops),
      'everyTopLandSharedByGood': all(any(c.lam(q) == c.lam(t) for q in G) for t in tops),
      'goodBelowSomeTopLanding': any(le[q][c.lam(t)] for t in tops for q in G),
      'everyTopLandingAboveGood': all(any(le[q][c.lam(t)] for q in G) for t in tops),
    }
    for kk, v in st.items(): C[(kk, v)] += 1
for kk, v in sorted(C.items(), key=str): print(v, kk)
