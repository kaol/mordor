from lib import *
import collections
C = collections.Counter(); P = collections.Counter()
for M in load():
    c = Ctx(M)
    if not c.world(): continue
    k = c.k; h = c.h; le = c.le; F = c.F
    tops = [t for t in c.R[k] if h[t] == k + 1]
    onq = [q for q in c.R[k] if h[q] == k]
    lamd = {q: c.lam(q) for q in onq}
    for q in onq:
        lm = lamd[q]; g = c.good(q)
        ex = lm not in c.R[k]
        inRk1 = q in c.R[k - 1]
        bq = c.B[q] in c.R[k - 1]       # q itself a b-generator
        underTop = any(le[q][t] for t in tops)
        lowc = [r for r in c.L.covers_dn[q] if r in c.R[k - 1]]
        # lamda of tops
        lamTop = any(c.lam(t) == lm for t in tops)
        key = ('good' if g else 'bad', 'exit' if ex else 'stay', 'qInRk-1' if inRk1 else 'new', 'underTop' if underTop else 'free', 'lc%d' % min(len(lowc), 2), 'b(q)∈Rk-1' if bq else '-')
        C[key] += 1
for kk, v in sorted(C.items(), key=str): print(v, kk)
