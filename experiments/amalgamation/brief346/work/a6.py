from lib import *
import collections
C = collections.Counter(); Mo = collections.Counter()
for M in load():
    c = Ctx(M)
    if not c.world(): continue
    k = c.k; h = c.h; le = c.le; F = c.F
    tops = [t for t in c.R[k] if h[t] == k + 1]
    goods = c.goods(); onq = [q for q in c.R[k] if h[q] == k]
    lg = {c.lam(q) for q in goods}
    feats = set()
    for t in tops:
        mu = c.lam(t); v = F[t][mu]
        f = ('h(mu)=%d' % h[mu], 'muInRk' if mu in c.R[k] else 'muOut', 'F(t,mu)<=t' if le[v][t] else ('F(t,mu)=mu' if v == mu else 'F(t,mu)?'),
             'v good' if v in goods else ('v onq' if v in onq else 'v other h%d' % h[v]), 'mu=lam(good)' if mu in lg else '-')
        C[f] += 1
        if v in goods: feats.add('someTop F(t,mu) good')
        if mu in lg: feats.add('someTop mu = lam(good)')
    Mo[tuple(sorted(feats))] += 1
for kk, v in sorted(C.items(), key=str): print(v, kk)
print(Mo)
