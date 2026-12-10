from lib import *
import sys
M = json.load(open(sys.argv[1])); M.setdefault('k', 2)
c = Ctx(M); k = c.k; h = c.h; n = c.n
print('n', n, 'H', c.H, 'k', k, 'world', c.world(), 'df', c.diagfree())
print('covers_up', {x: c.L.covers_up[x] for x in range(n)})
print('heights', h)
for i, Ri in enumerate(c.R): print('R', i, sorted(Ri, key=lambda x: (h[x], x)), 'max h', max(h[x] for x in Ri))
print('A', c.A); print('B', c.B)
print('goods', c.goods())
for q in c.R[k]:
    if h[q] != k: continue
    d = c.desc(q); lm = c.lam(q)
    certs = [r for r in c.R[k - 1] if c.le[r][q] and r != q and c.F[r][lm] == q]
    print('q', q, 'desc', d[:8], 'lam', lm, 'h', h[lm], 'inRk', lm in c.R[k], 'F(q,lam)', c.F[q][lm], 'good', c.good(q), 'certs', certs, 'covers_dn', c.L.covers_dn[q])
for t in c.R[k]:
    if h[t] == k + 1:
        gen = [('R', j) for j in range(k) if t in c.R[j]] + [('a', x) for x in c.R[k - 1] if c.A[x] == t] + [('b', c.B[t])] if c.B[t] in c.R[k-1] else []
        print('nontight top', t, 'gen', gen, 'B', c.B[t], 'A-preimages', [x for x in range(n) if c.A[x] == t])
