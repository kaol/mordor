# SAMPLES ONLY: anatomy of stored models where DIP and clean cut both fail.
import sys, json, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bf import C
import separator_stages as ss
B = json.load(open(sys.argv[1]))
for M in sorted(B, key=lambda m: (m['n'], m['k'])):
    c = C(M['sets'], M['F'], M['k']); k = c.k; le = c.le; h = c.h; F = c.F
    print('model', M['src'], 'n', c.n, 'H', c.H, 'k', k, 'ontime', c.ontime(), 'good', [g for g in c.R[k] if g != c.top and h[g] >= k and c.good(g)])
    for w in range(c.n):
        if w == c.top or h[w] < k + 2: continue
        c2 = [x for x in c.R[k - 1] if le[x][w] and not le[F[x][w]][w]]
        c4 = [x for x in c.ontime() if le[x][w] and not le[F[x][c.top]][w]]
        c3 = [x for x in c.R[k] if le[x][w] and h[x] != k and not le[F[x][w]][w] and not c.tbw(x, w)]
        inc, wor, hasg, tr = c.restrict_check(w)
        print('   w', w, 'h', h[w], 'C2bad', c2, 'C4bad', c4, 'C3bad', c3, '| restr: incl', inc, 'world', wor, 'good', hasg, 'transfer', tr)
