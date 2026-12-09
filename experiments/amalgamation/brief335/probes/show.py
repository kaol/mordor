# Brief run 34 (SAMPLES ONLY): print the anatomy of one stored model.
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief332/probes'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from mdl import M
r = json.load(open(sys.argv[1])); r = r[int(sys.argv[2]) if len(sys.argv) > 2 else 0] if isinstance(r, list) else r
m = M(r['sets'], r['F']); n = m.n; h = m.h; le = m.le
print('n', n, 'H', h[m.top], 'W0', m.W0(), 'mono', m.mono())
up = lambda x: sorted(y for y in range(n) if le[x][y] and y != x)
cov = lambda x: [y for y in range(n) if le[x][y] and h[y] == h[x] + 1]
print('Z', m.Z, 'heights', {z: h[z] for z in m.Z})
print('cols', m.cols(), 'fix', m.fixset())
print('elements by height:', {k: [x for x in range(n) if h[x] == k] for k in range(h[m.top] + 1)})
print('atoms below each low elt (h<=2):', {x: [a for a in m.atoms if le[a][x]] for x in range(n) if h[x] == 2})
print('phi:', {y: m.phi[y] for y in range(n)})
for x in m.Z:
    d = m.desc(x); j = m.lidx(x)
    print('row', x, 'h', h[x], 'desc', d, 'lam', m.lam(x), 'U', m.U(x), 'phiU', m.phi[m.U(x)] if m.U(x) is not None else None,
          'cert1', m.cert1(x) if x != m.bot else '-', 'K', sorted(m.K(x)) if m.lam(x) is not None else None)
