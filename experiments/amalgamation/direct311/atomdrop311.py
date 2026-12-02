"""§311 replay-only (samples): AtomDrop = colour c with lambda(c) = t an atom and t not <= lambda(t).  Per model: does an
AtomDrop exist; is the D_p violator v = lambda(t) for an AtomDrop (c, t); else where is v."""
import json, sys, itertools, collections
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import tight_probe as tp
ss = tp.ss; cnt = collections.Counter()
for fn in sys.argv[1:]:
  for m in json.load(open(fn)):
    F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']; L = ss.Lat(m['sets']); n, le, h = L.n, L.le, L.rank; phi = F[0]; Z = {y for y in range(n) if phi[y] == 0}
    def desc(x):
        z = L.top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lam(x): return next((z for z in desc(x) if h[z] <= 2), None)
    cols = [c for c in range(n) if h[c] == 1 and c in Z and any(phi[w] == c for w in range(n))]
    PJ = {x for x in Z if h[x] == 2 and sum(le[c][x] for c in cols) >= 2}
    viol = [x for x in PJ if lam(x) is not None and le[lam(x)][x]]
    AD = [(c, lam(c)) for c in cols if h[lam(c)] == 1 and not le[lam(c)][lam(lam(c))]]
    selfc = [c for c in cols if le[c][lam(c)]]
    key = ('AD' if AD else 'noAD', 'v=lam(t)' if any(lam(t) in viol for _, t in AD) else '-',
           'v=lam(selfcol)' if any(lam(c) in viol for c in selfc) else '-', 'selfcol' if selfc else 'noSelf')
    cnt[key] += 1
for k, v in cnt.most_common(): print(v, k)
