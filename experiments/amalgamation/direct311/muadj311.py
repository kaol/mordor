"""§311 replay-only (samples): is the self-landing pair-join on the frontier of a mu-adjacent bad pair (lambda(c) = d or
lambda(d) = c)?  Also: does a mu-adjacent bad pair exist at all."""
import json, sys, itertools, collections
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import tight_probe as tp
ss = tp.ss; cnt = collections.Counter()
for fn in sys.argv[1:]:
  for m in json.load(open(fn)):
    F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']; L = ss.Lat(m['sets']); n, le, h = L.n, L.le, L.rank; phi = F[0]; Z = {y for y in range(n) if phi[y] == 0}
    def desc(x):
        s = [L.top]
        while F[x][s[-1]] not in s: s.append(F[x][s[-1]])
        return s
    def li(x): return next((j for j, y in enumerate(desc(x)) if h[y] <= 2), None)
    def lam(x): j = li(x); return None if j is None else desc(x)[j]
    cols = [c for c in range(n) if h[c] == 1 and c in Z and any(phi[w] == c for w in range(n))]
    K = {c: frozenset(d for d in cols if le[d][lam(c)]) for c in cols}
    PJ = {x for x in Z if h[x] == 2 and sum(le[c][x] for c in cols) >= 2}
    bad = [(c, d) for c, d in itertools.combinations(cols, 2) if not (K[c] & K[d])]
    if not bad: continue
    def frontier(c, d):
        u = desc(c)[:li(c) + 1]; w = desc(d)[:li(d) + 1]; fr = set()
        for j in range(len(u)):
            for k in range(len(w)):
                x = L.meet[u[j]][w[k]]
                if h[x] <= 2 and (j == 0 or h[L.meet[u[j-1]][w[k]]] > 2) and (k == 0 or h[L.meet[u[j]][w[k-1]]] > 2): fr.add(x)
        return fr
    viol = {x for x in PJ if lam(x) is not None and le[lam(x)][x]}
    adj = [(c, d) for c, d in bad if lam(c) == d or lam(d) == c]
    onadj = any(frontier(*p) & viol for p in adj)
    cnt[('adjBad' if adj else 'noAdjBad', 'violOnAdjFrontier' if onadj else '-')] += 1
for k, v in cnt.most_common(): print(v, k)
