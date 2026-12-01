"""§309 replay-only anatomy (samples only): where the D_p violator v sits on the bad pairs' staircases."""
import json, sys, itertools, collections
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import tight_probe as tp
ss = tp.ss
cnt = collections.Counter(); ex = {}
for fn in sys.argv[1:]:
    for m in json.load(open(fn)):
        F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']; L = ss.Lat(m['sets']); n, le, h = L.n, L.le, L.rank
        phi = F[0]; Z = [y for y in range(n) if phi[y] == 0]
        def desc(x):
            z = L.top; s = []
            while z not in s: s.append(z); z = F[x][z]
            return s
        def li(x): return next((j for j, z in enumerate(desc(x)) if h[z] <= 2), None)
        def lam(x): j = li(x); return None if j is None else desc(x)[j]
        cols = [c for c in range(n) if h[c] == 1 and c in Z and any(phi[w] == c for w in range(n))]
        K = {c: {d for d in cols if le[d][lam(c)]} for c in cols}
        bad = [(c, d) for c, d in itertools.combinations(cols, 2) if not (K[c] & K[d])]
        PJ = [x for x in Z if h[x] == 2 and sum(le[c][x] for c in cols) >= 2]
        viol = [x for x in PJ if lam(x) is not None and le[lam(x)][x]]
        for v in viol:
            kinds = set()
            for c, d in bad:
                u = desc(c)[:li(c) + 1]; w = desc(d)[:li(d) + 1]
                for (j, a), (k, b) in itertools.product(enumerate(u), enumerate(w)):
                    if L.meet[a][b] == v:
                        t = ('Lc' if j == li(c) else 'u') + '/' + ('Ld' if k == li(d) else 'u')
                        if a == v or b == v: t += ':onDesc'
                        kinds.add(t)
            # also: is v the landing of a colour row? on a colour row's descent?
            colLand = any(lam(c) == v for c in cols); onColDesc = any(v in desc(c)[:li(c) + 1] for c in cols)
            key = (tuple(sorted(kinds)), 'colLand' if colLand else '-', 'onColDesc' if onColDesc else '-', 'nbad%d' % len(bad))
            cnt[key] += 1; ex.setdefault(key, (fn, len(m['sets'])))
for k, c in cnt.most_common(): print(c, k, ex[k])
