"""§321 replay-only (samples): SelfToStar anatomy in stored models with ColourGain at colour rows, a bad pair and no
K-edge bad pair: which self-colour landings are stars, and where the star is when none is."""
import json, sys, itertools, collections
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import tight_probe as tp
seen = set(); cnt = collections.Counter(); shown = 0
for fn in sys.argv[1:]:
  for d in (lambda x: x if isinstance(x, list) else [x])(json.load(open(fn))):
    if not isinstance(d, dict) or 'F' not in d or 'sets' not in d: continue
    F = json.loads(d['F']) if isinstance(d['F'], str) else d['F']; key = (tuple(d['sets']), str(F))
    if key in seen: continue
    seen.add(key)
    L = tp.ss.Lat(d['sets']); n, le, h = L.n, L.le, L.rank; phi = F[0]; Z = {y for y in range(n) if phi[y] == 0}
    def desc(x):
        s = [L.top]
        while F[x][s[-1]] not in s: s.append(F[x][s[-1]])
        return s
    def lam(x): return next((y for y in desc(x) if h[y] <= 2), None)
    atoms = [a for a in range(n) if h[a] == 1]; hi = [y for y in range(n) if h[y] > 2]
    cols = [a for a in atoms if a in Z and any(phi[w] == a for w in range(n))]
    if any(lam(c) is None for c in cols) or not cols: continue
    K = {c: {e for e in cols if le[e][lam(c)]} for c in cols}
    if not all(any(e != c for e in K[c]) for c in cols): continue
    bad = [(c, e) for c, e in itertools.combinations(cols, 2) if not (K[c] & K[e])]
    if not bad or any(e in K[c] or c in K[e] for c, e in bad): continue
    hcs = {t for t in atoms if any(phi[X] == t for X in hi)}
    def Sm(m): return [q for q in atoms if le[q][m] and lam(q) == m]
    def star(m):
        S = Sm(m)
        return bool(S) and all(lam(t) is not None and any(le[q][lam(t)] for q in S) for t in hcs if le[t][m] and t not in S)
    selfs = sorted({lam(c) for c in cols if le[c][lam(c)] and lam(c) in Z and h[lam(c)] == 2})
    stars = [m for m in Z if h[m] == 2 and star(m)]
    # extremal choices among self landings
    def ncols(m): return sum(le[e][m] for e in cols)
    pick = {}
    if selfs:
        pick['max|S|'] = max(selfs, key=lambda m: len(Sm(m)))
        pick['max cols'] = max(selfs, key=ncols)
        pick['min cols'] = min(selfs, key=ncols)
    key_ = tuple(sorted((k, star(m)) for k, m in pick.items())) + (('anyStar', bool(stars)), ('starIsSelfLanding', any(m in selfs for m in stars)))
    cnt[key_] += 1
    if selfs and not any(star(m) for m in selfs) and shown < 3:
        print(fn.split('/')[-1][:45], 'n', n, 'lam', {c: lam(c) for c in cols}, 'K', {c: sorted(K[c]) for c in cols}, 'bad', bad,
              'selfLandings', [(m, Sm(m)) for m in selfs], 'stars', [(m, Sm(m), [t for t in hcs if le[t][m] and t not in Sm(m)]) for m in stars]); shown += 1
for k, v in cnt.most_common(): print(v, k)
