"""§320 replay-only (samples): the models with no K-edge bad pair and no bad-pair-free sink — where is the star?"""
import json, sys, itertools, collections
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import tight_probe as tp
seen = set(); shown = 0; cnt = collections.Counter()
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
    bad = [(c, e) for c, e in itertools.combinations(cols, 2) if not (K[c] & K[e])]
    if not bad or any(e in K[c] or c in K[e] for c, e in bad): continue
    def clos(X):
        X = set(X); ch = True
        while ch:
            ch = False
            for c in list(X):
                if not K[c] <= X: X |= K[c]; ch = True
        return X
    sinks = {frozenset(clos({c})) for c in cols if all(c in clos({e}) for e in clos({c}))}
    if any(not any(P[0] in S and P[1] in S for P in bad) for S in sinks): continue
    hcs = {t for t in atoms if any(phi[X] == t for X in hi)}
    stars = []
    for m in Z:
        if h[m] != 2: continue
        S = [q for q in atoms if le[q][m] and lam(q) == m]
        T = [t for t in hcs if le[t][m] and t not in S]
        if S and all(lam(t) is not None and any(le[q][lam(t)] for q in S) for t in T): stars.append((m, S, T))
    cnt[('stars %d' % len(stars), 'sinks %s' % sorted(len(S) for S in sinks))] += 1
    if shown < 5:
        print(fn.split('/')[-1][:40], 'n', n, 'lam', {c: lam(c) for c in cols}, 'K', {c: sorted(K[c]) for c in cols}, 'bad', bad, 'sinks', [sorted(S) for S in sinks], 'stars', stars); shown += 1
for k, v in cnt.most_common(): print(v, k)
