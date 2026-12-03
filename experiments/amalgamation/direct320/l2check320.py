"""§320 replay-only (samples): L2 — if no bad pair is a K-edge, is some (every) sink of K bad-pair-free?"""
import json, sys, itertools, collections, glob
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import tight_probe as tp
cnt = collections.Counter(); seen = set()
for fn in sys.argv[1:]:
  for d in (lambda x: x if isinstance(x, list) else [x])(json.load(open(fn))):
    if not isinstance(d, dict) or 'F' not in d or 'sets' not in d: continue
    F = json.loads(d['F']) if isinstance(d['F'], str) else d['F']
    key = (tuple(d['sets']), str(F))
    if key in seen: continue
    seen.add(key)
    L = tp.ss.Lat(d['sets']); n, le, h = L.n, L.le, L.rank; phi = F[0]; Z = {y for y in range(n) if phi[y] == 0}
    def desc(x):
        s = [L.top]
        while F[x][s[-1]] not in s: s.append(F[x][s[-1]])
        return s
    def lam(x): return next((y for y in desc(x) if h[y] <= 2), None)
    cols = [a for a in range(n) if h[a] == 1 and a in Z and any(phi[w] == a for w in range(n))]
    if any(lam(c) is None for c in cols) or not cols: continue
    K = {c: {e for e in cols if le[e][lam(c)]} for c in cols}
    bad = [(c, e) for c, e in itertools.combinations(cols, 2) if not (K[c] & K[e])]
    if not bad: continue
    def clos(X):
        X = set(X); ch = True
        while ch:
            ch = False
            for c in list(X):
                if not K[c] <= X: X |= K[c]; ch = True
        return X
    sinks = {frozenset(clos({c})) for c in cols if all(c in clos({e}) for e in clos({c}))}
    bfree = [S for S in sinks if not any(P[0] in S and P[1] in S for P in bad)]
    kedge = any(e in K[c] or c in K[e] for c, e in bad)
    cnt[('Kedge-bad' if kedge else 'NO Kedge-bad', 'some sink bad-free' if bfree else 'no bad-free sink', 'all sinks bad-free' if len(bfree) == len(sinks) else '-')] += 1
for k, v in sorted(cnt.items()): print(v, k)
