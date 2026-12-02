"""§311 replay-only (samples): in models where some bad pair P is clean (all its frontier pair-joins satisfy D_p) the
self-landing pair-join v sits on the frontier of another bad pair Q.  Print P, Q, landings, frontiers."""
import json, sys, itertools, collections
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import tight_probe as tp
ss = tp.ss; cnt = collections.Counter(); shown = 0
for fn in sys.argv[1:]:
  for m in json.load(open(fn)):
    F = m['F']; L = ss.Lat(m['sets']); n, le, h = L.n, L.le, L.rank; phi = F[0]; Z = {y for y in range(n) if phi[y] == 0}
    def desc(x):
        z = L.top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def li(x): return next((j for j, z in enumerate(desc(x)) if h[z] <= 2), None)
    def lam(x): j = li(x); return None if j is None else desc(x)[j]
    cols = [c for c in range(n) if h[c] == 1 and c in Z and any(phi[w] == c for w in range(n))]
    K = {c: frozenset(d for d in cols if le[d][lam(c)]) for c in cols}
    PJ = {x for x in Z if h[x] == 2 and sum(le[c][x] for c in cols) >= 2}
    dp = lambda x: lam(x) is not None and not le[lam(x)][x]
    bad = [(c, d) for c, d in itertools.combinations(cols, 2) if not (K[c] & K[d])]
    def frontier(c, d):
        u = desc(c)[:li(c) + 1]; w = desc(d)[:li(d) + 1]; fr = {lam(c), lam(d)}
        for j in range(1, len(u)):
            for k in range(1, len(w)):
                if h[L.meet[u[j-1]][w[k]]] > 2 and h[L.meet[u[j]][w[k-1]]] > 2: fr.add(L.meet[u[j]][w[k]])
        return {x for x in fr if h[x] <= 2}
    FR = {p: frontier(*p) for p in bad}
    clean = [p for p in bad if all(dp(x) for x in FR[p] if x in PJ)]
    dirty = [p for p in bad if p not in clean]
    viol = [x for x in PJ if not dp(x)]
    for P in clean:
        for Q in dirty:
            sh = set(P) & set(Q)
            rel = []
            rel.append('share%d' % len(sh))
            # Q's new colour related to P's landings?
            for q in set(Q) - set(P):
                if q in {lam(x) for x in P}: rel.append('newIsLandOfP')
                elif any(le[q][x] for x in FR[P]): rel.append('newBelowFrontierP')
                else: rel.append('newOther')
            vv = [x for x in viol if x in FR[Q]]
            rel.append('violIsLand' if any(x in {lam(y) for y in Q} for x in vv) else 'violInterior')
            cnt[tuple(rel)] += 1
            if shown < 8:
                print(f'|L| {n} cols {cols} lam { {c: lam(c) for c in cols} } clean P {P} fr {sorted(FR[P])} dirty Q {Q} fr {sorted(FR[Q])} viol {viol}'); shown += 1
print('---'); [print(v, k) for k, v in cnt.most_common()]
