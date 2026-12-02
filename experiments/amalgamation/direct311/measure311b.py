"""§311 replay-only (samples): for a pair measure mu, a model is a HIT iff every mu-minimal bad pair is dirty (some
frontier pair-join of it self-lands).  Prints misses per measure."""
import json, sys, itertools, collections
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import tight_probe as tp
ss = tp.ss; miss = collections.Counter(); tot = 0
for fn in sys.argv[1:]:
  for m in json.load(open(fn)):
    F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']; L = ss.Lat(m['sets']); n, le, h = L.n, L.le, L.rank; phi = F[0]; Z = {y for y in range(n) if phi[y] == 0}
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
    if not bad: continue
    tot += 1; info = {}
    for c, d in bad:
        u = desc(c)[:li(c) + 1]; w = desc(d)[:li(d) + 1]
        Rr = [(j, k) for j in range(len(u)) for k in range(len(w)) if h[L.meet[u[j]][w[k]]] > 2]
        fr = {lam(c), lam(d)} | {L.meet[u[j]][w[k]] for j in range(1, len(u)) for k in range(1, len(w))
              if h[L.meet[u[j]][w[k]]] <= 2 and h[L.meet[u[j-1]][w[k]]] > 2 and h[L.meet[u[j]][w[k-1]]] > 2}
        J = L.join[lam(c)][lam(d)]
        info[(c, d)] = dict(dirty=any(x in PJ and not dp(x) for x in fr), area=len(Rr), frlen=len(fr), rankJ=h[J],
            downJ=sum(le[x][J] for x in range(n)), hsum=h[lam(c)] + h[lam(d)], isum=li(c) + li(d),
            imax=max(li(c), li(d)), imin=min(li(c), li(d)), downU=sum(1 for x in range(n) if le[x][u[li(c)-1]] or le[x][w[li(d)-1]]),
            maxcorner=max(h[L.meet[u[j]][w[k]]] for j in range(len(u)) for k in range(len(w)) if (j, k) not in Rr and (j == 0 or (j-1, k) in Rr) and (k == 0 or (j, k-1) in Rr)))
    best = max(info[p]['hsum'] for p in bad)
    if not all(info[p]['dirty'] for p in bad if info[p]['hsum'] == best):
        print('MISS', fn.split('/')[-1], 'n', n, 'cols', cols, 'lam', {c: (lam(c), h[lam(c)]) for c in cols}, 'K', {c: sorted(K[c]) for c in cols})
        print('     bad', [(p, info[p]['hsum'], info[p]['dirty']) for p in bad], 'viol', [x for x in PJ if not dp(x)], 'PJ', sorted(PJ))
    for meas in ['area', 'frlen', 'rankJ', 'downJ', 'hsum', 'isum', 'imax', 'imin', 'downU']:
        for sign, nm in ((1, 'min'), (-1, 'max')):
            best = min(sign * info[p][meas] for p in bad)
            if not all(info[p]['dirty'] for p in bad if sign * info[p][meas] == best): miss[f'{nm} {meas}'] += 1
    # partial order on landing pairs: P <= Q iff lam's below componentwise (either orientation)
    def below(P, Q):
        a, b = lam(P[0]), lam(P[1]); x, y = lam(Q[0]), lam(Q[1])
        return (le[a][x] and le[b][y]) or (le[a][y] and le[b][x])
    mins = [P for P in bad if not any(Q != P and below(Q, P) and not below(P, Q) for Q in bad)]
    if not all(info[p]['dirty'] for p in mins): miss['minimal landing pair (order)'] += 1
    if not any(info[p]['dirty'] for p in bad): miss['NO dirty pair (UHB fails!)'] += 1
print('models', tot); [print(f'{v:4d} misses  {k}') for k, v in sorted(miss.items(), key=lambda kv: kv[1])]
