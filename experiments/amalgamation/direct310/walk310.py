"""§310 replay-only (samples): the frontier walk of every bad pair.  Frontier = minimal low corners of the high-meet
staircase of (c, c') in the box [0, i(c)] x [0, i(c')], ordered from (i(c), 0) = lambda(c) to (0, i(c')) = lambda(c');
between consecutive corners the inner high corner Y with link a = phi(Y) (nonzero by ZT, below both corners)."""
import json, sys, itertools, collections
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import tight_probe as tp
ss = tp.ss; cnt = collections.Counter(); shown = 0
for fn in sys.argv[1:]:
  for m in json.load(open(fn)):
    F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']; L = ss.Lat(m['sets']); n, le, h = L.n, L.le, L.rank
    phi = F[0]; Z = {y for y in range(n) if phi[y] == 0}
    def desc(x):
        z = L.top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def li(x): return next((j for j, z in enumerate(desc(x)) if h[z] <= 2), None)
    def lam(x): j = li(x); return None if j is None else desc(x)[j]
    cols = [c for c in range(n) if h[c] == 1 and c in Z and any(phi[w] == c for w in range(n))]
    K = {c: {d for d in cols if le[d][lam(c)]} for c in cols}
    PJ = {x for x in Z if h[x] == 2 and sum(le[c][x] for c in cols) >= 2}
    viol = [x for x in PJ if lam(x) is not None and le[lam(x)][x]]
    for c, d in itertools.combinations(cols, 2):
        if K[c] & K[d]: continue
        u = desc(c)[:li(c) + 1]; w = desc(d)[:li(d) + 1]; I, J = len(u) - 1, len(w) - 1
        D = lambda j, k: L.meet[u[j]][w[k]]; high = lambda j, k: h[D(j, k)] > 2
        kap = [next(k for k in range(J + 1) if not high(j, k)) for j in range(I + 1)]   # first low k in column j (kap[I] = 0)
        # outer corners: (j, kap[j]) with j == 0 or kap[j-1] > kap[j]; walk j descending from I to 0
        outer = [(j, kap[j]) for j in range(I + 1) if j == 0 or kap[j - 1] > kap[j]]
        outer.sort(key=lambda t: -t[0])
        seq = []
        for t, (j, k) in enumerate(outer):
            z = D(j, k)
            tag = ('Z' if z in Z else 'nZ') + str(h[z]) + ('PJ' if z in PJ else '') + ('*' if z in viol else '')
            kc = 'c' if any(x in K[c] for x in cols if le[x][z]) else ''
            kd = 'd' if any(x in K[d] for x in cols if le[x][z]) else ''
            seq.append(tag + ':' + (kc + kd or 'o'))
            if t + 1 < len(outer):
                j2, k2 = outer[t + 1]; assert high(j - 1, k2 - 1) and not high(j, k2 - 1) and not high(j - 1, k2)
                Y = D(j - 1, k2 - 1); a = phi[Y]; z2 = D(j2, k2); assert a != 0 and le[a][z] and le[a][z2]
                atag = 'a' + ('col' if a in cols else ('Z' if a in Z else 'nZ')) + str(h[a]) + ('=z' if a == z else '') + ('=z+' if a == z2 else '') + ('K' + ('c' if a in K[c] else '') + ('d' if a in K[d] else ''))
                seq.append(atag)
        key = ' '.join(seq); cnt[key] += 1
        if shown < 6: print(f'|L| {n} pair ({c},{d}) lam {lam(c)},{lam(d)} viol {viol}: {key}'); shown += 1
print('---'); [print(v, k) for k, v in cnt.most_common(25)]
# summary: number of corners; are all links colours; does the walk switch at a single corner
ncor = collections.Counter(); linkcol = collections.Counter(); viol_on = collections.Counter()
for key, v in cnt.items():
    toks = key.split(); corners = toks[0::2]; links = toks[1::2]
    ncor[len(corners)] += v
    linkcol['all links colours' if all(l.startswith('acol') for l in links) else 'some link not a colour'] += v
    viol_on['violator on this walk' if any('*' in c for c in corners) else 'violator not on this walk'] += v
print('corners per walk', dict(ncor)); print(dict(linkcol)); print(dict(viol_on))
