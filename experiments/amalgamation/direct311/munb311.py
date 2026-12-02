"""§311 replay-only (samples): for every bad pair (c, c') with atom-or-not landings, which mu-neighbour pairs are bad.
mu on colours: c -> lambda(c) when lambda(c) is an atom (a colour by ColourGain)."""
import json, sys, itertools, collections
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import tight_probe as tp
ss = tp.ss; cnt = collections.Counter(); clean_cnt = collections.Counter()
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
    isbad = lambda a, b: a != b and a in K and b in K and not (K[a] & K[b])
    for c, d in itertools.combinations(cols, 2):
        if not isbad(c, d): continue
        tc, td = lam(c), lam(d)
        key = ('Lc' + str(h[tc]), 'Ld' + str(h[td]))
        nb = []
        for name, (a, b) in {'(c,Ld)': (c, td), '(Lc,d)': (tc, d), '(c,Lc)': (c, tc), '(d,Ld)': (d, td), '(Lc,Ld)': (tc, td)}.items():
            if h[a] == 1 and h[b] == 1 and isbad(a, b): nb.append(name)
        cnt[key + tuple(nb)] += 1
for k, v in sorted(cnt.items(), key=lambda kv: -kv[1]): print(v, k)
