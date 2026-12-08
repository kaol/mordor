"""§34.3z³²⁷ (worker): definitional analyser (samples). For every 2-cycle (lambda(c) = d, lambda(d) = c, colours) and every
interior frontier corner z (z = u_j ^ v_k low, z != bot, j, k >= 1, u_j, v_k high, both index parents high) report:
  T : some colour s not in {c, d} with s <= z and lambda(z) = lambda(s)          (CornerLand)
  A : some colour s not in {c, d} with s <= z
and the kind of lambda(z): 'self' (lambda(z) <= z), 'pj-self' (lambda(z) = w in Z of height 2 with lambda(w) <= w),
'exit-fixed' (lambda(z) not in Z and phi(lambda(z)) is a mu-fixed atom), 'other'."""
import sys, json, glob, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation')
import ks_probe as kp
def analyse(m):
    L = kp.ss.Lat(m['sets']); F = m['F']; n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Zs = {y for y in range(n) if phi[y] == bot}
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def li(x): return next((j for j, z in enumerate(desc(x)) if h[z] <= 2), None)
    lam = lambda x: None if li(x) is None else desc(x)[li(x)]
    cols = [a for a in range(n) if h[a] == 1 and a in Zs and any(phi[w] == a for w in range(n))]
    if any(lam(c) is None for c in cols): return []
    fixed = {q for q in Zs if h[q] == 1 and lam(q) is not None and lam(q) not in Zs and phi[lam(q)] == q}
    out = []
    for c in cols:
        for d in cols:
            if c < d and lam(c) == d and lam(d) == c:
                u, v = desc(c), desc(d)
                for j in range(1, li(c)):
                    for k in range(1, li(d)):
                        z = L.meet[u[j]][v[k]]
                        if z != bot and h[z] <= 2 and h[L.meet[u[j - 1]][v[k]]] > 2 and h[L.meet[u[j]][v[k - 1]]] > 2:
                            S3 = [s for s in cols if s not in (c, d) and le[s][z]]
                            lz = lam(z)
                            kind = 'noland' if lz is None else 'self' if le[lz][z] else ('pj-self' if lz in Zs and h[lz] == 2 and lam(lz) is not None and le[lam(lz)][lz]
                                   else 'exit-fixed' if lz not in Zs and phi[lz] in fixed else 'other')
                            out.append(dict(c=c, d=d, z=z, hz=h[z], zinZ=z in Zs, A=bool(S3), T=any(lam(s) == lz for s in S3), kind=kind, nofix=not fixed))
    return out
if __name__ == '__main__':
    seen = set(); cnt = collections.Counter()
    for f in sys.argv[1:]:
        ms = json.load(open(f)); ms = ms if isinstance(ms, list) else [ms]
        for m in ms:
            if not isinstance(m, dict) or 'sets' not in m or 'F' not in m: continue
            key = json.dumps([m['sets'], m['F']])
            if key in seen: continue
            seen.add(key)
            for r in analyse(m):
                cnt[(r['nofix'], r['zinZ'], r['A'], r['T'], r['kind'])] += 1
                if not r['T'] and r['kind'] != 'self': print('  T fails:', f.split('/')[-1], r)
    print('distinct models', len(seen))
    for k, v in sorted(cnt.items(), key=str): print('  (nofix, z in Z, A, T, kind)', k, v)
