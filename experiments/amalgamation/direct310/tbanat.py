"""§310 replay-only (samples): in UHB models of the TbBad world, which colour rows fail Tb and how they sit."""
import json, sys, itertools, collections
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import tight_probe as tp
ss = tp.ss; cnt = collections.Counter()
for m in json.load(open(sys.argv[1])):
    F = m['F']; L = ss.Lat(m['sets']); n, le, h = L.n, L.le, L.rank; phi = F[0]; Z = {y for y in range(n) if phi[y] == 0}
    def desc(x):
        z = L.top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def li(x): return next((j for j, z in enumerate(desc(x)) if h[z] <= 2), None)
    def lam(x): j = li(x); return None if j is None else desc(x)[j]
    hi = [y for y in range(n) if h[y] > 2]
    cols = [c for c in range(n) if h[c] == 1 and c in Z and any(phi[w] == c for w in range(n))]
    K = {c: {d for d in cols if le[d][lam(c)]} for c in cols}
    bad = [(c, d) for c, d in itertools.combinations(cols, 2) if not (K[c] & K[d])]
    badc = {x for p in bad for x in p}
    tbf = [c for c in cols if any(le[F[c][y]][c] for y in hi)]
    fr = set()                                           # frontier corners (incl. landings)
    for c, d in bad:
        u = desc(c)[:li(c) + 1]; w = desc(d)[:li(d) + 1]
        for j in range(len(u)):
            for k in range(len(w)):
                z = L.meet[u[j]][w[k]]
                if h[z] <= 2 and (j == 0 or h[L.meet[u[j-1]][w[k]]] > 2) and (k == 0 or h[L.meet[u[j]][w[k-1]]] > 2): fr.add(z)
    PJ = [x for x in Z if h[x] == 2 and sum(le[c][x] for c in cols) >= 2]
    viol = [x for x in PJ if lam(x) is not None and le[lam(x)][x]]
    for c in tbf:
        tags = []
        tags.append('belowFrontierPJ' if any(le[c][z] and z in PJ for z in fr) else '-')
        tags.append('belowViol' if any(le[c][v] for v in viol) else '-')
        tags.append('lamIsViol' if lam(c) in viol else '-')
        tags.append('inK(bad)' if any(c in K[x] for x in badc) else '-')
        cnt[tuple(tags)] += 1
    print(f"|L| {n} bad {bad} TbFail {tbf} lam {[(c, lam(c)) for c in cols]} viol {viol} frontier {sorted(fr)}")
for k, v in cnt.most_common(): print(v, k)
