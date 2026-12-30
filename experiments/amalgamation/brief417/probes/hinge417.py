"""brief417 hinge417.py (bank replay / samples): for the stored cycle set S, per internal edge p -> c with j = lam_p v lam_c,
T = hingeTop(bot, lam_p, lam_c) = least F(bot,.)-prefixed point above j. Reports whether some y in R_1 has T <= a(y)
(HingeTopRoute: the hub hinge's top is a post-fixed point of a flat row) and whether some y in R_1 has j <= a(y) (ARoute)."""
import sys
exec(open(__file__.replace('hinge417.py', 'vrf417.py')).read().split("print('lattice ok")[0])
S = d.get('S') or []
res = []
for p in S:
    for c in S:
        if not edge(p, c): continue
        j = JN[lam[p]][lam[c]]
        cands = [T for T in range(n) if le[j][T] and le[F[bot][T]][T]]
        T = [t for t in cands if all(le[t][u] for u in cands)][0]
        res.append((p, c, j, T, h[T], any(le[T][A[y]] for y in R[1]), any(le[j][A[y]] for y in R[1])))
print(sys.argv[1].split('/')[-1], 'HU1', HU(1), 'edges', len(res), ' HingeTopRoute some/all:', any(r[5] for r in res), all(r[5] for r in res),
      ' ARoute some/all:', any(r[6] for r in res), all(r[6] for r in res), ' T heights', sorted(set(r[4] for r in res)))
