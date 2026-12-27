#!/usr/bin/env python3
"""brief401 gl401.py: generic-triangle lattices (the "Boolean room" corpus of brief run 58).

A lattice = the closure under union and intersection, inside the Boolean lattice of subsets of {1..U}, of
  the generic triangle skeleton of gen401.py (t1 = 1, t2 = 2, t3 = 3, j31 = 13, a = 14, j12 = 12, b = 25, j23 = 23,
  c = 36, its six lines 134 124 125 235 236 136, Pi = 123, P_a = 1234, P_b = 1235, P_c = 1236, the hinge tops
  1245 2356 1346, the run joins 12345 12356 12346, J = 123456, top = {1..U})
plus R random subsets of {1..U} (seeded).  Heights in such a sublattice are cardinalities of the sets on the skeleton
(a maximal chain of singletons-adding steps exists inside it), so the named atoms, rows and lines keep heights 1, 2, 3.
Output: model-style JSON (sets as bitmasks, subset order; roles of the named points; no F), usable with
`tight_probe.lattices(['file', ...])`, abs401.py LAT=..., cc8b.py file ....
usage: gl401.py out.json U R seed
"""
import json
import random
import sys

out, U, R, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
rng = random.Random(seed)
S = lambda s: frozenset(int(ch) for ch in s)
TOP = frozenset(range(1, U + 1))
named = dict(bot=frozenset(), top=TOP, t1=S('1'), t2=S('2'), t3=S('3'), j31=S('13'), a=S('14'), j12=S('12'), b=S('25'),
             j23=S('23'), c=S('36'))
gens = set(named.values()) | {S(x) for x in '134 124 125 235 236 136 123 1234 1235 1236 1245 2356 1346 12345 12356 12346 123456'.split()}
for _ in range(R):
    gens.add(frozenset(e for e in range(1, U + 1) if rng.random() < 0.5))
L = set(gens)
ch = True
while ch:
    ch = False
    for x in list(L):
        for y in list(L):
            for z in (x | y, x & y):
                if z not in L:
                    L.add(z); ch = True
L = sorted(L, key=lambda s: (len(s), sorted(s)))
idx = {s: i for i, s in enumerate(L)}
# heights by longest chain must equal cardinality on the named points
n = len(L)
le = [[L[i] <= L[j] for j in range(n)] for i in range(n)]
h = [0] * n
for j in range(n):
    h[j] = max([h[i] + 1 for i in range(j) if le[i][j] and L[i] != L[j]] or [0])
for nm, s in named.items():
    if nm != 'top':
        assert h[idx[s]] == len(s), (nm, h[idx[s]])
sets = [sum(1 << (e - 1) for e in s) for s in L]
json.dump(dict(sets=sets, roles={nm: idx[s] for nm, s in named.items()}, k=2, S=[idx[named[q]] for q in ('j31', 'a', 'j12', 'b', 'j23', 'c')],
               source=f'brief401 gl401.py U={U} R={R} seed={seed}', H=h[-1]), open(out, 'w'))
print(out, 'n =', n, 'height', h[-1])
