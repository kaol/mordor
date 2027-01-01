#!/usr/bin/env python3
"""brief410 gen410.py: random closure systems (intersection-closed families of subsets of {1..U} containing the empty set
and the full set; join = closure of the union), i.e. arbitrary finite lattices, typically NON-modular.
usage: gen410.py OUT.json U R seed [nmax] [skeleton]   -- skeleton 'tri': forces the change triangle rows 12,34,56 with
lines 1234,3456,1256 (as in brief407 nm407 'ch3') plus R random generators of size 2..U-1;
skeleton 'm3': atoms 1..6 with blocks {1,2,3}, {4,5,6} of height 2 (three atoms below each), a random generator meeting a
block in two points is completed to the whole block."""
import json, random, sys
out, U, R, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
nmax = int(sys.argv[5]) if len(sys.argv) > 5 else 80
skel = sys.argv[6] if len(sys.argv) > 6 else ''
rng = random.Random(seed)
TOP = frozenset(range(1, U + 1))
gens = {frozenset(), TOP}
if skel == 'tri':
    for s in ['1', '2', '3', '4', '5', '6', '12', '34', '56', '1234', '3456', '1256']: gens.add(frozenset(int(c) for c in s))
if skel == 'm3':   # rows with three atoms: {1},{2},{3} closed, no pair closed below {1,2,3}; same for {4},{5},{6}
    for g in ['1', '2', '3', '4', '5', '6', '123', '456']: gens.add(frozenset(int(c) for c in g))
for _ in range(R):
    k = rng.randint(2, U - 1)
    gens.add(frozenset(rng.sample(range(1, U + 1), k)))
if skel == 'm3':
    blocks = [frozenset({1, 2, 3}), frozenset({4, 5, 6})]
    gens = {frozenset(g.union(*[b for b in blocks if len(g & b) == 2])) for g in gens}
L = set(gens)
ch = True
while ch:
    ch = False
    for x in list(L):
        for y in list(L):
            z = x & y
            if z not in L: L.add(z); ch = True
L = sorted(L, key=lambda s: (len(s), sorted(s)))
n = len(L)
le = [[L[i] <= L[j] for j in range(n)] for i in range(n)]
h = [0] * n
for j in range(n): h[j] = max([h[i] + 1 for i in range(j) if le[i][j] and i != j] or [0])
def join(i, j):
    ub = [k for k in range(n) if le[i][k] and le[j][k]]
    return min(ub, key=lambda k: len(L[k]))
def meet(i, j): return L.index(L[i] & L[j])
mod = all(join(x, meet(y, z)) == meet(join(x, y), z) for x in range(n) for y in range(n) for z in range(n) if le[x][z]) if n <= 60 else None
w = max(sum(1 for i in range(n) if h[i] == r) for r in range(h[-1] + 1))
print(out, 'n', n, 'H', h[-1], 'width', w, 'modular', mod, flush=True)
if n <= nmax:
    json.dump(dict(sets=[sum(1 << (e - 1) for e in s) for s in L], k=2, H=h[-1], source=f'brief410 gen410 U={U} R={R} seed={seed} {skel}'), open(out, 'w'))
