#!/usr/bin/env python3
"""brief407 nm407.py: NON-modular lattices with change edges (rows whose meet is bot and whose join has height 3).

All generic corpora on which TraceJBridge(2) was run (gen28, gl_U8_R4_s3, gl_U8_R2_s1, gl_U8_R2_s1_down48) are rings
of sets (union- and intersection-closed, hence distributive). In a modular lattice two height-2 rows c, e with
h(c v e) = 3 have h(c ^ e) = 1, so every edge meet is an atom and change edges (c ^ e = bot) cannot occur there.
This generator makes closure systems (intersection-closed only; join = closure of the union) on points 1..U from
  skeleton 'ch3': rows 12, 34, 56 with lines 1234, 3456, 1256 (a 3-cycle of change edges: 12 -> 34 -> 56 -> 12),
  skeleton 'mix': the generic triangle rows 13 14 12 25 23 36 with lines 134 124 125 235 236 136 PLUS the change rows
           78? no: 47, 58 with lines 1247? (see SKEL), giving cycles that mix atom-meet and change edges,
plus R random subsets (seeded), closed under intersection, with top = {1..U}. Heights are longest chains; a lattice is
kept only if every skeleton row has height 2 and every skeleton line height 3.
usage: nm407.py out.json SKEL U R seed
"""
import json, random, sys

out, skel, U, R, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
rng = random.Random(seed)
S = lambda s: frozenset(int(ch) for ch in s)
SK = {
    'ch3': (['12', '34', '56'], ['1234', '3456', '1256'], ['1', '2', '3', '4', '5', '6']),
    'ch4': (['12', '34', '56', '78'], ['1234', '3456', '5678', '1278'], [str(i) for i in range(1, 9)]),
    # ch3 plus a closed J0 = 123456 (height 4) and a chain J0 < 1234567 < top, so that J != top is possible
    'ch3J': (['12', '34', '56'], ['1234', '3456', '1256'], ['1', '2', '3', '4', '5', '6']),


}
rows, lines, atoms = SK[skel]
TOP = frozenset(range(1, U + 1))
gens = {frozenset(), TOP} | {S(x) for x in rows + lines + atoms}
if skel == 'ch3J': gens |= {S('123456'), S('1234567')}
for _ in range(R):
    if skel == 'ch3J':   # unions of skeleton rows / atoms plus extra points: keeps the skeleton heights
        blocks = [S('12'), S('34'), S('56')]
        g = frozenset().union(*[b for b in blocks if rng.random() < 0.3]) | frozenset(e for e in range(7, U + 1) if rng.random() < 0.5)
        gens.add(g)
    else:
        gens.add(frozenset(e for e in range(1, U + 1) if rng.random() < 0.5))
L = set(gens)
ch = True
while ch:
    ch = False
    for x in list(L):
        for y in list(L):
            z = x & y
            if z not in L: L.add(z); ch = True
L = sorted(L, key=lambda s: (len(s), sorted(s)))
idx = {s: i for i, s in enumerate(L)}
n = len(L)
le = [[L[i] <= L[j] for j in range(n)] for i in range(n)]
h = [0] * n
for j in range(n):
    h[j] = max([h[i] + 1 for i in range(j) if le[i][j] and L[i] != L[j]] or [0])
ok = all(h[idx[S(r)]] == 2 for r in rows) and all(h[idx[S(l)]] == 3 for l in lines) and all(h[idx[S(a)]] == 1 for a in atoms)
sets = [sum(1 << (e - 1) for e in s) for s in L]
print(out, 'n =', n, 'height', h[-1], 'skeleton heights ok' if ok else 'SKELETON BROKEN', flush=True)
if ok:
    json.dump(dict(sets=sets, k=2, S=[idx[S(r)] for r in rows], source=f'brief407 nm407.py {skel} U={U} R={R} seed={seed}',
                   H=h[-1]), open(out, 'w'))
