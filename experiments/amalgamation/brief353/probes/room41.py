"""room41.py (brief run 41): ROOM check for NoClosedCycle_k, no SAT, order only.  For each corpus lattice and level k,
counts TRIANGLES at levels k, k+1: distinct x, y, z of height k whose pairwise joins have height k+1 and are pairwise
distinct (the smallest anatomy of a closed cycle of length 3; length 2 is excluded by heights, exitUp_no_twoCycle).
  python3 room41.py k CORPUS..."""
import sys, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from tight_probe import lattices
k = int(sys.argv[1]); rest = sys.argv[2:]
for idx, L in enumerate(lattices(rest)):
    h = L.rank; jn = L.join; n = L.n
    P = [x for x in range(n) if h[x] == k]; W1 = sum(1 for x in range(n) if h[x] == k + 1)
    tri = 0
    for x, y, z in itertools.combinations(P, 3):
        a, b, c = jn[x][y], jn[y][z], jn[z][x]
        if h[a] == h[b] == h[c] == k + 1 and len({a, b, c}) == 3: tri += 1
    print(f'  #{idx} n={n} H={L.height} width@k={len(P)} width@k+1={W1} triangles={tri}', flush=True)
