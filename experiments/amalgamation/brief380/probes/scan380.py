"""brief380 scan380.py (structure only, no SAT, not evidence): candidate k = 3 room corpora. For closure 7 m sd cnt
lattices, list those with height H >= 7 and n <= NMAX, with the number of elements per height. At k = 3 rows have
height 3, lines height 4, high columns height >= 5; an edge join of two lines has height >= 5, so a join strictly
below the coatoms needs H >= 7 (on #11, H = 6, every edge join is a coatom or ⊤, which is why join and line could not
be separated there). Indicator printed: n5 = number of height-5 elements that are not coatoms (proper places for a
join), n3/n4 (rows/lines), width = max per height.
usage: python3 scan380.py NMAX spec... e.g. 72 'closure 7 14 10 20' 'closure 7 18 10 20'"""
import sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from tight_probe import lattices
NMAX = int(sys.argv[1])
for spec in sys.argv[2:]:
    for i, L in enumerate(lattices(spec.split())):
        if L.height < 7 or L.n > NMAX: continue
        h = L.rank; top = L.top; ph = [sum(1 for x in range(L.n) if h[x] == j) for j in range(L.height + 1)]
        coat = {x for x in range(L.n) if x != top and all(y in (x, top) for y in range(L.n) if L.le[x][y])}
        n5 = sum(1 for x in range(L.n) if h[x] == 5 and x not in coat)
        print(f'{spec} #{i}: n={L.n} H={L.height} per-height={ph} width={max(ph)} coatoms={len(coat)} n5(non-coatom)={n5}', flush=True)
