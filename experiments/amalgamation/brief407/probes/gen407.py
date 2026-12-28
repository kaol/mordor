"""brief407 gen407.py: scan closure-system lattices (tight_probe 'closure n m sd cnt') for NON-modular lattices with
change-edge potential at k = 2: two height-2 elements c, e with c meet e = bot and h(c join e) = 3. Writes the selected
lattices as {'sets': ...} JSON files. usage: gen407.py n m sd cnt nmin nmax"""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from tight_probe import lattices
n0, m, sd, cnt, nmin, nmax = (int(a) for a in sys.argv[1:7])
for i, L in enumerate(lattices(['closure', str(n0), str(m), str(sd), str(cnt)])):
    if not (nmin <= L.n <= nmax) or L.height < 6: continue
    h = L.rank; r2 = [x for x in range(L.n) if h[x] == 2]
    ch = [(c, e) for c in r2 for e in r2 if c < e and L.meet[c][e] == 0 and h[L.join[c][e]] == 3]
    mod = sum(1 for x in range(L.n) for y in range(L.n) if h[L.join[x][y]] + h[L.meet[x][y]] != h[x] + h[y])
    width = max(sum(1 for x in range(L.n) if h[x] == r) for r in range(L.height + 1))
    print(f'closure {n0} {m} {sd} {cnt} #{i}: n={L.n} H={L.height} width={width} change-pairs={len(ch)} nonmodular-pairs={mod}', flush=True)
    if ch: json.dump({'sets': L.S}, open(f'nm_c{n0}_{m}_{sd}_{i}.json', 'w'))
