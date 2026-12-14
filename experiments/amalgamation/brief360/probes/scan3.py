"""brief run 43, scan3.py — corpus scan for k = 3 open-case room (combinatorial only, no SAT): counts chordless cycles
(m >= 4) of height-k points with lines of height k+1 and meet of height <= k-2, per lattice.
usage: python3 scan3.py k MAXM CORPUS..."""
import sys, time
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from tight_probe import lattices
k = int(sys.argv[1]); MAXM = int(sys.argv[2]); rest = sys.argv[3:]
src = open('/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run84/brief/probes/edge.py').read()
exec("def cycles(L):" + src.split("def cycles(L):")[1].split("def solve1(")[0])
t0 = time.time(); tot = 0
for idx, L in enumerate(lattices(rest)):
    if L.height < k + 3: print(f'#{idx} n={L.n} H={L.height} too low'); continue
    cs = cycles(L); op = []
    for cyc in cs:
        s = cyc[0]
        for q in cyc: s = L.meet[s][q]
        if len(cyc) >= 4 and L.rank[s] <= k - 2: op.append((len(cyc), L.rank[s]))
    tot += len(op)
    print(f'#{idx} n={L.n} H={L.height} cycles={len(cs)} open-shape={len(op)} {sorted(set(op))} {time.time()-t0:.0f}s', flush=True)
print('TOTAL open-shape', tot)
