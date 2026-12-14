"""brief run 43, tripcount.py — combinatorial (no SAT): for every chordless cycle of the open SHAPE (m >= 4, meet height
<= k-2) on a corpus, is there an element below three consecutive rows (two consecutive equal edge meets)?  Cross-checked
against the OPEN configurations printed in run logs (open = single-map abstraction SAT).
usage: python3 tripcount.py k MAXM LOG[,LOG...] CORPUS..."""
import sys, re, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from tight_probe import lattices
k = int(sys.argv[1]); MAXM = int(sys.argv[2]); logs = sys.argv[3].split(','); rest = sys.argv[4:]
src = open('/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run84/brief/probes/edge.py').read()
exec("def cycles(L):" + src.split("def cycles(L):")[1].split("def solve1(")[0])
opened = set()
for lg in logs:
    for line in open(lg):
        mm = re.search(r'#(\d+) n=\d+ H=\d+ cyc=(\[[0-9, ]*\])', line)
        if mm: opened.add((int(mm.group(1)), tuple(eval(mm.group(2)))))
C = collections.Counter()
for idx, L in enumerate(lattices(rest)):
    if L.height < k + 3: continue
    for cyc in cycles(L):
        m = len(cyc); s = cyc[0]
        for q in cyc: s = L.meet[s][q]
        if m < 4 or L.rank[s] > k - 2: continue
        e = [L.meet[cyc[i]][cyc[(i + 1) % m]] for i in range(m)]
        trip = any(e[i] == e[(i + 1) % m] for i in range(m))
        op = (idx, tuple(cyc)) in opened
        C['shape', 'triple' if trip else 'triple-free', 'open' if op else 'not printed (closed1 or not reached)'] += 1
for kk, vv in sorted(C.items()): print(kk, vv)
