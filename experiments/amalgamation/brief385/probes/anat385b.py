"""brief385 anat385b.py: per-simple-cycle anatomy (samples only): traces c ⊓ u, edge meets, which edges have
trace-atom meets, the column-⊤ ascent, good rows (trace HT) in relaxed models, and HT failures at trace atoms."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief385/probes')
from anat385 import analyse
for fn in sys.argv[1:]:
    m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
    out, (n, le, meet, join, h, top, F, X, E, lam, u, W, tr, HTup) = analyse(m, fn.split('/')[-1], verbose=False)
    atoms = [t for t in range(n) if h[t] == 1]
    asc = [0]
    while F[asc[-1]][top] != asc[-1] and len(asc) < 10: asc.append(F[asc[-1]][top])
    good = [c for c in X if all(HTup(t) for t in tr(c))]
    badt = {t: [B for B in range(n) if h[B] >= 4 and le[t][B] and le[F[t][B]][t]] for t in atoms if le[t][u]}
    print(fn.split('/')[-1], 'u', u, 'h', h[u], 'W', W, 'asc', asc, 'HU1', out['HU1'], 'good rows', good, 'S', out['S'])
    print('   atoms<=u with HT failure columns:', {t: bs[:8] for t, bs in badt.items() if bs})
    cyc = []
    def dfs(s0, path):
        for e in E[path[-1]]:
            if e == s0 and len(path) > 2: cyc.append(list(path))
            elif e > s0 and e not in path and len(cyc) < 2000: dfs(s0, path + [e])
    V = out['S'] or out['Sall']
    for s0 in V: dfs(s0, [s0])
    cyc = [cy for cy in cyc if all(c in V for c in cy)]
    cyc.sort(key=len)
    for cy in cyc[:3]:
        ed = [(cy[i], cy[(i + 1) % len(cy)]) for i in range(len(cy))]
        print('   cycle', cy, 'lines', [lam(c) for c in cy], 'traces', [meet[c][u] for c in cy], 'h', [h[meet[c][u]] for c in cy],
              'edge meets', [meet[a][b] for a, b in ed], 'trace-meet', [int(h[meet[meet[a][b]][u]] >= 1) for a, b in ed],
              'rows<=W', [int(le[c][W]) for c in cy], 'line flat/full', [(int(F[0][lam(c)] == 0), int(F[lam(c)][top] == top)) for c in cy])
