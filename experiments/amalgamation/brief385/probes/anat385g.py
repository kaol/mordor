"""brief385 anat385g.py (exact per stored model): ChangeRowW on every simple cycle (length <= 9) of rows of the
cycle set V (trace-HT core S if nonempty, else the all-rows core): every row whose cycle in-edge p -> c is a change
edge (c ⊓ p ⊓ u = ⊥) lies below W = F(u,⊤). Also: rows not below W, split into change targets and trace-meet targets,
and whether HT holds at the trace atoms of the trace-meet ones. Set form: rows of V with no in-edge from V whose meet
holds a trace atom lie below W."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief385/probes')
from anat385 import analyse
for fn in sys.argv[1:]:
    m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
    out, (n, le, meet, join, h, top, F, X, E, lam, u, W, tr, HTup) = analyse(m, fn.split('/')[-1], verbose=False)
    V = out['S'] or out['Sall']; Vs = set(V)
    cycles = []
    def dfs(s0, path):
        if len(cycles) > 4000: return
        for e in E[path[-1]]:
            if e not in Vs: continue
            if e == s0: cycles.append(list(path))
            elif e > s0 and e not in path and len(path) < 9: dfs(s0, path + [e])
    for s0 in sorted(V): dfs(s0, [s0])
    fail_crw = 0; fail_rw = 0; notW = {'change': 0, 'trace_HT': 0, 'trace_noHT': 0}
    for cy in cycles:
        L = len(cy); bad_c = False; bad_r = False
        for i in range(L):
            p, c = cy[i - 1], cy[i]
            ch = meet[meet[p][c]][u] == 0
            if not le[c][W]:
                bad_r = True
                if ch: bad_c = True; notW['change'] += 1
                else:
                    ts = [t for t in tr(c) if le[t][p]]
                    notW['trace_HT' if any(HTup(t) for t in ts) else 'trace_noHT'] += 1
        fail_crw += bad_c; fail_rw += bad_r
    setfail = [c for c in V if not le[c][W] and not any(c in E[p] and any(le[t][p] for t in tr(c)) for p in V)]
    print(fn.split('/')[-1], 'set-form ChangeRowW failures (rows of V, no trace-meet in-edge from V, not <= W):', setfail, 'HU1', out['HU1'], 'S nonempty', bool(out['S']), 'W', W, 'FullU', W == top, 'cycles', len(cycles),
          'RowsW failing cycles', fail_rw, 'ChangeRowW failing cycles', fail_crw, 'rows not <= W by in-edge kind', notW)
