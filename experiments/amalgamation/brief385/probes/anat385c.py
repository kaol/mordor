"""brief385 anat385c.py (samples only / exact on the fixed model): per stored k = 2 model and per simple cycle C
(rows of the trace-HT set S if nonempty, else all cycles): JoinTop (⋁ lines = ⊤), T_u = least F_u-prefixed element
above the lines (HubPrefixTop: T_u = ⊤), A = gfp(y ↦ F(u,y) ⊔ u), trace atoms with F(t,⊤) (TraceAtomFull), lines
full / flat counts."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief385/probes')
from anat385 import analyse
for fn in sys.argv[1:]:
    m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
    out, (n, le, meet, join, h, top, F, X, E, lam, u, W, tr, HTup) = analyse(m, fn.split('/')[-1], verbose=False)
    A = top
    while True:
        A2 = join[F[u][A]][u]
        if A2 == A: break
        A = A2
    V = out['S'] or out['Sall']
    cyc = []
    def dfs(s0, path):
        for e in E[path[-1]]:
            if e == s0 and len(path) > 2: cyc.append(list(path))
            elif e > s0 and e not in path and e in V and len(cyc) < 3000: dfs(s0, path + [e])
    for s0 in V: dfs(s0, [s0])
    res = []
    for cy in cyc:
        J = 0
        for c in cy: J = join[J][lam(c)]
        Tu = min([T for T in range(n) if le[J][T] and le[F[u][T]][T]], key=lambda T: h[T])
        Tq = [T for T in range(n) if le[J][T] and le[F[u][T]][T] and T != top]
        tas = sorted({t for c in cy for t in tr(c)})
        res.append((len(cy), J == top, not Tq, all(le[lam(c)][A] for c in cy), [F[t][top] for t in tas],
                    sum(F[lam(c)][top] == top for c in cy), sum(F[0][lam(c)] == 0 for c in cy), all(HTup(t) for t in tas)))
    traceHTcyc = [r for r in res if r[-1]]
    print(fn.split('/')[-1], 'u', u, 'h', h[u], 'flat', F[0][u] == 0, 'p=F(⊥,u)', F[0][u], 'W', W, 'A', A, 'h', h[A], '#cycles', len(res),
          '#trace-HT cycles', len(traceHTcyc))
    print('   JoinTop fails on', sum(not r[1] for r in res), '| HubPrefixTop fails on', sum(not r[2] for r in res),
          '| lines<=A on', sum(r[3] for r in res), '| among trace-HT cycles: JoinTop fails', sum(not r[1] for r in traceHTcyc),
          'HubPrefixTop fails', sum(not r[2] for r in traceHTcyc))
    print('   trace atoms F(t,⊤) (first 3 cycles):', [r[4] for r in res[:3]], '| (len, #full lines, #flat lines):', sorted({(r[0], r[5], r[6]) for r in res})[:8])
