"""For a model with a cycle set S: every simple directed cycle inside S, with s_C, J_C and stage memberships
(lib420 brute force).  If every cycle of S fails 's_C in R_2', the model refutes the some-cycle form for S."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief420/probes')
from lib420 import M
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from cyc420 import simple_cycles
for p in sys.argv[1:]:
    d = json.load(open(p)); d = d[0] if isinstance(d, list) else d
    L = M(d); R = L.stages(3)
    adj = {c: [e for e in L.edges_from(c) if e in L.S] for c in L.S}
    cyc = simple_cycles(sorted(L.S), adj)
    res = []
    for C in cyc:
        ms = [L.meet(C[i - 1], C[i]) for i in range(len(C))]
        s = L.bot
        for x in ms: s = L.join(s, x)
        J = L.bot
        for c in C: J = L.join(J, L.lam(c))
        res.append((C, s, L.h[s], s in R[1], s in R[2], L.le[J][L.a(s)]))
    print(p.split('/')[-1], 'HU1', L.HU(1), 'cycle set', L.is_cycle_set(), 'cycles in S:', len(cyc),
          'some s_C in R_2:', any(r[4] for r in res))
    for r in res: print('   C', r[0], 's', r[1], 'h', r[2], 'inR1', r[3], 'inR2', r[4], 'CAG', r[5])
