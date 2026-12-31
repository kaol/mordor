"""Stored-model replay (lib420 brute force) of the cycle-atom family on every distinct stored HU_1 cycle model.
For every simple directed cycle C inside S (c_0 -> ... -> c_0), m_i = c_{i-1} meet c_i, s_C = join of the m_i,
J_C = join of the lines of C:
  AJS  (lead)  : s_C in R_2          AJ1 (mutant): s_C in R_1 (flat)        AJJ (mutant): J_C in R_2
  CAG  (proved by hand, distributive): J_C <= a(s_C)
A model REFUTES the for-every-simple-cycle form of a statement if some cycle fails it.  Prints per model the lattice size."""
import json, sys, hashlib
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief420/probes')
from lib420 import M
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from cyc420 import simple_cycles
paths = json.load(open('/home/user/mordor/experiments/amalgamation/brief420/runs/hu1models.json'))
seen = set(); tab = {}
for p in paths:
    d = json.load(open(p)); d = d[0] if isinstance(d, list) else d
    key = hashlib.md5(json.dumps([d['sets'], d['F'], sorted(d['S'])]).encode()).hexdigest()
    if key in seen: continue
    seen.add(key); L = M(d); le = L.le
    R = L.stages(2)
    adj = {c: [e for e in L.edges_from(c) if e in L.S] for c in L.S}
    fails = {'AJS': 0, 'AJ1': 0, 'AJJ': 0, 'CAG': 0}; nc = 0
    for C in simple_cycles(sorted(L.S), adj):
        nc += 1
        ms = [L.meet(C[i - 1], C[i]) for i in range(len(C))]
        s = L.bot
        for x in ms: s = L.join(s, x)
        J = L.bot
        for c in C: J = L.join(J, L.lam(c))
        fails['AJS'] += s not in R[2]; fails['AJ1'] += s not in R[1]; fails['AJJ'] += J not in R[2]
        fails['CAG'] += not le[J][L.a(s)]
    t = tab.setdefault(L.n, {'models': 0, 'AJS': 0, 'AJ1': 0, 'AJJ': 0, 'CAG': 0})
    t['models'] += 1
    for k in fails:
        if fails[k]: t[k] += 1
    if fails['AJJ'] or fails['AJ1']:
        print(f'{p.split("/")[-1]} n={L.n} cycles={nc} fails={fails} top_in_R2={L.top in R[2]}')
print('per lattice size: number of models in which SOME simple cycle fails each statement')
for n in sorted(tab): print(n, tab[n])
