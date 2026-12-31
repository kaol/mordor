"""SAMPLES ONLY: for each simple cycle C of S: s_C in R_1 / R_2 (a-route, b-route) / R_3; h(s_C); is J_C <= a(s_C)."""
import json, sys, hashlib
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief420/probes')
from lib420 import M
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from cyc420 import simple_cycles
paths = json.load(open('/home/user/mordor/experiments/amalgamation/brief420/runs/hu1models.json'))
seen = set(); st = {}
def bump(k): st[k] = st.get(k, 0) + 1
for p in paths:
    d = json.load(open(p)); d = d[0] if isinstance(d, list) else d
    key = hashlib.md5(json.dumps([d['sets'], d['F'], sorted(d['S'])]).encode()).hexdigest()
    if key in seen: continue
    seen.add(key); L = M(d); le, F, h = L.le, L.F, L.h
    R = L.stages(3)
    adj = {c: [e for e in L.edges_from(c) if e in L.S] for c in L.S}
    cyc = simple_cycles(sorted(L.S), adj)
    best = 9
    for C in cyc:
        ms = [L.meet(C[i - 1], C[i]) for i in range(len(C))]
        s = L.bot
        for x in ms: s = L.join(s, x)
        J = L.bot
        for c in C: J = L.join(J, L.lam(c))
        assert le[J][L.a(s)]
        lvl = next((i for i in range(4) if s in R[i]), 4)
        best = min(best, lvl)
        aroute = any(le[s][L.a(y)] for y in R[1]); broute = L.b(s) in R[1]
        bump(f'cycle: s_C in R_{lvl}' if lvl < 4 else 'cycle: s_C not in R_3')
        if lvl == 2: bump('  via a-route' if aroute else ('  via b-route' if broute else '  via down of R1?'))
    bump(f'model: best s_C level {best}')
    R3t = max(h[z] for z in R[3]) <= 3
    if R3t: bump('model with R_3 tight (should not exist)')
print(st)
