"""SAMPLES/REPLAY ONLY.  Per simple cycle C of S:
  CGS_A : some y in R_1 u down a(R_1) with J_C <= a(y)   (a-route only)
  AA    : some flat z with J_C <= a(a(z))               (named: y = a(z), the largest point of down a(z))
  AAs   : some flat z <= s_C with J_C <= a(a(z))"""
import json, sys, hashlib
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief420/probes')
from lib420 import M
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from cyc420 import simple_cycles
paths = json.load(open('/home/user/mordor/experiments/amalgamation/brief420/runs/hu1models.json')) + sys.argv[1:]
seen = set(); st = {}
def bump(k): st[k] = st.get(k, 0) + 1
for p in paths:
    d = json.load(open(p)); d = d[0] if isinstance(d, list) else d
    key = hashlib.md5(json.dumps([d['sets'], d['F'], sorted(d['S'])]).encode()).hexdigest()
    if key in seen: continue
    seen.add(key); L = M(d); le = L.le; R = L.stages(1)
    A = [L.a(y) for y in range(L.n)]; flat = sorted(R[1])
    ok = {'CGS_A': True, 'AA': True, 'AAs': True}
    for C in simple_cycles(sorted(L.S), {c: [e for e in L.edges_from(c) if e in L.S] for c in L.S}):
        J = L.bot; s = L.bot
        for i, c in enumerate(C): J = L.join(J, L.lam(c)); s = L.join(s, L.meet(C[i - 1], c))
        ok['CGS_A'] &= any(le[J][A[y]] for y in range(L.n) if y in R[1] or any(le[y][A[z]] for z in flat))
        ok['AA'] &= any(le[J][A[A[z]]] or le[J][A[z]] for z in flat)
        ok['AAs'] &= any((le[J][A[A[z]]] or le[J][A[z]]) and le[z][s] for z in flat)
    bump('models')
    for k, v in ok.items(): bump(k + (' holds' if v else ' fails'))
print(st)
