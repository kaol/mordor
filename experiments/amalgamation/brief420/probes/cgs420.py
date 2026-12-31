"""SAMPLES/REPLAY ONLY.  CGS (CycleGfpStage): every simple cycle C in S has y in R_2 with J_C <= a(y).
   CGS_some: some simple cycle C in S has such y.   CGS1: the same with y in R_1 (mutant).
   Also: where the witness sits: y <= a(z), z flat ('a') ; b(y) flat ('b') ; y flat ('1')."""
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
    seen.add(key); L = M(d); le, h = L.le, L.h; R = L.stages(2)
    A = [L.a(y) for y in range(L.n)]
    allc = True; somec = False; some1 = False; kinds = set()
    for C in simple_cycles(sorted(L.S), {c: [e for e in L.edges_from(c) if e in L.S] for c in L.S}):
        J = L.bot
        for c in C: J = L.join(J, L.lam(c))
        W = [y for y in R[2] if le[J][A[y]]]
        allc &= bool(W); somec |= bool(W); some1 |= any(y in R[1] for y in W)
        for y in W:
            kinds.add('1' if y in R[1] else ('a' if any(le[y][A[z]] for z in R[1]) else 'b/other'))
    bump('models')
    for k, v in (('CGS', allc), ('CGS_some', somec), ('CGS1_some', some1)): bump(k + (' holds' if v else ' fails'))
    if not allc: print('  CGS fails:', p.split('/')[-1], 'top in R2', L.top in R[2])
    bump('kinds ' + ''.join(sorted(kinds)))
print(st)
