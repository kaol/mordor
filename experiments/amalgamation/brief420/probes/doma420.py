"""SAMPLES/REPLAY ONLY.  DOM(y) for a simple cycle C of S: with T_y = least F(y,.)-prefixed point above J_C, every edge
atom m_i has F(m_i, T_y) <= F(y, T_y)  (=> J_C <= a(y) by the generalized cycle-atom lemma).
  DOM_A: some flat z with DOM(z) or DOM(a(z)).   DOM_2: some y in R_2 with DOM(y).  Per cycle; all cycles of S."""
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
    seen.add(key); L = M(d); le, F = L.le, L.F; R = L.stages(2)
    A = [L.a(y) for y in range(L.n)]; flat = sorted(R[1])
    okA = ok2 = True
    for C in simple_cycles(sorted(L.S), {c: [e for e in L.edges_from(c) if e in L.S] for c in L.S}):
        ms = [L.meet(C[i - 1], C[i]) for i in range(len(C))]
        J = L.bot
        for c in C: J = L.join(J, L.lam(c))
        def dom(y):
            pre = [z for z in range(L.n) if le[J][z] and le[F[y][z]][z]]
            T = next(z for z in pre if all(le[z][w] for w in pre))
            r = all(le[F[x][T]][F[y][T]] for x in ms)
            if r: assert le[J][A[y]]
            return r
        okA &= any(dom(z) or dom(A[z]) for z in flat)
        ok2 &= any(dom(y) for y in R[2])
    bump('models'); bump('DOM_A ' + ('holds' if okA else 'fails')); bump('DOM_2 ' + ('holds' if ok2 else 'fails'))
print(st)
