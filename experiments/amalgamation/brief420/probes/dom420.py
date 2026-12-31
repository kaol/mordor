"""SAMPLES ONLY: generalized cycle-atom lemma.  For a simple cycle C of S and y, T_y = least F(y,.)-prefixed point above
J_C.  DOM(y): every edge atom m_i has F(m_i, T_y) <= F(y, T_y).  Hand claim (distributive, non-constant atoms):
DOM(y) => J_C <= a(y).  Question: does some FLAT y satisfy DOM for some cycle?  Also counts flat y with J_C <= a(y)."""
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
    seen.add(key); L = M(d); le, F = L.le, L.F
    adj = {c: [e for e in L.edges_from(c) if e in L.S] for c in L.S}
    flat = [y for y in range(L.n) if L.flat(y)]
    md = mw = False
    for C in simple_cycles(sorted(L.S), adj):
        ms = [L.meet(C[i - 1], C[i]) for i in range(len(C))]
        J = L.bot
        for c in C: J = L.join(J, L.lam(c))
        for y in flat:
            pre = [z for z in range(L.n) if le[J][z] and le[F[y][z]][z]]
            T = next(z for z in pre if all(le[z][w] for w in pre))
            dom = all(le[F[x][T]][F[y][T]] for x in ms)
            win = le[J][L.a(y)]
            if dom: assert win, (p, C, y)
            md |= dom; mw |= win
    bump('models'); bump('some flat y with DOM' if md else 'no flat DOM'); bump('some flat y with J_C <= a(y)' if mw else 'no flat J_C witness')
print(st)
