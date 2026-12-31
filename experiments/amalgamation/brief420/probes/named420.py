"""SAMPLES ONLY: named candidates built from the CAG fixed point T_C (least F(s_C,.)-prefixed point above J_C):
  NA: y = F(bot, T_C) is flat with high a(y);  NB: y = F(bot, a(s_C));  NC: column-T_C chain: last flat point x of
  bot, F(bot,T), F(x1,T), ... has T <= F(x,T)."""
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
    seen.add(key); L = M(d); le, F, h, bot = L.le, L.F, L.h, L.bot
    res = {'NA': False, 'NB': False, 'NC': False}
    for C in simple_cycles(sorted(L.S), {c: [e for e in L.edges_from(c) if e in L.S] for c in L.S}):
        s = bot
        for i in range(len(C)): s = L.join(s, L.meet(C[i - 1], C[i]))
        J = bot
        for c in C: J = L.join(J, L.lam(c))
        pre = [z for z in range(L.n) if le[J][z] and le[F[s][z]][z]]
        T = next(z for z in pre if all(le[z][w] for w in pre))
        y = F[bot][T]; res['NA'] |= L.flat(y) and h[L.a(y)] >= 4
        y = F[bot][L.a(s)]; res['NB'] |= L.flat(y) and h[L.a(y)] >= 4
        x = bot; last = bot
        while True:
            x2 = F[x][T]
            if x2 == x: break
            x = x2
            if L.flat(x): last = x
        res['NC'] |= le[T][F[last][T]]
    bump('models')
    for k, v in res.items(): bump(k + (' holds' if v else ' fails'))
print(st)
