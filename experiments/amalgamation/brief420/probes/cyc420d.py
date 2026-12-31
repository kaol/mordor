"""SAMPLES ONLY: when s_C is not flat, which flat y have s_C <= a(y)?  Relation of y to the cycle rows/atoms."""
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
    adj = {c: [e for e in L.edges_from(c) if e in L.S] for c in L.S}
    for C in simple_cycles(sorted(L.S), adj):
        ms = [L.meet(C[i - 1], C[i]) for i in range(len(C))]
        s = L.bot
        for x in ms: s = L.join(s, x)
        if L.flat(s): continue
        W = [y for y in range(L.n) if L.flat(y) and le[s][L.a(y)]]
        Wmin = [y for y in W if not any(le[z][y] and z != y for z in W)]
        rowsC = set(C); atoms = set(ms)
        desc = []
        for y in Wmin:
            tags = []
            if y in rowsC: tags.append('row')
            if y in atoms: tags.append('atom')
            if any(L.lam(c) == y for c in C): tags.append('line')
            if le[y][s]: tags.append('<=s')
            if any(le[y][c] for c in C): tags.append('<=row')
            na = sum(1 for x in atoms if le[x][y]); tags.append(f'{na}atoms')
            tags.append(f'h{h[y]}'); tags.append(f'h(a)={h[L.a(y)]}')
            desc.append((y, tags))
        print(p.split('/')[-1][:38], 'h(s)', h[s], 'F(bot,s)', F[L.bot][s], 'Wmin', desc[:5])
        if any(le[y][s] for y in Wmin): bump('a witness below s_C')
        if any(h[L.a(y)] >= 4 for y in W): bump('a witness with high a(y)')
        bump('nonflat s')
print(st)
