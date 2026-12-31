"""SAMPLES/REPLAY ONLY.  FGB: some simple cycle C in S has a flat y <= s_C (join of C's edge atoms) with h(a(y)) >= 4.
   FGBA: same with y a join of some of C's edge atoms.  FG: some flat y with h(a(y)) >= 4 (FlatGfp)."""
import json, sys, hashlib, itertools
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
    seen.add(key); L = M(d); le, h = L.le, L.h
    flat = [y for y in range(L.n) if L.flat(y)]; hi = {y: h[L.a(y)] >= 4 for y in flat}
    fg = any(hi.values()); fgb = fgba = False
    for C in simple_cycles(sorted(L.S), {c: [e for e in L.edges_from(c) if e in L.S] for c in L.S}):
        ms = sorted({L.meet(C[i - 1], C[i]) for i in range(len(C))})
        s = L.bot
        for x in ms: s = L.join(s, x)
        if any(hi[y] and le[y][s] for y in flat): fgb = True
        for r in range(1, len(ms) + 1):
            for sub in itertools.combinations(ms, r):
                y = L.bot
                for x in sub: y = L.join(y, x)
                if y in hi and hi[y]: fgba = True
    bump('models')
    for k, v in (('FG', fg), ('FGB', fgb), ('FGBA', fgba)): bump(k + (' holds' if v else ' fails'))
    if not fgb: print('  FGB fails:', p.split('/')[-1])
print(st)
