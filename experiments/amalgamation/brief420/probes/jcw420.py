"""SAMPLES/REPLAY: models with no flat y having J_C <= a(y) for a simple cycle C inside S; for those, check every simple
cycle of the WHOLE row graph (lib420).  Prints the model name and whether the global form holds."""
import json, sys, hashlib
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief420/probes')
from lib420 import M
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from cyc420 import simple_cycles
paths = json.load(open('/home/user/mordor/experiments/amalgamation/brief420/runs/hu1models.json'))
seen = set()
def wit(L, cyc, flat):
    for C in cyc:
        J = L.bot
        for c in C: J = L.join(J, L.lam(c))
        if any(L.le[J][L.a(y)] for y in flat): return True
    return False
for p in paths:
    d = json.load(open(p)); d = d[0] if isinstance(d, list) else d
    key = hashlib.md5(json.dumps([d['sets'], d['F'], sorted(d['S'])]).encode()).hexdigest()
    if key in seen: continue
    seen.add(key); L = M(d)
    flat = [y for y in range(L.n) if L.flat(y)]
    cS = simple_cycles(sorted(L.S), {c: [e for e in L.edges_from(c) if e in L.S] for c in L.S})
    if wit(L, cS, flat): continue
    rows = L.rows(); cA = simple_cycles(sorted(rows), {c: L.edges_from(c) for c in rows})
    print(p.split('/')[-1], 'n', L.n, 'cycles in S', len(cS), 'cycles overall', len(cA), 'global J_C-witness:', wit(L, cA, flat),
          'edge D2 holds:', any(any(L.le[L.join(L.lam(a), L.lam(b))][L.a(y)] for y in flat) for a, b in L.internal_edges()))
