"""Encoding self-test of pin_probe's VH/DD/DDJ/DDP columns: NOT a search.  For stored models (F fixed by unit
assumptions on the b-variables of the rows of height <= 2), SAT under the column's guards must equal the definitional
replay pin_replay.  Rows of height >= 3 are constant top in the encoding, so only models with that property are used."""
import sys, json, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pin_probe as P
from pin_check import ss
A = '/home/user/mordor/experiments/amalgamation/'
files = sys.argv[1:]
done = 0; bad = 0
for fn in files:
    Ms = json.load(open(fn)); Ms = Ms if isinstance(Ms, list) else [Ms]
    for i, m in enumerate(Ms[:4]):
        F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']; L = ss.Lat(m['sets']); h = L.rank
        if any(F[x][y] != L.top for x in range(L.n) if h[x] > 2 for y in range(L.n)): continue
        cols = ['VH', 'DD', 'DDJ', 'DDP']
        need = set().union(*(P.GUARDS[c] for c in cols))
        S, g, readF = P.encode(L, need, None, frozenset())
        V = dict(zip(readF.__code__.co_freevars, (c.cell_contents for c in readF.__closure__)))['V']
        assum = []
        for x in range(L.n):
            if h[x] > 2: continue
            for y in range(L.n):
                for u in range(1, L.n):
                    k = ('b', x, y, u)
                    if k in V: assum.append(V[k] if L.le[u][F[x][y]] else -V[k])
        _, info = P.check(L, F)
        row = []
        for c in cols:
            r = S.solve(assumptions=assum + [g[k] for k in P.GUARDS[c]])
            exp = P.pin_replay(L, F, c, info)
            row.append(f'{c}:{int(r)}/{int(exp)}'); bad += (bool(r) != bool(exp))
        S.delete(); done += 1
        print(os.path.basename(fn), i, 'n', L.n, ' '.join(row), flush=True)
print('models', done, 'mismatches', bad)
