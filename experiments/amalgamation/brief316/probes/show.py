import sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pin_check import profile, ss
fn, i = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 0
Ms = json.load(open(fn)); Ms = Ms if isinstance(Ms, list) else [Ms]; mm = Ms[i]
F = json.loads(mm['F']) if isinstance(mm['F'], str) else mm['F']
L = ss.Lat(mm['sets']); p = profile(mm['sets'], F, L); n, le, h = L.n, L.le, L.rank
print('elements (idx: height, below-atoms):')
for x in range(n): print(f'  {x}: h{h[x]} atoms {[a for a in range(n) if h[a]==1 and le[a][x]]} covers_up {L.covers_up[x]}')
phi = F[0]; print('phi =', phi)
def desc(x):
    z = L.top; s = []
    while z not in s: s.append(z); z = F[x][z]
    return s
Z = [y for y in range(n) if phi[y] == 0]
for x in Z: print(f'  row {x} (h{h[x]}): desc {desc(x)}  lam {p["lamZ"][x]}')
for k in ('cols', 'PJ', 'K', 'bad', 'sinks', 'selfc', 'TbDef', 'DpDef', 'hint', 'closedHint'): print(k, p.get(k))
hi = [y for y in range(n) if h[y] > 2]
for x in Z:
    if x: print(f'  row {x}: F on high cols', {y: F[x][y] for y in hi})
