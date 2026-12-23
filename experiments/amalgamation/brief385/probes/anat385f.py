"""brief385 anat385f.py (samples): for trace atoms t ≠ t' of the trace-HT set (or all cycles), is t ⊔ t' full, and is
F(t,⊤) ⊔ F(t',⊤) = ⊤? Also the change edges' atom pairs."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief385/probes')
from anat385 import analyse
for fn in sys.argv[1:]:
    m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
    out, (n, le, meet, join, h, top, F, X, E, lam, u, W, tr, HTup) = analyse(m, fn.split('/')[-1], verbose=False)
    V = out['S'] or out['Sall']
    tas = sorted({t for c in V for t in tr(c)})
    pairs = [(t, t2, join[t][t2], F[join[t][t2]][top] == top, join[F[t][top]][F[t2][top]] == top) for i, t in enumerate(tas) for t2 in tas[i + 1:]]
    print(fn.split('/')[-1], 'u flat', F[0][u] == 0, 'HU1', out['HU1'], 'trace atoms', tas, '(t,t2,join,join full,images join top):', pairs)
