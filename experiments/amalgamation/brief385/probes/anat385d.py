"""brief385 anat385d.py (samples): in stored relaxed models, where the HT failures at trace atoms sit: column B
vs W = F(u,⊤), vs the cycle lines, vs F(W,⊤); bridges; p = F(⊥,u) and the pin (p,u)."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief385/probes')
from anat385 import analyse
for fn in sys.argv[1:]:
    m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
    out, (n, le, meet, join, h, top, F, X, E, lam, u, W, tr, HTup) = analyse(m, fn.split('/')[-1], verbose=False)
    V = out['Sall']; lines = sorted({lam(c) for c in V})
    tas = sorted({t for c in V for t in tr(c)})
    fails = [(t, B) for t in tas for B in range(n) if h[B] >= 4 and le[t][B] and le[F[t][B]][t]]
    br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
    p = F[0][u]
    print(fn.split('/')[-1], 'u', u, 'h', h[u], 'W', W, 'hW', h[W], 'F(W,⊤)', F[W][top], 'p', p, 'h(p)', h[p], 'pin(p,u)', h[u] >= 4 and le[F[p][u]][p], 'bridges', br[:10])
    print('   trace-atom HT failures (t,B, B<=W, B above a line, B<=F(W,top)):', [(t, B, int(le[B][W]), int(any(le[l][B] for l in lines)), int(le[B][F[W][top]])) for t, B in fails][:14])
