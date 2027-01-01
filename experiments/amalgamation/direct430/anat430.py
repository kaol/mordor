"""§34.3z⁴³⁰ SAMPLES ONLY: anatomy of TopCore witnesses on stored HU_1 models with J_C = top."""
import json, sys, glob
from collections import Counter
sys.path.insert(0, '.')
from vrf405 import load
st = Counter(); nm = 0
fs = sorted(glob.glob('../bank/s42*.json')) + ['../direct429/t_SC+JTOP+HU1+JSF_72.json']
for fn in fs:
    try:
        m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
        if not m.get('S'): continue
        L = load(m)
    except Exception: continue
    F, le, h, n, bot, top = L['F'], L['le'], L['h'], L['n'], L['bot'], L['top']
    def jn(x, y):
        ub = [z for z in range(n) if le[x][z] and le[y][z]]; return next(z for z in ub if all(le[z][w] for w in ub))
    def mt(x, y):
        lb = [z for z in range(n) if le[z][x] and le[z][y]]; return next(z for z in lb if all(le[w][z] for w in lb))
    def lam(q):
        w = top
        while h[w] > 3: w = F[q][w]
        return w
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    def b(y):
        w = bot
        while F[w][y] != w: w = F[w][y]
        return w
    S = m['S']; J = bot
    for c in S: J = jn(J, lam(c))
    if J != top: continue
    if not all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n) if h[B] >= 4 and le[s][B]): continue
    nm += 1
    u = F[bot][top]
    flat = [z for z in range(n) if le[z][a(bot)] or F[bot][z] == bot]
    wit = [z for z in flat if F[a(z)][top] == top]
    st['h(u)=%d' % h[u]] += 1
    st['u flat'] += u in flat
    st['F(u,top)=top'] += F[u][top] == top
    st['some witness z <= u'] += any(le[z][u] for z in wit)
    st['every flat z <= u is a witness'] += all(z in wit for z in flat if le[z][u])
    st['some witness with a(z) >= u'] += any(le[u][a(z)] for z in wit)
    st['some witness z with b(z) = bot (z in b^-1 bot)'] += any(b(z) == bot for z in wit)
    st['some witness is an atom'] += any(h[z] == 1 for z in wit)
    st['some witness of height 2'] += any(h[z] == 2 for z in wit)
    st['some witness z with F(bot,z)=bot, z maximal flat'] += any(all(w in flat if False else not (le[z][w] and w != z and w in flat) for w in range(n)) for z in wit)
    st['F(z,top)=top for some flat z (z itself)'] += any(F[z][top] == top for z in flat)
    st['a(u) = u'] += a(u) == u
    st['some flat z <= u with a(z) >= u'] += any(le[z][u] and le[u][a(z)] for z in flat)
    st['F(bot,u) = bot'] += F[bot][u] == bot
    # u's lines: is u above a row of S? below?
    st['u >= some row of S'] += any(le[c][u] for c in S)
    st['u <= some line of S'] += any(le[u][lam(c)] for c in S)
    st['some atom t <= u with F(t,top)=top'] += any(h[t] == 1 and le[t][u] and F[t][top] == top for t in range(n))
    st['some flat z: a(z) = top'] += any(a(z) == top for z in flat)
print('models', nm)
for k, v in sorted(st.items()): print(v, k)
