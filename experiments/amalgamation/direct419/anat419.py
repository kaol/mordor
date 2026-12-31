"""SAMPLES ONLY: for each internal edge p -> c satisfying D2MS, which flat witnesses y >= m (T_m <= a(y)) also satisfy
y <= p v c, y <= lam_p meet lam_c, y <= j, y <= p, y <= c, h(y)."""
import json, sys, collections
sys.path.insert(0, '.')
from vrf405 import load
st = collections.Counter(); nm = 0; pm = collections.Counter()
for path in sys.argv[1:]:
    try:
        m = json.load(open(path)); m = m[0] if isinstance(m, list) else m
        if m.get('k', 2) != 2 or 'F' not in m or not m.get('S'): continue
        L = load(m)
    except Exception: continue
    F, le, h, n, R, a, lam, jn, bot = L['F'], L['le'], L['h'], L['n'], L['R'], L['a'], L['lam'], L['join'], L['bot']
    S, sets = m['S'], m['sets']
    if not all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n) if h[B] >= 4 and le[s][B]): continue
    if a(bot) != bot: continue
    meet = lambda x, y: next(z for z in range(n) if sets[z] == (sets[x] & sets[y]))
    def T(s0, j):
        pre = [z for z in range(n) if le[j][z] and le[F[s0][z]][z]]
        return next(z for z in pre if all(le[z][w] for w in pre))
    nm += 1; permodel = set()
    for p in S:
        for c in S:
            if c not in L['E'][p]: continue
            j = jn(lam(p), lam(c)); mm = meet(p, c); Tm = T(mm, j)
            W = [y for y in R[1] if le[mm][y] and le[Tm][a(y)]]
            if not W: st['edge without D2MS'] += 1; continue
            st['D2MS edge'] += 1
            st['m=bot' if mm == bot else 'm atom'] += 1
            pc = jn(p, c); lm = meet(lam(p), lam(c))
            for name, pred in [('T', lambda y: le[y][Tm]), ('j', lambda y: le[y][j]), ('pc', lambda y: le[y][jn(p, c)])]:
                if any(pred(y) for y in W): permodel.add(name)
            for name, pred in [('y<=p v c', lambda y: le[y][pc]), ('y<=lam_p meet lam_c', lambda y: le[y][lm]),
                               ('y<=j', lambda y: le[y][j]), ('y<=p or y<=c', lambda y: le[y][p] or le[y][c]),
                               ('y<=Tm', lambda y: le[y][Tm]), ('h(y)<=2', lambda y: h[y] <= 2)]:
                if any(pred(y) for y in W): st['some witness ' + name] += 1
    for k in permodel: pm[k] += 1
print('models', nm)
for k in ('T','j','pc'): print('models with some edge whose witness <=', k, ':', pm[k])
for k, v in sorted(st.items()): print(v, k)
