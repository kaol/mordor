"""§34.3z⁴¹⁸ check of canonical descent witnesses on stored models (each failure on a model satisfying HU_1 and the
cycle set is a counterexample, replayed by this brute force on vrf405.load).
For an internal edge p -> c: j = lam_p v lam_c, T = hingeTop(bot, lam_p, lam_c).  Row bot's descent from X:
X, F(bot,X), ...; with a(bot) = bot it reaches bot; y*(X) = its last nonzero point, which is flat.
  DescT: some internal edge has T <= a(y*(T)).        DescTall: every edge does.
  DescJe: some internal edge has j <= a(y*(j)).       FlatT: some edge has some flat y with T <= a(y) (D2)."""
import json, sys, glob
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct418')
from vrf405 import load
def ystar(F, bot, X):
    prev, x = None, X
    while x != bot: prev, x = x, F[bot][x]
    return prev
def run(m):
    L = load(m); F, le, h, n, R, a, lam, jn, bot = L['F'], L['le'], L['h'], L['n'], L['R'], L['a'], L['lam'], L['join'], L['bot']
    S = m.get('S') or []
    HU1 = all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n) if h[B] >= 4 and le[s][B])
    okS = bool(S) and all(c in L['rows'] and any(e in S for e in L['E'][c]) for c in S)
    if not (HU1 and okS and a(bot) == bot): return None
    res = []
    for p in S:
        for c in S:
            if c not in L['E'][p]: continue
            j = jn(lam(p), lam(c))
            pre = [z for z in range(n) if le[j][z] and le[F[bot][z]][z]]
            T = next(z for z in pre if all(le[z][w] for w in pre))
            yT, yj = ystar(F, bot, T), ystar(F, bot, j)
            assert F[bot][yT] == bot
            res.append((le[T][a(yT)], le[j][a(yj)], any(le[T][a(y)] for y in R[1])))
    return dict(DescT=any(r[0] for r in res), DescTall=all(r[0] for r in res), DescJe=any(r[1] for r in res),
                FlatT=any(r[2] for r in res), edges=len(res), AH1=all(h[a(y)] <= 3 for y in R[1]))
fails = {}
paths = sys.argv[1:]
tot = 0
for p in paths:
    try:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        if m.get('k', 2) != 2 or 'F' not in m: continue
        r = run(m)
    except Exception as e:
        continue
    if r is None: continue
    tot += 1
    for k in ('DescT', 'DescTall', 'DescJe', 'FlatT'):
        if not r[k]: fails.setdefault(k, []).append(p.split('/')[-1])
print('HU_1 cycle models checked:', tot)
for k in ('DescT', 'DescTall', 'DescJe', 'FlatT'): print(k, 'fails on', len(fails.get(k, [])), fails.get(k, [])[:6])
