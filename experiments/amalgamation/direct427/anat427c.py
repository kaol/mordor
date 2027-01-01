"""§34.3z⁴²⁷ SAMPLES ONLY: PreDom over ALL rising flat z (not only witnesses / maximal) and all cycle edge atoms m:
F(m,T_y) <= T_y  ->  m v F(m,T_y) <= F(y,T_y), y = a(z).  Also over all y in R_2 with y <= F(y,T_y)."""
import json, sys, glob, itertools
sys.path.insert(0, '.')
from vrf405 import load
from collections import Counter
st = Counter(); ex = []
for fn in sorted(glob.glob('../bank/s42[0-6]_*.json')):
    m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
    try: L = load(m)
    except Exception: continue
    F, le, h, n, R, a, lam, jn, bot = L['F'], L['le'], L['h'], L['n'], L['R'], L['a'], L['lam'], L['join'], L['bot']
    sets = m['sets']; E = L['E']
    if not all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n) if h[B] >= 4 and le[s][B]): continue
    S = m['S']; sig = {int(k): v for k, v in m['sigma'].items()} if 'sigma' in m else None
    if sig is None:
        for perm in itertools.permutations(S[1:]):
            o = [S[0]] + list(perm)
            if all(o[(i + 1) % len(o)] in E[o[i]] for i in range(len(o))): sig = {o[i]: o[(i + 1) % len(o)] for i in range(len(o))}; break
    if sig is None: continue
    cyc = [S[0]]
    while sig[cyc[-1]] != cyc[0]: cyc.append(sig[cyc[-1]])
    if sorted(cyc) != sorted(S): continue
    meet = lambda x, y: next(z for z in range(n) if sets[z] == (sets[x] & sets[y]))
    N = len(cyc); at = [meet(cyc[i], cyc[(i + 1) % N]) for i in range(N)]
    J = bot
    for c in cyc: J = jn(J, lam(c))
    def T(y):
        e = jn(J, y); ps = [w for w in range(n) if le[e][w] and le[F[y][w]][w]]
        return [w for w in ps if all(le[w][u] for u in ps)][0]
    st['models'] += 1
    for kind, ys in (('rising max a(z)', [a(z) for z in R[1] if le[z][a(z)] and not any(w in R[1] and w != z and le[z][w] for w in range(n))]), ('rising a(z) != bot', [a(z) for z in R[1] if le[z][a(z)] and a(z) != bot])):
        bad = 0
        for y in set(ys):
            t = T(y); g = F[y][t]
            for mi in set(at):
                if le[F[mi][t]][t]:
                    st[kind + ' pairs'] += 1
                    if not le[jn(mi, F[mi][t])][g]:
                        bad += 1; st[kind + ' PreDom FAILS'] += 1
                        if len(ex) < 4: ex.append((fn.split('/')[-1][:40], kind, y, mi, t))
        st[kind + ' models with a failure'] += bad > 0
for k, v in sorted(st.items()): print(v, k)
print(ex)
