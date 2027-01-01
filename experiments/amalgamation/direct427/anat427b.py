"""§34.3z⁴²⁷ SAMPLES ONLY: for each banked HU_1 simple-cycle model and each rising maximal flat z that is an HDX witness,
classify the cycle's edge atoms m_i: below a(z) / dominated outside a(z) / not dominated; and for the missing rows
(c_{i+1} not below a(z)) whether m_i is dominated (HXM)."""
import json, sys, glob, itertools
sys.path.insert(0, '.')
from vrf405 import load
from collections import Counter
st = Counter()
for fn in sorted(glob.glob('../bank/s42[0-6]_*.json')) + sys.argv[1:]:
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
    mx = [z for z in R[1] if le[z][a(z)] and not any(w in R[1] and w != z and le[z][w] for w in range(n))]
    st['models'] += 1
    anyM = False
    for z in mx:
        y = a(z); t = T(y); g = F[y][t]
        dom = [le[jn(at[i], F[at[i]][t])][g] for i in range(N)]
        r = y
        for i in range(N):
            if dom[i]: r = jn(r, cyc[(i + 1) % N])
        if not le[J][r]: continue
        st['witness'] += 1
        hxm = all(le[cyc[(i + 1) % N]][y] or dom[i] for i in range(N)); anyM |= hxm
        st['HXM at witness'] += hxm
        for i in range(N):
            mi = at[i]
            if le[mi][y]: st['atom below a(z)'] += 1; continue
            k = 'dominated' if dom[i] else 'not dominated'
            st[k + ' (outside a(z))'] += 1
            st[k + ', m v z flat=' + str(jn(mi, z) in R[1])] += 1
            st[k + ', m <= F(y,T)=' + str(le[mi][g])] += 1
            st[k + ', F(m,T)<=F(y,T)=' + str(le[F[mi][t]][g])] += 1
            st[k + ', m <= T_bot=' + str(le[mi][F[bot][t]])] += 1
            fz = F[z][t]
            st[k + ', F(m,T)<=y=' + str(le[F[mi][t]][y])] += 1
            st[k + ', F(m,T)<=F(z,T)=' + str(le[F[mi][t]][fz])] += 1
            st[k + ', m<=F(z,T)=' + str(le[mi][fz])] += 1
            st[k + ', F(m,T)<=T=' + str(le[F[mi][t]][t])] += 1
            st[k + ', m<=a(m)=' + str(le[mi][a(mi)])] += 1
            st[k + ', a(m)>=y=' + str(le[y][a(mi)])] += 1
            st[k + ', F(m,y v m)<=y v m=' + str(le[F[mi][jn(y, mi)]][jn(y, mi)])] += 1
            st[k + ', m<=F(y,y v m)=' + str(le[mi][F[y][jn(y, mi)]])] += 1
    st['models with an HXM witness'] += anyM
    if not anyM: print('NO HXM WITNESS:', fn, 'N', N, 'mx', mx)
for k, v in sorted(st.items()): print(v, k)
