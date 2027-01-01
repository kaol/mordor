"""§34.3z⁴³⁷ SAMPLES ONLY: in stored models with HU_0, XE, J_C = top, d an atom in >= 2 sigma-rows, HO2 true: the hinge
outputs X_c = JIs x <= lam_c meet F(d,U_c), x != d; which candidate witnesses route u into R_2."""
import json, sys, glob
from collections import Counter
sys.path.insert(0, '.')
from vrf405 import load
from vrf436 import check
st = Counter(); seen = set(); nm = 0
files = sorted(glob.glob('../bank/s4[23]*.json')) + sorted(glob.glob('../brief43[36]/runs/m_*.json')) + sorted(glob.glob('../verdict43[36]/*.json')) + sorted(glob.glob('../direct43[2-5]/[tb]_*.json'))
for fn in files:
    try:
        m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
        if not m.get('sigma') or 'F' not in m: continue
        key = json.dumps(m['F'])[:4000] + str(m['sets'][:3]) + str(sorted(m['S']))
        if key in seen: continue
        r = check(m)
    except Exception:
        continue
    if not (r.get('Jtop') and r.get('HU0') and r.get('XE_sigma') and r.get('sigma_cycle') and r.get('sigma_edges')): continue
    if not (r['hd'] == 1 and r['rows_d'] >= 2 and r['HO2']): continue
    seen.add(key); nm += 1
    L = load(m); F, le, h, n, top, bot = L['F'], L['le'], L['h'], L['n'], L['top'], L['bot']
    d, u = r['d'], r['u']
    def lam(q):
        w = top
        while h[w] > 3: w = F[q][w]
        return w
    def meet_all(S):
        lb = [z for z in range(n) if all(le[z][s] for s in S)]; return next(z for z in lb if all(le[w][z] for w in lb))
    def join_all(S):
        ub = [z for z in range(n) if all(le[s][z] for s in S)]; return next(z for z in ub if all(le[z][w] for w in ub))
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    flat = lambda z: F[bot][z] == bot
    route = lambda z: flat(z) and (le[u][a(z)] or le[F[z][u]][z])
    ji = [x for x in range(n) if x != bot and sum(1 for y in range(n) if le[y][x] and y != x and all(not (le[y][w] and le[w][x] and w != x and w != y) for w in range(n))) == 1]
    sig = {int(k): v for k, v in m['sigma'].items()}; pred = {e: c for c, e in sig.items()}
    rd = [c for c in sig if le[d][c]]
    Us = {}; Xs = {}
    for c in rd:
        l0, l1 = lam(c), lam(pred[c])
        U = meet_all([T for T in range(n) if le[l0][T] and le[l1][T] and le[F[d][T]][T]]); Us[c] = U
        Xs[c] = [x for x in ji if x != d and le[x][meet_all([l0, F[d][U]])]]
    st['models'] += 1
    st['HubStage'] += r['HubStage']
    st['U_c equal over rows through d'] += len(set(Us.values())) == 1
    st['U_c = top at some row'] += any(U == top for U in Us.values())
    allX = [x for c in rd for x in Xs[c]]
    st['some output x flat'] += any(flat(x) for x in allX)
    st['some output x routes u'] += any(route(x) for x in allX)
    st['some output x v d routes u'] += any(route(join_all([x, d])) for x in allX)
    st['join of all outputs v d flat'] += flat(join_all(allX + [d]))
    st['join of all outputs v d routes u'] += route(join_all(allX + [d]))
    st['some flat z >= an output routes u'] += any(route(z) and any(le[x][z] for x in allX) for z in range(n))
    st['some flat z >= d v x (x output) routes u'] += any(route(z) and any(le[join_all([x, d])][z] for x in allX) for z in range(n))
    st['some flat z <= F(d,U_c) (some c) routes u'] += any(route(z) and any(le[z][F[d][Us[c]]] for c in rd) for z in range(n))
    st['some flat z <= U_c (some c) routes u'] += any(route(z) and any(le[z][Us[c]] for c in rd) for z in range(n))
    st['some flat z with u <= a(z) and F(d,U_c) <= a(z)'] += any(flat(z) and le[u][a(z)] and any(le[F[d][Us[c]]][a(z)] for c in rd) for z in range(n))
    st['outputs are atoms only'] += all(h[x] == 1 for x in allX)
print('SAMPLES ONLY, models:', nm)
for k, v in sorted(st.items()): print(v, k)
