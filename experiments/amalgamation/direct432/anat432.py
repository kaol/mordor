"""§34.3z⁴³² SAMPLES ONLY: on stored models with a simple cycle, J_C = top, HU_0, XE, XDA: how does u = F(bot,top) reach R_2?"""
import json, sys, glob
from collections import Counter
sys.path.insert(0, '.')
from vrf405 import load
from vrf431 import check
st = Counter(); seen = set()
for fn in sorted(glob.glob('../bank/*.json')) + sorted(glob.glob('../verdict431/*.json')) + sorted(glob.glob('../brief431/runs/*.json')):
    if fn.endswith('index.json'): continue
    try:
        m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
        if 'sigma' not in m or not m.get('sigma'): continue
        key = json.dumps([m['sets'], m['F']])[:5000]
        if key in seen: continue
        r = check(m)
    except Exception as e: continue
    if not (r['Jtop'] and r.get('sigma_cycle') and r.get('sigma_edges') and r['HU0'] and r.get('XE_sigma') and r['XDA']): continue
    seen.add(key)
    L = load(m); F, le, h, n, bot, top = L['F'], L['le'], L['h'], L['n'], L['bot'], L['top']
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    def b(y):
        x = bot
        while F[x][y] != x: x = F[x][y]
        return x
    u, d = r['u'], r['d']
    R1 = {x for x in range(n) if le[x][a(bot)] or F[bot][x] == bot}
    azs = [z for z in R1 if le[u][a(z)]]
    bxs = [x for x in R1 if le[F[x][u]][x]]
    st['models'] += 1
    st[f'h(u)={h[u]} h(d)={h[d]}'] += 1
    st['HubStage'] += r['HubStage']
    st['u in R1'] += u in R1
    st['u <= a(d)'] += le[u][a(d)]
    st['AU'] += bool(azs); st['BU'] += bool(bxs)
    st['AU via z<=u'] += any(le[z][u] for z in azs)
    st['AU via z>=d'] += any(le[d][z] for z in azs)
    st['AU via atom z'] += any(h[z] == 1 for z in azs)
    st['AU via z with a(z)=top'] += any(a(z) == top for z in azs)
    st['b(u) flat'] += b(u) in R1
    st['b(u) <= d'] += le[b(u)][d]
    st['u <= a(a(d))? a(d) in R1'] += a(d) in R1
    st['TopCore'] += r['TopCore']
    st['u <= a(a(d))'] += le[u][a(a(d))]
    st['AU z in [d,u]'] += any(le[d][z] and le[z][u] for z in azs)
    st['BU x >= d'] += any(le[d][x] for x in bxs)
    st['route via point >= d'] += any(le[d][z] for z in azs + bxs)
    st['route via point in [d,u]'] += any(le[d][z] and le[z][u] for z in azs + bxs)
    dm = [z for z in R1 if le[z][u] and le[d][z]]
    mx = [z for z in dm if not any(w != z and le[z][w] for w in dm)]
    st['every maximal flat in [d,u] routes'] += bool(mx) and all(z in azs or z in bxs for z in mx)
    st['some maximal flat in [d,u] routes'] += any(z in azs or z in bxs for z in mx)
    st['h(route pt in [d,u]) min=' + str(min([h[z] for z in azs + bxs if le[d][z] and le[z][u]] or [-1]))] += 1
    if not (azs or bxs or u in R1): print('NO ROUTE', fn)
print('SAMPLES ONLY')
for k, v in sorted(st.items()): print(v, k)
