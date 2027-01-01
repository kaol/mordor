import json, sys, glob
sys.path.insert(0, '.')
from vrf405 import load
from vrf432 import check
seen = set()
for fn in sorted(glob.glob('../bank/*.json')) + sorted(glob.glob('../verdict431/*.json')) + sorted(glob.glob('../brief431/runs/*.json')):
    if fn.endswith('index.json'): continue
    try:
        m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
        if not m.get('sigma'): continue
        key = json.dumps([m['sets'], m['F']])[:5000]
        if key in seen: continue
        r = check(m)
    except Exception: continue
    if not (r['Jtop'] and r.get('sigma_cycle') and r.get('sigma_edges') and r['HU0'] and r.get('XE_sigma') and r['XDA']): continue
    seen.add(key)
    L = load(m); F, le, h, n, bot, top = L['F'], L['le'], L['h'], L['n'], L['bot'], L['top']
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    R1 = {x for x in range(n) if le[x][a(bot)] or F[bot][x] == bot}
    u, d = r['u'], r['d']
    Z = [z for z in R1 if le[d][z] and le[z][u]]
    mx = [z for z in Z if not any(w != z and le[z][w] for w in Z)]
    allmx = all(le[u][a(z)] or le[F[z][u]][z] for z in mx)
    print(fn.split('/')[-1][:45], 'n', n, 'HU1', r['HU1'], 'HI', r['HI'], 'HIa', r['HIa'], 'HIb', r['HIb'], 'allmax', allmx)
