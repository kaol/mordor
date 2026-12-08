# Briefer (samples only): collect every distinct stored model (sets, F) under experiments/amalgamation that has a 2-cycle of
# atom landings among its colours; write them to runs/cyc_models.json with their source path.
import os, json, sys, itertools, hashlib
sys.path.insert(0, '/home/user/mordor/experiments/separation')
from separator_stages import Lat
ROOT = '/home/user/mordor/experiments/amalgamation'
seen = {}; out = []; nmod = 0
for dp, dn, fn in os.walk(ROOT):
    for f in fn:
        if not f.endswith('.json'): continue
        p = os.path.join(dp, f)
        try: d = json.load(open(p))
        except Exception: continue
        ms = d if isinstance(d, list) else [d]
        for m in ms:
            if not isinstance(m, dict) or 'sets' not in m or 'F' not in m: continue
            key = hashlib.md5(json.dumps([m['sets'], m['F']]).encode()).hexdigest()
            if key in seen: continue
            seen[key] = p; nmod += 1
            try:
                L = Lat(m['sets']); F = m['F']
            except Exception: continue
            n = L.n; h = L.rank; le = L.le; bot, top = L.bot, L.top
            if len(F) != n: continue
            phi = F[bot]; Zs = {y for y in range(n) if phi[y] == bot}
            def desc(x):
                z = top; s = []
                while z not in s: s.append(z); z = F[x][z]
                return s
            def lam(x):
                ds = desc(x); return next((z for z in ds if h[z] <= 2), None)
            cols = [c for c in range(n) if h[c] == 1 and c in Zs and any(phi[w] == c for w in range(n))]
            lm = {c: lam(c) for c in cols}
            cyc = [(c, e) for c, e in itertools.combinations(cols, 2) if lm[c] == e and lm[e] == c]
            if cyc: out.append(dict(src=p, sets=m['sets'], F=F, cyc=cyc))
print('distinct models', nmod, 'with 2-cycle', len(out))
json.dump(out, open(sys.argv[1], 'w'))
