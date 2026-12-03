"""SAMPLES ONLY: on stored W+ models with hint failing (uc_probe PH true), does a K-edge bad pair exist?
Split by whether the model has a star configuration.  Also: is the D_p violator set hit by a K-edge bad pair's join?"""
import sys, os, json, itertools, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ks_probe as K
cnt = collections.Counter(); seen = set()
for f in sys.argv[1:]:
    try: d = json.load(open(f))
    except Exception: continue
    for m in (d if isinstance(d, list) else [d]):
        if not isinstance(m, dict) or 'sets' not in m: continue
        F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
        key = (tuple(m['sets']), json.dumps(F))
        if key in seen: continue
        seen.add(key)
        L = K.ss.Lat(m['sets']); col, info = K.check(L, F)
        if not col['PH']: continue
        le, h = L.le, L.rank; phi = F[L.bot]
        def desc(x):
            z = L.top; s = []
            while z not in s: s.append(z); z = F[x][z]
            return s
        def lam(x): return next(z for z in desc(x) if h[z] <= 2)
        cols = info['cols']; Kc = {c: {d for d in cols if le[d][lam(c)]} for c in cols}
        bad = [(c, d) for c, d in itertools.combinations(cols, 2) if not Kc[c] & Kc[d]]
        kedge = [(c, d) for c, d in bad if d in Kc[c] or c in Kc[d]]
        cnt[('star' if info['stars'] else 'nostar', 'Kedge bad pair exists' if kedge else 'NO Kedge bad pair')] += 1
for k, v in sorted(cnt.items()): print(v, k)
