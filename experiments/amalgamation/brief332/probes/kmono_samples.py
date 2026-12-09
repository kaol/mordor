# Briefer run 33 (samples only): along K-edges inside fix-free closed colour sets, is h(lambda) non-increasing?
import sys, json, os, glob, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mdl import M
pool = json.load(open(sys.argv[1]))
for p in sorted(glob.glob('runs/r*/ks_*.json')): pool += [dict(r, src=p) for r in json.load(open(p))]
cnt = collections.Counter(); seen = set()
for r in pool:
    key = json.dumps(r['F']) if not isinstance(r['F'], str) else r['F']
    if key in seen: continue
    seen.add(key); m = M(r['sets'], r['F'])
    if not m.W0(): continue
    cols = m.cols(); fx = m.fixset()
    ff = [c for c in cols if not (set(m.clos({c})) & fx)]
    if not ff: continue
    cnt['models with a fix-free closed set'] += 1
    for c in ff:
        for e in m.K(c):
            a, b = m.h[m.lam(c)], m.h[m.lam(e)]
            cnt[f'K-edge h(lam) {a}->{b}'] += 1
    for c in ff:
        if all(set(m.clos({e})) == set(m.clos({c})) for e in m.clos({c})):
            cnt['sink sizes ' + str(len(m.clos({c})))] += 1
print(dict(cnt))
