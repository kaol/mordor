# brief run 36, SAMPLES ONLY: are envN violators mu-fixed atoms?  python3 explore2.py pool_w0.json
import sys, collections
sys.path.insert(0, sys.argv[0].rsplit('/', 1)[0])
from envlib import E, load
T = collections.Counter(); ex = collections.defaultdict(list)
for k, (x, m) in enumerate(load(sys.argv[1])):
    s = E(m)
    if s.h[s.top] < 3 or not s.cuts: continue
    world = 'RN4' if s.rn4world() else 'W0cut'
    fx = set(s.fixed())
    for w in s.cuts:
        for c, y in s.viol(w):
            T[world, 'violPairs'] += 1
            ok = c in fx
            T[world, 'violFixed', ok] += 1
            nl = len([l for l in s.lines if s.le[c][l]])
            T[world, 'nlines', nl, ok] += 1
            if not ok and len(ex[world]) < 6: ex[world].append((k, w, c, y))
    T[world, 'models'] += 1
    T[world, 'models with a violator', any(s.viol(w) for w in s.cuts)] += 1
for kk, v in sorted(T.items(), key=str): print(kk, v)
print(dict(ex))
