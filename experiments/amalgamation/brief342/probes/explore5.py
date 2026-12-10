# brief run 36, SAMPLES ONLY: which proved case of EnvViolFix covers each stored envN violator; residual (EVF2) instances.
import sys, collections
sys.path.insert(0, sys.argv[0].rsplit('/', 1)[0])
from envlib import E, load
T = collections.Counter(); ex = []
for k, (x, m) in enumerate(load(sys.argv[1])):
    s = E(m)
    if s.h[s.top] < 3 or not s.cuts: continue
    le, meet = s.le, s.meet
    for w in s.cuts:
        for c, y in s.viol(w):
            lines = [l for l in s.lines if le[c][l]]
            if not lines: T['lineFree'] += 1; continue
            dips = [l for l in lines if le[meet[m.lam(l)][w]][c]]
            via = [l for l in dips if m.lam(l) not in lines]
            if via: T['viaLine', len(lines)] += 1
            else:
                T['RESIDUAL', len(lines), bool(dips)] += 1; ex.append((k, w, c, y))
for kk, v in sorted(T.items(), key=str): print(kk, v)
print(ex[:10])
