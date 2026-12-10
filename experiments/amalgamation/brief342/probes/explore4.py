# brief run 36, SAMPLES ONLY: LandMeet (landing-only form of EVF2) and TopClean on stored W0 models.
import sys, collections
sys.path.insert(0, sys.argv[0].rsplit('/', 1)[0])
from envlib import E, load
T = collections.Counter(); ex = []
for k, (x, m) in enumerate(load(sys.argv[1])):
    s = E(m)
    if s.h[s.top] < 3: continue
    le, meet = s.le, s.meet; fx = set(s.fixed())
    for c in s.atoms:
        R = s.rel[c]
        if R == [c] or len(R) < 2: continue
        mt = s.top
        for l in R: mt = meet[mt][m.lam(l)]
        for w in s.cuts:
            if le[c][w] and le[meet[mt][w]][c]:
                T['LandMeet hyp', c in fx] += 1
                if c not in fx and len(ex) < 3: ex.append((k, w, c, R, [m.lam(l) for l in R]))
    for y in s.hi:
        c = s.phi[y]
        if c in s.atoms: T['TopClean', not le[s.envN(c, y)][c]] += 1
for kk, v in sorted(T.items(), key=str): print(kk, v)
print(ex)
