# brief run 36, SAMPLES ONLY: anatomy of envN violators under >= 2 lines of Z.  python3 explore3.py pool_w0.json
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
            R = s.rel[c]
            if len(R) < 2 or R == [c]: continue
            single = [l for l in R if meet[s.envE(l, y)][w] == c]
            T['some single line violates', bool(single)] += 1
            lams = [m.lam(l) for l in R]
            T['all line landings equal lam(c)', all(p == m.lam(c) for p in lams)] += 1
            T['some line lands at lam(c)', any(p == m.lam(c) for p in lams)] += 1
            T['lam(c) not <= w', not le[m.lam(c)][w]] += 1
            T['some line landing in Z', any(p in s.Zs for p in lams)] += 1
            # is envN(c,y) equal to some single line's envelope?
            T['env = some single E_m', any(s.envE(l, y) == s.envN(c, y) for l in R)] += 1
            T['env = lam(c)', s.envN(c, y) == m.lam(c)] += 1
            if not single and len(ex) < 5: ex.append((k, w, c, y, R, lams, m.lam(c), [s.envE(l, y) for l in R], s.envN(c, y)))
for kk, v in sorted(T.items(), key=str): print(kk, v)
for e in ex: print(e)
