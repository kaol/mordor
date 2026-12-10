# brief run 35 (samples only): census of candidate cuts and Tb_w violators over the stored W0 pool.
import sys, collections
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else '.')
from cutlib import C, load_pool
st = collections.Counter(); ex = []
for x, m in load_pool():
    s = C(m); st['models'] += 1
    if not s.cuts: st['no cut'] += 1; continue
    clean = [w for w in s.cuts if not s.viol(w)]
    fx = [q for q in m.atoms if m.fixed(q)]
    st['has cut'] += 1
    if clean: st['has atom cut'] += 1
    else:
        st['NO atom cut'] += 1; ex.append((x['src'], m.n, m.L.height, len(s.cuts)))
    maxc = [w for w in s.cuts if not any(s.le[w][w2] and w2 != w for w2 in s.cuts)]
    minc = [w for w in s.cuts if not any(s.le[w2][w] and w2 != w for w2 in s.cuts)]
    if any(not s.viol(w) for w in maxc): st['some maximal cut clean'] += 1
    if any(not s.viol(w) for w in minc): st['some minimal cut clean'] += 1
    if s.h[s.phT] > 2: st['phi(top) high'] += 1
    if s.h[s.phT] > 2 and not s.viol(s.phT): st['phi(top) high and clean'] += 1
print(dict(st))
for e in ex[:40]: print(e)
