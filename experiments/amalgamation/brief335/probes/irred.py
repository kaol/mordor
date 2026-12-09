# Brief run 34 (SAMPLES ONLY): "irreducible" W0 models = JT and no high w < top with phi(top) <= w,
# F(q, top) <= w for every atom q of Z below w, and F_w in W0-or-thin (the provable reflection class).
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
from reduce import restrict, M, joint
from jtred import base
def cut_ok(m, w):
    le, h = m.le, m.h
    if h[w] < 3 or w == m.top or not le[m.phi[m.top]][w]: return False
    if not all(le[m.F[q][m.top]][w] for q in m.Z if h[q] == 1 and le[q][w]): return False
    ys, s = restrict(m, w)
    # W0 of the restriction through (T), n1 allowed to fail (then thin applies)
    for x in s.Z:
        for y in s.hi:
            if s.le[y][s.F[x][y]] or s.le[s.F[x][y]][x]: return False
    return s.h[s.top] >= 3
pool = json.load(open(sys.argv[1])); cnt = collections.Counter(); out = []
for i, r in enumerate(pool):
    m = M(r['sets'], r['F'])
    if joint(m, m.Z, m.top) != m.top: continue
    red = [w for w in range(m.n) if cut_ok(m, w)]
    b = base(m)
    cnt['JT', 'AtomCut' if red else 'irreducible', 'base' if b else 'nobase'] += 1
    if not red: out.append((i, r['src'][-50:], m.n, m.h[m.top], tuple(b)))
for k in sorted(cnt): print(k, cnt[k])
for o in out: print(o)
