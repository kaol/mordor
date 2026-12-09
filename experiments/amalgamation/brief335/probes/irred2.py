# Brief run 34 (SAMPLES ONLY): reductions with w >= phi(top) only (no atom condition).  "Strongly irreducible" =
# no high w < top with phi(top) <= w and F_w in W0-or-thin.  Also: does every such restriction reflect?
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
from reduce import restrict, M, joint
from jtred import base
def w0T(s):
    if s.h[s.top] < 3: return False
    if any(y != s.bot and s.le[y][s.phi[y]] for y in range(s.n)): return False
    for x in s.Z:
        for y in s.hi:
            if s.le[y][s.F[x][y]] or s.le[s.F[x][y]][x]: return False
    return True
if __name__ == '__main__':
    pool = json.load(open(sys.argv[1])); cnt = collections.Counter(); out = []
    for i, r in enumerate(pool):
        m = M(r['sets'], r['F']); le = m.le; h = m.h; fx = m.fixset()
        red = []
        for w in range(m.n):
            if h[w] < 3 or w == m.top or not le[m.phi[m.top]][w]: continue
            ys, s = restrict(m, w)
            if not w0T(s): continue
            fs = {ys[q] for q in s.fixset()}
            cnt['restriction (phiTop<=w, W0-or-thin)', 'n1' if any(s.h[z] == 2 for z in s.Z) else 'thin', 'fix', 'none' if not fs else ('reflect' if fs <= fx else 'NEWFIX')] += 1
            red.append(w)
        jt = joint(m, m.Z, m.top) == m.top
        b = base(m)
        cnt['model', 'JT' if jt else 'nonJT', 'reducible' if red else 'IRRED', 'base' if b else 'nobase'] += 1
        if not red and not b: out.append((i, r['src'][-50:], m.n, h[m.top]))
    for k in sorted(cnt): print(k, cnt[k])
    for o in out: print(o)
