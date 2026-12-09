# Brief run 34 (SAMPLES ONLY): MuCut = some candidate w (high, < top, phi(top) <= w) whose atom-row Tb_w violators all have
# a mu-orbit (mu(x) = lambda(x) if in Z else phi(lambda(x))) reaching a mu-fixed atom.  MuCutN adds: every line m of Z
# below w with lambda_w(m) <= m has a mu-orbit reaching a mu-fixed atom.  Under NoFix both are 'a W0N cut exists'.
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
from reduce import restrict, M
from jtred import base
from fixcut import viol, w0n
def mu(m, x):
    p = m.lam(x); return None if p is None else (p if p in m.Zs else m.phi[p])
def reach(m, x, fx):
    seen = []
    while x is not None and x not in seen:
        if x in fx: return True
        seen.append(x); x = mu(m, x)
    return False
if __name__ == "__main__":
    cnt = collections.Counter()
    for fn in sys.argv[1:]:
        for i, r in enumerate(json.load(open(fn))):
            m = M(r['sets'], r['F']); h = m.h; le = m.le
            if not (m.mono() and w0n(m)): continue
            fx = m.fixset(); tag = 'nonbase' if not base(m) else 'base'
            A = N = False
            for w in range(m.n):
                if h[w] < 3 or w == m.top or not le[m.phi[m.top]][w]: continue
                if not all(reach(m, x, fx) for x in viol(m, w) if h[x] == 1): continue
                A = True
                ys, s = restrict(m, w); pos = {y: k for k, y in enumerate(ys)}
                badl = [x for x in m.Z if h[x] == 2 and le[x][w] and (s.lam(pos[x]) is None or s.le[s.lam(pos[x])][pos[x]])]
                if all(reach(m, x, fx) for x in badl): N = True
            cnt[tag, 'W0' if m.W0() else 'W0N', 'MuCut', A, 'MuCutN', N] += 1
            if fn.startswith('ks_'): print(fn[:10], i, tag, 'MuCut', A, 'MuCutN', N)
    for k in sorted(cnt, key=str): print(k, cnt[k])
