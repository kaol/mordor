# Brief run 34 (SAMPLES ONLY): per-violation form.  ViolReach: in a W0N model, for every high w < top with phi(top) <= w,
# every ATOM row x of Z below w violating Tb_w (F(x, y) meet w <= x, high y <= w) has a mu-orbit reaching a mu-fixed atom.
# LineReach: every line m of Z below w with lambda_w(m) <= m (D_p fails in F_w) has a mu-orbit reaching a mu-fixed atom.
# Also: the same with 'mu-orbit reaches' replaced by 'x is mu-fixed' (FixViol, the FXA relative) for comparison.
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
from reduce import restrict, M
from fixcut import viol, w0n
from mucut import reach
cnt = collections.Counter(); ex = []
for fn in sys.argv[1:]:
    for i, r in enumerate(json.load(open(fn))):
        m = M(r['sets'], r['F']); h = m.h; le = m.le
        if not (m.mono() and w0n(m)): continue
        fx = m.fixset(); tag = 'W0' if m.W0() else 'W0N'
        for w in range(m.n):
            if h[w] < 3 or w == m.top or not le[m.phi[m.top]][w]: continue
            for x in viol(m, w):
                if h[x] != 1: continue
                rr = reach(m, x, fx); cnt[tag, 'atom violator', 'fixed' if x in fx else 'not fixed', 'reaches', rr] += 1
                if not rr: ex.append((fn[:12], i, w, x))
            ys, s = restrict(m, w); pos = {y: k for k, y in enumerate(ys)}
            for x in m.Z:
                if h[x] == 2 and le[x][w] and (s.lam(pos[x]) is None or s.le[s.lam(pos[x])][pos[x]]):
                    rr = reach(m, x, fx); cnt[tag, 'line D_p_w violator', 'reaches', rr] += 1
                    if not rr: ex.append((fn[:12], i, w, x, 'line'))
for k in sorted(cnt, key=str): print(k, cnt[k])
print('non-reaching violators', len(ex), ex[:10])
