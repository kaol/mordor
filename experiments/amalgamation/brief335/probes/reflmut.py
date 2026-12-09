# Brief run 34 (SAMPLES ONLY): ReflectPhi and its relatives over all high w < top.
#  RF   : phi(top) <= w, Tb_w at rows of Z ^ w           -> every F_w-fixed atom is F-fixed   (candidate)
#  RFnT : phi(top) <= w, Tb_w NOT required               -> same                               (relative: Tb_w dropped)
#  RFnP : Tb_w, F_w in W0 (own Z_w, ZT_w), phi(top) <= w NOT required                            (relative: phi-cut dropped)
# F_w-fixed: q atom of Z_w (phi(q) meet w = bot), its F_w-descent from w first low at p, p not in Z_w, phi(p) meet w = q.
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
from reduce import restrict, M
from irred2 import w0T
def tbw(s):
    return all(not s.le[s.F[x][y]][x] for x in s.Z if x != s.bot for y in s.hi)
if __name__ != "__main__": pool = []
else: pool = json.load(open(sys.argv[1]))
cnt = collections.Counter(); first = {}
for i, r in enumerate(pool):
    m = M(r['sets'], r['F']); fx = m.fixset()
    for w in range(m.n):
        if m.h[w] < 3 or w == m.top: continue
        ys, s = restrict(m, w)
        fs = {ys[q] for q in s.fixset()}
        pc = m.le[m.phi[m.top]][w]
        for name, hyp in (('RF', pc and tbw(s)), ('RFnT', pc), ('RFnP', w0T(s))):
            if not hyp: continue
            ok = fs <= fx
            cnt[name, 'instances'] += 1; cnt[name, 'fails'] += (not ok)
            if not ok and name not in first: first[name] = (i, r['src'][-50:], m.n, w)
for k in sorted(cnt): print(k, cnt[k])
print(first)
