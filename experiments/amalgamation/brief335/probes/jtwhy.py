# Brief run 34 (SAMPLES ONLY): why do reflecting reductions reflect?  For each W0 restriction F_w (any model), with
# fixed atom q of F_w: is F(q, top) <= w ("qTop": the provable reflection case), is F(q, w) <= w ("qClosed"),
# does phi(top) <= w; and does it reflect.
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
from reduce import restrict, M, joint
pool = json.load(open(sys.argv[1])); cnt = collections.Counter(); jtc = collections.Counter()
for i, r in enumerate(pool):
    m = M(r['sets'], r['F']); le = m.le; h = m.h; fx = m.fixset()
    jt = joint(m, m.Z, m.top) == m.top
    anyq = False
    for w in range(m.n):
        if h[w] < 3 or w == m.top: continue
        ys, s = restrict(m, w)
        if not s.W0(): continue
        for q0 in s.fixset():
            q = ys[q0]
            key = ('qTop' if le[m.F[q][m.top]][w] else '-', 'qClosed' if le[m.F[q][w]][w] else '-',
                   'phiTop<=w' if le[m.phi[m.top]][w] else '-', 'REFLECT' if q in fx else 'newfix')
            cnt[key] += 1
            if jt and key[0] == 'qTop': anyq = True
    if jt: jtc['JT model has a W0 w with qTop', anyq] += 1
for k in sorted(cnt): print(k, cnt[k])
for k in sorted(jtc): print(k, jtc[k])
