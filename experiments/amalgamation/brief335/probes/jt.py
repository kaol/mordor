# Brief run 34 (SAMPLES ONLY): the joint Z-row J(y) = join_{x in Z} F(x, y), its gfp Y, and reductions in JT models.
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
from reduce import restrict, M
from reduce import joint, gfp
pool = json.load(open(sys.argv[1])); cnt = collections.Counter(); ex = []
for i, r in enumerate(pool):
    m = M(r['sets'], r['F']); le = m.le; h = m.h; fx = m.fixset()
    Y, seq = gfp(m, m.Z)
    jt = seq[1] == m.top if len(seq) > 1 else True
    cnt['JT (J(top)=top)', jt] += 1
    cnt['gfp J height', 'low' if h[Y] <= 2 else ('top' if Y == m.top else 'high<top')] += 1
    if h[Y] >= 3 and Y != m.top:
        ys, s = restrict(m, Y)
        n1 = any(h[z] == 2 for z in m.Z if le[z][Y])
        ok = s.W0() if n1 else None
        fs = {ys[q] for q in s.fixset()}
        cnt['restrict to gfp: n1', n1, 'W0', ok, 'fix nonempty&reflect', bool(fs) and fs <= fx, '|L| ratio', round(s.n / m.n, 1)] += 1
    if jt:
        A = [q for q in m.Z if h[q] == 1]
        W1a = joint(m, A + [m.bot], m.top)
        cnt['JT: W1a(atoms+bot) < top', W1a != m.top, 'high', h[W1a] >= 3] += 1
        if W1a != m.top and h[W1a] >= 3:
            ys, s = restrict(m, W1a)
            fs = {ys[q] for q in s.fixset()}
            cnt['JT: restrict W1a W0', s.W0(), 'reflect', bool(fs) and fs <= fx] += 1
        cnt['JT: n', min(m.n // 10 * 10, 50)] += 1
    if any(k in r['src'] for k in ('s334', 's333', 's332_allatom', 's281_bot')):
        print(r['src'][-45:], 'n', m.n, 'J-seq', seq, 'heights', [h[y] for y in seq], 'fix', fx)
for k in sorted(cnt, key=str): print(k, cnt[k])
