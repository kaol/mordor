# Brief run 34 (SAMPLES ONLY): which high w < top give a reflecting W0 restriction, by type.
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
from reduce import restrict, M
pool = json.load(open(sys.argv[1])); cnt = collections.Counter(); ex = []
for i, r in enumerate(pool):
    m = M(r['sets'], r['F']); le = m.le; h = m.h; fx = m.fixset(); L = m.L
    W1 = m.bot
    for x in m.Z: W1 = L.join[W1][m.F[x][m.top]]
    coat = [w for w in range(m.n) if w != m.top and m.top in L.covers_up[w]]
    ondesc = set(y for x in m.Z for y in m.desc(x))
    res = {}
    for w in range(m.n):
        if h[w] < 3 or w == m.top: continue
        ys, s = restrict(m, w)
        ok = s.W0()
        fs = {ys[q] for q in s.fixset()} if ok else set()
        res[w] = ok and fs and fs <= fx
        typ = ('geW1' if le[W1][w] else 'notgeW1', 'coat' if w in coat else 'noncoat', 'Zin' if all(le[z][w] for z in m.Z) else 'Zout',
               'ondesc' if w in ondesc else 'offdesc')
        cnt[typ, 'W0' if ok else 'notW0', 'reflect' if res[w] else ('-' if not ok else 'newfix')] += 1
    cnt['W1 high & < top', h[W1] >= 3 and W1 != m.top] += 1
    if h[W1] >= 3 and W1 != m.top: cnt['W1 reflects', res[W1]] += 1
    cnt['some coatom reflects', any(res.get(w) for w in coat)] += 1
    cnt['every W0 w >= W1 reflects', all(res[w] for w in res if le[W1][w] and restrict(m, w)[1].W0())] += 1
for k in sorted(cnt, key=str): print(k, cnt[k])
