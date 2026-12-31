"""Ladder audit on stored HU_1 cycle models (SAMPLES; used only to sanity-check the proved equivalences A1-A3):
per internal edge p -> c (j = lam_p v lam_c, m = p meet c, T_s = hingeTop(s, lam_p, lam_c)):
  D2    : flat y with T_bot <= a(y)          D2j : flat y with j <= a(y)  (A1: equal, a(y) is F(bot,.)-prefixed)
  D2MS  : flat y >= m with T_m <= a(y)       D2Mj: flat y >= m with j <= a(y) (A2: equal, a(y) F(m,.)-prefixed if m<=y)
  D2MST : flat y, m <= y <= T_m <= a(y)      (true statement)
  D2MSTp: flat y >= m with y v j <= a(y)     (what enc419b/bk419b encode, A3)"""
import json, sys, hashlib
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief420/probes')
from lib420 import M
paths = json.load(open('/home/user/mordor/experiments/amalgamation/brief420/runs/hu1models.json'))
seen = set(); agg = {}
mod = {k: 0 for k in ['D2', 'D2MS', 'D2MST', 'D2MSTp']}; nmod = 0
for p in paths:
    d = json.load(open(p)); d = d[0] if isinstance(d, list) else d
    key = hashlib.md5(json.dumps([d['sets'], d['F'], sorted(d['S'])]).encode()).hexdigest()
    if key in seen: continue
    seen.add(key)
    L = M(d)
    if L.a(L.bot) != L.bot: print('a(bot) != bot', p); continue
    nmod += 1
    flat = [y for y in range(L.n) if L.flat(y)]
    R = L.stages(1)
    assert set(flat) == R[1]
    per = {k: False for k in mod}
    for (pp, c) in L.internal_edges():
        lp, lc = L.lam(pp), L.lam(c); j = L.join(lp, lc); m = L.meet(pp, c)
        Tb, Tm = L.hingeTop(L.bot, lp, lc), L.hingeTop(m, lp, lc)
        r = {}
        r['D2'] = any(L.le[Tb][L.a(y)] for y in flat)
        r['D2j'] = any(L.le[j][L.a(y)] for y in flat)
        r['D2MS'] = any(L.le[Tm][L.a(y)] for y in flat if L.le[m][y])
        r['D2Mj'] = any(L.le[j][L.a(y)] for y in flat if L.le[m][y])
        r['D2MST'] = any(L.le[Tm][L.a(y)] for y in flat if L.le[m][y] and L.le[y][Tm])
        r['D2MSTp'] = any(L.le[L.join(y, j)][L.a(y)] for y in flat if L.le[m][y])
        assert r['D2'] == r['D2j'] and r['D2MS'] == r['D2Mj'], (p, pp, c, r)
        for k in mod: per[k] |= r[k]
        for k, v in r.items(): agg[k] = agg.get(k, 0) + v
        agg['edges'] = agg.get('edges', 0) + 1
    for k in mod: mod[k] += per[k]
    if per['D2MSTp'] and not per['D2MST']: print('D2MSTp without D2MST:', p)
print('distinct HU_1 cycle models with a(bot)=bot:', nmod)
print('edge counts:', agg)
print('models where some edge has it:', mod)
