# Briefer (samples only): failure anatomy of "B(c,c') is Cert1" over stored W0 models (NoFix dropped).
import json, sys, collections, itertools
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/probes')
from mod import M
ms = json.load(open(sys.argv[1])); cnt = collections.Counter()
for r in ms:
    m = M(r['sets'], r['F'])
    K = {c: {e for e in m.cols if m.le[e][m.lam(c)]} for c in m.cols}
    for c, c2 in itertools.combinations(m.cols, 2):
        if K[c] & K[c2]: continue
        kedge = c2 in K[c] or c in K[c2]
        u = m.desc(c); v = m.desc(c2); i = m.lidx(c); i2 = m.lidx(c2)
        B = m.L.meet[u[i-1]][v[i2-1]]; lb = m.lam(B)
        if m.cert1(B): continue
        t = ['K' if kedge else 'nK', 'B=member' if B in (c, c2) else ('B=bot' if B == m.bot else 'B other h%d' % m.h[B])]
        t.append('lamB inZ' if lb in m.Zs else 'lamB exit to %s' % ('member' if m.phi[lb] in (c, c2) else 'other'))
        t.append('cyc2' if m.lam(c) == c2 and m.lam(c2) == c else '')
        cnt[' '.join(t)] += 1
for k, x in cnt.most_common(): print(x, k)
