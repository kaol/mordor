# Briefer (samples only): the W ^ NoFix 2-cycles where lambda(B) is not below B.
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/probes')
from mod import M
ms = json.load(open(sys.argv[1]))
cnt = collections.Counter(); shown = 0
for r in ms:
    m = M(r['sets'], r['F'])
    if not (m.base() and m.Wb() and m.nofix()): continue
    for c, d in m.cyc2():
        u = m.desc(c); v = m.desc(d); i = m.lidx(c); i2 = m.lidx(d)
        B = m.L.meet[u[i-1]][v[i2-1]]; lb = m.lam(B)
        if m.le[lb][B]: continue
        w = lb; lw = m.lam(w) if w is not None else None
        tags = ['B=%s' % ('bot' if B == m.bot else ('atom' if m.h[B] == 1 else 'h2')),
                'Bcol' if B in m.cols else 'Bnoncol', 'tbB' if B != m.bot and m.tb(B) else 'noTbB',
                'lamB h%d' % m.h[lb], 'lamB PJ' if lb in m.PJ else 'lamB nonPJ',
                ('lamlamB<=lamB' if lw is not None and m.le[lw][w] else 'lamlamB ok') if lb in m.PJ else '-']
        cnt[' '.join(tags)] += 1
        if shown < 4:
            shown += 1
            print(r['src'][-60:], 'c,d', c, d, 'U,V', u[i-1], v[i2-1], 'B', B, 'h', m.h[B], 'lamB', lb, 'lam(lamB)', lw, 'cols', m.cols, 'lam', {x: m.lam(x) for x in m.cols}, 'PJ', m.PJ, 'viol', [z for z in m.PJ if m.le[m.lam(z)][z]])
for k, x in cnt.most_common(): print(x, k)
