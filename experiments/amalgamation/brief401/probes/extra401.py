#!/usr/bin/env python3
"""brief401 extra401.py: extra brute-force quantities on a model (uses lat401.analyse): T_joint (least T >= J that is
F_t-prefixed for every edge atom t), T_u (least F_u-prefixed T >= J, u = F(bot,top)), HU_0 failures (high B with
F(bot,B) = bot), descents of the six rows, F(t, .) on the points >= J_t.
usage: extra401.py model.json [...]"""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief401/probes')
from lat401 import analyse
for fn in sys.argv[1:]:
    m = json.load(open(fn)); r = analyse(m)
    n, le, h, F, J, jn = r['n'], r['le'], r['h'], r['F'], r['J'], r['jn']
    top = r['top']; bot = 0; u = r['u']; ea = r['edge_atoms']
    def least(P):
        l = [x for x in P if all(le[x][y] for y in P)]; assert len(l) == 1; return l[0]
    Tj = least([T for T in range(n) if le[J][T] and all(le[F[t][T]][T] for t in ea)])
    Tu = least([T for T in range(n) if le[J][T] and le[F[u][T]][T]])
    hu0 = [B for B in range(n) if h[B] >= 4 and F[bot][B] == bot]
    atoms = [x for x in range(n) if h[x] == 1]
    hu1 = [(s_, B) for s_ in [bot] + atoms for B in range(n) if h[B] >= 4 and le[s_][B] and le[F[s_][B]][s_]]
    bridges = [x for x in range(n) if F[bot][x] == bot and F[x][top] == top]
    print(f'== {fn}: J={J} top={top} T_joint={Tj} T_u={Tu} u={u} (h {h[u]}) F(u,top)={F[u][top]} HU_0 failures at {hu0} '
          f'HU_1 failures {hu1[:8]} atoms={atoms} bridges={bridges}')
    for q in r['S']:
        d = [top]
        while h[d[-1]] > 3: d.append(F[q][d[-1]])
        print(f'   descent of row {q}: {d}  heights {[h[x] for x in d]}')
    for t in ea:
        print(f'   F({t},.) on points >= J_t={r["Jt"][t]}: ' + ', '.join(f'{y}->{F[t][y]}' for y in range(n) if le[r["Jt"][t]][y]))
