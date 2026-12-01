"""Briefer replay (samples only): models where J = join of colour-row landings is high; print the structure."""
import sys, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
sys.path.insert(0, sys.path[0])
from anat2 import load, analyse
st = collections.Counter(); shown = 0
for f in sys.argv[1:]:
    for k, mf in enumerate(load(f)):
        m, cols, PJ, lam, mu, viol, ends = analyse(mf); v = viol[0]; le, h = m.le, m.h; phi = m.F[m.bot]; jn = m.L.join
        J = m.bot
        for c in cols: J = jn[J][lam[c]]
        if h[J] <= 2: st['J low'] += 1; continue
        st['J high'] += 1
        lands = {c: lam[c] for c in cols}
        # v below the join of two colour-row landings?
        pair = [(a, b) for a in cols for b in cols if a < b and le[v][jn[lam[a]][lam[b]]]]
        single = [a for a in cols if le[v][lam[a]]]
        # v below join of landings of colour rows c <= v ?
        own = m.bot
        for c in cols:
            if le[c][v]: own = jn[own][lam[c]]
        st[('v<=join of two landings', bool(pair))] += 1
        st[('v<=a landing', bool(single))] += 1
        st[('v<=join of landings of its own colours', le[v][own])] += 1
        st[('v = join of landings of its own colours', v == own)] += 1
        PJJ = [x for x in PJ if le[x][J]]
        st[('#PJ<=J', len(PJJ), '#PJ', len(PJ))] += 1
        if shown < 6:
            shown += 1
            print(f'{f.split("/")[-1]}#{k} H={m.L.height} v={v} cols<=v={[c for c in cols if le[c][v]]} lands={lands} hlands={[h[lam[c]] for c in cols]} J={J} hJ={h[J]} PJ<=J={PJJ} PJ={PJ} pairs={pair}')
for k in sorted(st, key=str): print(k, st[k])
