"""Briefer replay (samples only): for stored W models where hint fails, is the unique D_p violator v a corner
desc_j(c) meet desc_k(c') (j <= i(c), k <= i(c')) of the staircase of some / every hint-failing colour pair?"""
import sys, collections, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
sys.path.insert(0, sys.path[0])
from anat2 import load, analyse
st = collections.Counter()
for f in sys.argv[1:]:
    for k, mf in enumerate(load(f)):
        m, cols, PJ, lam, mu, viol, ends = analyse(mf); v = viol[0]; le, h = m.le, m.h; mt = m.L.meet
        K = {c: {d for d in cols if lam[c] is not None and le[d][lam[c]]} for c in cols}
        bad = [(a, b) for a, b in itertools.combinations(cols, 2) if not (K[a] & K[b])]
        if not bad: st['hint holds'] += 1; continue
        st['hint fails'] += 1
        def corners(a, b):
            da = m.desc(a)[:m.lidx(a) + 1]; db = m.desc(b)[:m.lidx(b) + 1]
            return {mt[x][y] for x in da for y in db}
        cs = [v in corners(a, b) for a, b in bad]
        st[('v corner of some bad pair', any(cs))] += 1; st[('v corner of every bad pair', all(cs))] += 1
        # meet of landings trivial? (normal form check)
        st[('all bad pairs have landing meet bot', all(mt[lam[a]][lam[b]] == m.bot for a, b in bad))] += 1
        # v below join of the two landings of some bad pair
        st[('v <= lam(a) v lam(b) for some bad pair', any(le[v][m.L.join[lam[a]][lam[b]]] for a, b in bad))] += 1
        # v = u v u' with u in K(a), u' in K(b) for some bad pair
        st[('v = join of a K(a)-colour and a K(b)-colour', any(any(m.L.join[u][w] == v for u in K[a] for w in K[b]) for a, b in bad))] += 1
for kk in sorted(st, key=str): print(kk, st[kk])
