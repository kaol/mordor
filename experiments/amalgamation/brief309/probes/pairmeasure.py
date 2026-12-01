"""Briefer replay (samples only): which hint-failing pair hosts the violator as a staircase corner, by measure."""
import sys, collections, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
sys.path.insert(0, sys.path[0])
from anat2 import load, analyse
MEAS = {'sum i': lambda m, a, b: m.lidx(a) + m.lidx(b), 'max i': lambda m, a, b: max(m.lidx(a), m.lidx(b)),
        'min i': lambda m, a, b: min(m.lidx(a), m.lidx(b)),
        'h sum landings': lambda m, a, b: m.h[m.lam(a)] + m.h[m.lam(b)]}
st = collections.Counter()
for f in sys.argv[1:]:
    for k, mf in enumerate(load(f)):
        m, cols, PJ, lam, mu, viol, ends = analyse(mf)
        if len(viol) != 1: continue
        v = viol[0]; le = m.le; mt = m.L.meet
        K = {c: {d for d in cols if le[d][lam[c]]} for c in cols}
        bad = [(a, b) for a, b in itertools.combinations(cols, 2) if not (K[a] & K[b])]
        if not bad: continue
        st['models'] += 1
        host = {}
        for a, b in bad:
            dx = m.desc(a)[:m.lidx(a) + 1]; dy = m.desc(b)[:m.lidx(b) + 1]
            host[(a, b)] = v in {mt[x][y] for x in dx for y in dy}
        for name, fn in MEAS.items():
            vals = {p: fn(m, *p) for p in bad}
            for ext, sel in (('argmin', min), ('argmax', max)):
                e = sel(vals.values()); P = [p for p in bad if vals[p] == e]
                st[(name, ext, 'all extremal pairs host v')] += all(host[p] for p in P)
for kk in sorted(st, key=str): print(kk, st[kk])
