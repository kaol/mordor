"""Briefer replay (samples only): the landing map on pair-joins in stored W models."""
import sys, collections, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
sys.path.insert(0, sys.path[0])
from anat2 import load, analyse
st = collections.Counter()
for f in sys.argv[1:]:
    for k, mf in enumerate(load(f)):
        m, cols, PJ, lam, mu, viol, ends = analyse(mf); v = viol[0]; le, h = m.le, m.h; mt = m.L.meet; phi = m.F[m.bot]
        for x in PJ:
            p = lam[x]
            kind = 'self' if p == x else ('PJ' if p in PJ else ('M2nonPJ' if (p in m.Z and h[p] == 2) else ('atom' if h[p] == 1 and p in m.Z else 'exit')))
            st[('lam(PJ) kind', kind)] += 1
            if p != x: st[('non-self PJ: lam meets m', mt[p][x] != m.bot)] += 1
        # PJ orbit under lam: does every PJ orbit (following lam while in PJ) reach v?
        for x in PJ:
            y = x; seen = []
            while y in PJ and y not in seen: seen.append(y); y = lam[y]
            st[('PJ lam-orbit end', 'v' if y == v else ('leaves PJ' if y not in PJ else 'cycle'))] += 1
print('\n'.join(f'{k} {st[k]}' for k in sorted(st, key=str)))
