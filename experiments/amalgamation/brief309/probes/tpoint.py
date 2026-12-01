"""Briefer replay (samples only): the least prefixed point T of phi above the join J of all colour-row landings
(T = lfp of x -> J v phi(x)), and how the unique D_p violator m* sits relative to T and phi(T)."""
import sys, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
sys.path.insert(0, sys.path[0])
from anat2 import load, analyse
def lpp(m, J):
    phi = m.F[m.bot]; x = m.bot
    while True:
        y = m.L.join[J][phi[x]]
        if y == x: return x
        x = y
st = collections.Counter()
for f in sys.argv[1:]:
    for k, mf in enumerate(load(f)):
        m, cols, PJ, lam, mu, viol, ends = analyse(mf); v = viol[0]; le, h = m.le, m.h; phi = m.F[m.bot]
        J = m.bot
        for c in cols:
            if lam[c] is not None: J = m.L.join[J][lam[c]]
        T = lpp(m, J); pT = phi[T]
        JP = m.bot
        for x in PJ: JP = m.L.join[JP][lam[x]]
        TP = lpp(m, JP)
        rec = dict(vT=le[v][T], vpT=le[v][pT], v_eq_pT=(v == pT), hT=h[T], hpT=h[pT], pTinZ=phi[pT] == m.bot,
                   TisTop=(T == m.top), v_le_J=le[v][J], TP_top=(TP == m.top))
        for kk, val in rec.items(): st[(kk, val)] += 1
        st['models'] += 1
for k in sorted(st, key=str): print(k, st[k])
