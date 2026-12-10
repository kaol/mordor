# brief run 35 (samples only): RestrictedCert1 for lines (RC1).  Over every (model, cut w, line m of Z below w) whose
# RESTRICTED row lands (from w) at p with h(p) = 2, p not in Z, phi(p) <= m:  is m a Cert1 row of F (lambda(m) not in Z,
# phi(lambda(m)) <= m)?  Split by hTbL(m): no high y <= w with F(m,y) ^ w an atom below m.  Also: for repaired mu_G-fixed
# atoms c (explore4), does some m in M_c have restricted landing p?
import sys, collections
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else '.')
from cutlib import C, load_pool
st = collections.Counter(); bad = []
for idx, (x, m) in enumerate(load_pool()):
    s = C(m); n, le, h, bot, F, meet = s.n, s.le, s.h, s.bot, s.F, s.meet
    fxF = set(q for q in m.atoms if m.fixed(q))
    def cert1(z):
        lam = m.lam(z); return lam is not None and F[bot][lam] != bot and le[F[bot][lam]][z]
    for w in s.cuts:
        for l in m.M2:
            if not le[l][w]: continue
            p = s.rlam(l, w)
            if p is None or h[p] != 2 or F[bot][p] == bot or not le[F[bot][p]][l]: continue
            tbl = all(not (h[meet[F[l][y]][w]] == 1) for y in s.hi if le[y][w])
            tag = 'hTbL' if tbl else 'noTbL'
            ok = cert1(l); st[tag + ' RC1 ' + str(ok)] += 1
            st[tag + ' phi(p) mu-fixed ' + str(F[bot][p] in fxF)] += 1
            if not ok: bad.append((tag, idx, x['src'], w, l, p))
print(dict(sorted(st.items())))
for b_ in bad[:20]: print(b_)
