# brief run 35 (samples only): the repaired-row lift L2.  Over every (model, cut, violator c with M_c nonempty):
# G-row c = meet over m in M_c of F_w-row m.  If G-row c (descent from w) lands at p with h(p) = 2, phi(p) = c:
#   L2a: c mu-fixed in F;   L2b: some m in M_c is a Cert1 row of F;   L2c: some mu-fixed atom of F lies below some m in M_c
# split by: Tb_G at c holds (repairable at c) or not.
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
        V = sorted(set(c for c, _ in s.viol(w)))
        for c in V:
            Mc = [l for l in m.M2 if le[c][l] and le[l][w]]
            if not Mc: continue
            row = {}
            for y in range(n):
                if le[y][w]:
                    v = w
                    for l in Mc: v = meet[v][meet[F[l][y]][w]]
                    row[y] = v
            tbG = all(not le[row[y]][c] for y in s.hi if le[y][w])
            v = w; seen = []
            while v not in seen and h[v] > 2: seen.append(v); v = row[v]
            p = v if h[v] <= 2 else None
            if p is None or h[p] != 2 or F[bot][p] != c: continue
            tag = 'TbG' if tbG else 'noTbG'
            st[tag + ' fixedG'] += 1
            a = c in fxF; b = any(cert1(l) for l in Mc); cc = any(le[q][l] for q in fxF for l in Mc)
            st[tag + ' L2a ' + str(a)] += 1; st[tag + ' L2b ' + str(b)] += 1; st[tag + ' L2c ' + str(cc)] += 1
            st[tag + f' |Mc|={len(Mc)}'] += 1
            if not a: bad.append((tag, idx, x['src'], w, c, Mc, p))
print(dict(sorted(st.items())))
for b_ in bad[:20]: print(b_)
