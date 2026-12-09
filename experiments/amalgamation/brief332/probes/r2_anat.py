# Briefer run 33 (SAMPLES ONLY): anatomy of 2-cycles (R1 / R2) in stored W0 models.
import sys, json, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mdl import M
pool = json.load(open(sys.argv[1])); cnt = collections.Counter()
for r in pool:
    m = M(r['sets'], r['F']); le, h, J_ = m.le, m.h, m.L.join
    for c, d in m.cyc2():
        U, V = m.U(c), m.U(d); B = m.B(c, d); J = J_[c][d]
        reg = 'R1' if le[J][B] else 'R2'
        pre = [t for t in range(m.n) if le[J][t] and le[m.phi[t]][t]]; T = m.meet_all(pre)
        lB = m.lam(B); q = m.phi[lB]; lq = m.lam(q)
        line = dict(reg=reg, n=m.n, H=h[m.top], hJ=h[J], JinZ=J in m.Zs, hB=h[B], hT=h[T], phiT=m.phi[T], hphiT=h[m.phi[T]],
                    q=q, B=B, q_is_B=q == B, lamB=lB, lamq=lq, c_le_lamB=le[c][lB], d_le_lamB=le[d][lB],
                    iB=m.lidx(B), ic=m.lidx(c), id=m.lidx(d),
                    UV_U_le_V=le[U][V], q_le_U=le[q][U], q_le_V=le[q][V],
                    # rows above q: does every Z-row above q land at lam(q)?
                    T_eq_U_join_c=T == J_[U][c], lamB_le_T=le[lB][T])
        if reg == 'R2' or cnt[reg] < 3: print(line)
        cnt[reg] += 1
print(cnt)
