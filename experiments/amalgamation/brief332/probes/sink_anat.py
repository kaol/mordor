# Briefer run 33 (SAMPLES ONLY): anatomy of fix-free forward-closed colour sets in stored W0 models.
import sys, json, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mdl import M

pool = json.load(open(sys.argv[1]))
cnt = collections.Counter(); ex = []
for r in pool:
    m = M(r['sets'], r['F']); cols = m.cols(); fx = m.fixset(); le = m.le; h = m.h
    cy = m.cyc2()
    closed = {frozenset(m.clos({c})) for c in cols}
    ff = [S for S in closed if not (S & fx)]
    sinks = [S for S in closed if all(m.clos({e}) == set(S) for e in S)]
    cnt['models'] += 1
    if cy: cnt['has2cyc'] += 1
    if ff: cnt['hasFF'] += 1
    for S in ff:
        US = [m.U(c) for c in S]; MS = m.meet_all(US)
        LS = [m.lam(c) for c in S]
        tag = ('sink' if S in sinks else 'nonsink')
        cnt[tag, 'MS_cert1' if m.cert1(MS) else 'MS_notcert1'] += 1
        cnt[tag, 'MS_h%d' % h[MS], 'inZ' if MS in m.Zs else 'notZ'] += 1
        # the fixed atom of Cert1 at M_S
        if m.cert1(MS):
            q = m.phi[m.lam(MS)]
            cnt[tag, 'q_in_S' if q in S else 'q_outside_S'] += 1
        # fixed atoms below M_S
        cnt[tag, 'fixbelowMS' if any(le[q][MS] for q in fx) else 'nofixbelowMS'] += 1
        # least prefixed point above the join of the landings
        JL = m.join_all(LS)
        pre = [t for t in range(m.n) if le[JL][t] and le[m.phi[t]][t]]
        T = m.meet_all(pre)
        cnt[tag, 'lppL_h%d' % h[T]] += 1
        cnt[tag, 'fix below lpp' if any(le[q][T] for q in fx) else 'no fix below lpp'] += 1
        cnt[tag, 'fix below phi(lpp)' if any(le[q][m.phi[T]] for q in fx) else 'no fix below phi(lpp)'] += 1
        if S in sinks and len(S) != 2: ex.append(r['src'])
    for c, d in cy:
        B = m.B(c, d); u, v = m.U(c), m.U(d)
        reg = 'R1' if le[m.L.join[c][d]][B] else ('mixed' if (le[c][u]) != (le[d][v]) else 'R2')
        cnt['cyc', reg] += 1
        cnt['cyc', reg, 'Bcert1' if m.cert1(B) else 'Bnot'] += 1
        J = m.L.join[c][d]
        pre = [t for t in range(m.n) if le[J][t] and le[m.phi[t]][t]]
        T = m.meet_all(pre)
        cnt['cyc', reg, 'lpp(c+d) h%d' % h[T], 'inZ' if T in m.Zs else 'notZ'] += 1
        # the fixed atom q = phi(lambda(B)) and its relation to the cycle
        if m.cert1(B):
            q = m.phi[m.lam(B)]; lq = m.lam(q)
            cnt['cyc', reg, 'lam(q)=lam(B)' if lq == m.lam(B) else 'lam(q)!=lam(B)'] += 1
            cnt['cyc', reg, 'q<=c+d' if le[q][J] else 'q not<= c+d'] += 1
            cnt['cyc', reg, 'q<=phi(lpp)' if le[q][m.phi[T]] else 'q not<=phi(lpp)'] += 1
            cnt['cyc', reg, '#fix=%d' % len(fx)] += 1
            cnt['cyc', reg, 'c<=lam(q)' if le[c][lq] else '-', 'd<=lam(q)' if le[d][lq] else '-'] += 1
for k, v in sorted(cnt.items(), key=lambda kv: str(kv[0])): print(k, v)
print('non-2-cycle fix-free sinks:', ex[:5])
