# Briefer run 33 (SAMPLES ONLY): T = lpp_phi(c v d) for 2-cycles in stored W0 models.
import sys, json, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mdl import M
pool = json.load(open(sys.argv[1])); cnt = collections.Counter()
for r in pool:
    m = M(r['sets'], r['F']); le, h, mt, jn = m.le, m.h, m.L.meet, m.L.join
    for c, d in m.cyc2():
        U, V = m.U(c), m.U(d); B = m.B(c, d); J = jn[c][d]
        reg = 'R1' if le[J][B] else 'R2'
        T = m.meet_all([t for t in range(m.n) if le[J][t] and le[m.phi[t]][t]]); E = m.phi[T]
        k = [reg]
        k.append('B=T' if B == T else ('B=phiT' if B == E else 'B other'))
        k.append('UT h%d %s' % (h[mt[U][T]], 'Z' if mt[U][T] in m.Zs else 'nZ'))
        k.append('B<=T' if le[B][T] else 'B!<=T')
        k.append('T in descs: ' + ','.join(nm for nm, x in (('c', c), ('d', d), ('B', B), ('J', J), ('lamB', m.lam(B))) if T in m.desc(x)))
        k.append('phi(E)=%s' % ('bot' if m.phi[E] == m.bot else 'nz'))
        k.append('T<=U|V' if le[T][jn[U][V]] else 'T!<=U|V')
        k.append('J join B prefixed' if le[m.phi[jn[J][B]]][jn[J][B]] else 'JvB not pre')
        k.append('T=JvB' if T == jn[J][B] else 'T!=JvB')
        cnt[tuple(k)] += 1
for k, v in sorted(cnt.items()): print(v, k)
