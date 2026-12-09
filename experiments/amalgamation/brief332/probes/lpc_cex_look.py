# Briefer run 33 (definitional): anatomy of an LPC / LPB counterexample model.
import sys, json, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__))))
from mdl import M
for f in sys.argv[1:]:
    for r in json.load(open(f)):
        m = M(r['sets'], r['F']); le, h = m.le, m.h; fx = m.fixset()
        print(f, 'n', m.n, 'H', h[m.top], 'W0', m.W0(), 'mono', m.mono(), 'fixed', sorted(fx), 'cols', m.cols())
        for c, d in m.cyc2():
            U, V = m.U(c), m.U(d); B = m.B(c, d); J = m.L.join[c][d]
            T = m.meet_all([t for t in range(m.n) if le[J][t] and le[m.phi[t]][t]]); E = m.phi[T]
            reg = 'R1' if le[J][B] else ('mixed' if le[c][U] != le[d][V] else 'R2')
            print('  cycle', (c, d), reg, 'J', J, 'h', h[J], 'B', B, 'hB', h[B], 'cert1(B)', m.cert1(B), 'lam(B)', m.lam(B), 'phi(lamB)', m.phi[m.lam(B)] if m.lam(B) is not None else None,
                  'T', T, 'hT', h[T], 'TinZ', T in m.Zs, 'phiT', E, 'h', h[E], 'phiT fixed', E in fx, 'fix<=T', [q for q in fx if le[q][T]], 'fix<=B', [q for q in fx if le[q][B]],
                  'B<=T', le[B][T], 'T<=B', le[T][B], 'atoms<=T', [a for a in m.atoms if le[a][T]], 'atoms<=phiT', [a for a in m.atoms if le[a][E]])
