# Briefer run 33 (definitional): find stored W0 models where a NON-sink fix-free closed colour set S has M_S not Cert1.
import sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mdl import M
pool = json.load(open(sys.argv[1])); out = []
for r in pool:
    m = M(r['sets'], r['F']); cols = m.cols(); fx = m.fixset()
    for S in {frozenset(m.clos({c})) for c in cols}:
        if S & fx: continue
        MS = m.meet_all([m.U(c) for c in S])
        if not m.cert1(MS):
            sinks = [T for T in {frozenset(m.clos({c})) for c in cols} if all(m.clos({e}) == set(T) for e in T)]
            print(r['src'], 'n', m.n, 'H', m.h[m.top], 'S', sorted(S), 'MS', MS, 'h', m.h[MS], 'inZ', MS in m.Zs,
                  'lam', {c: m.lam(c) for c in S}, 'U', {c: m.U(c) for c in S}, 'cyc', m.cyc2(), 'fix', fx, 'sinks', [sorted(T) for T in sinks])
            out.append(dict(sets=r['sets'], F=r['F'], src=r['src'], S=sorted(S)))
json.dump(out, open('scfull_cex_samples.json', 'w'))
