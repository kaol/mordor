# Briefer run 33 (SAMPLES ONLY): LppCert over EVERY fix-free forward-closed colour set S (not only sinks):
# T_S = lpp_phi(join of the landings of S); holds iff (T_S in Z and Cert1) or phi(T_S) is a mu-fixed atom.
import sys, json, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mdl import M
pool = json.load(open(sys.argv[1])); cnt = collections.Counter()
for r in pool:
    m = M(r['sets'], r['F']); fx = m.fixset(); le = m.le
    for S in {frozenset(m.clos({c})) for c in m.cols()}:
        if S & fx: continue
        J = m.join_all([m.lam(c) for c in S])
        T = m.meet_all([t for t in range(m.n) if le[J][t] and le[m.phi[t]][t]])
        sink = all(m.clos({e}) == set(S) for e in S)
        ok = (T in m.Zs and m.cert1(T)) or m.phi[T] in fx
        cnt['sink' if sink else 'nonsink', 'ok' if ok else 'FAIL', 'fixbelowT' if any(le[q][T] for q in fx) else 'nofixbelowT'] += 1
for k, v in sorted(cnt.items()): print(k, v)
