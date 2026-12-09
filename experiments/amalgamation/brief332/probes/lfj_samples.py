# Briefer run 33 (SAMPLES ONLY): for fix-free closed S, is some mu-fixed atom below J_S (join of landings)?  below T_S?
import sys, json, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mdl import M
pool = json.load(open(sys.argv[1])); cnt = collections.Counter()
for r in pool:
    m = M(r['sets'], r['F']); fx = m.fixset(); le = m.le
    for S in {frozenset(m.clos({c})) for c in m.cols()}:
        if S & fx: continue
        J = m.join_all([m.lam(c) for c in S]); T = m.meet_all([t for t in range(m.n) if le[J][t] and le[m.phi[t]][t]])
        cnt['J' if any(le[q][J] for q in fx) else 'notJ', 'T' if any(le[q][T] for q in fx) else 'notT', 'n%d H%d' % (m.n, m.h[m.top]), r['src'].split('/')[-1][:40]] += 1
for k, v in sorted(cnt.items()): print(v, k)
