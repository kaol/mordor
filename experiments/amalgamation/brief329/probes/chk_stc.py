# Briefer: independent check (mod.py) of STC/STCm on stored models: minimal fix-free forward-closed colour sets.
#   colour graph: c -> e iff e is a colour atom below lam(c).  S closed: c in S, c->e => e in S.
import sys, json
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/probes')
from mod import M
for f in sys.argv[1:]:
    Ms = json.load(open(f)); Ms = Ms if isinstance(Ms, list) else [Ms]
    for m in Ms:
        F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
        s = M(m['sets'], F)
        K = {c: {e for e in s.cols if s.lam(c) is not None and s.le[e][s.lam(c)]} for c in s.cols}
        def clos(X):
            X = set(X)
            while True:
                Y = X.union(*[K[c] for c in X])
                if Y == X: return frozenset(X)
                X = Y
        fx = {q for q in s.cols if s.fixed(q)}
        on2 = {x for p in s.cyc2() for x in p}
        Ss = sorted({clos({c}) for c in s.cols if not (clos({c}) & fx)}, key=len)
        print(f.split('/')[-1][:40], '|L|', s.n, 'H', s.h[s.top], 'mono', s.monotone(), 'W0', s.W0(), 'cols', s.cols,
              'fixed', sorted(fx), 'cyc2', s.cyc2())
        for S in Ss: print('   fixfree closed', sorted(S), 'lam', {c: s.lam(c) for c in S}, 'K', {c: sorted(K[c]) for c in S},
                           'has2cyc', bool(S & on2), 'off-cycle', sorted(S - on2))
