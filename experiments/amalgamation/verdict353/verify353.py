# §34.3z³⁵³: own brute-force check of brief run 41's counterexamples (stages by definition via verify345.ctx).
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
def digraph(M):
    c = ctx(M); k, R, h, top, le, A = c['k'], c['R'], c['h'], c['top'], c['le'], c['A']
    lam = c['lam']; good = lambda g: le[g][A[g]] or g in c['desc'](g)
    on = [q for q in range(c['n']) if h[q] == k and q != top]
    X = [q for q in on if q in R[k] and lam(q) is not None and le[q][lam(q)] and lam(q) != q and lam(q) not in R[k]]
    edge = lambda c_, e, mut=False: c_ != e and le[e][lam(c_)] and (mut or lam(e) != lam(c_))
    sinks = [q for q in X if not any(edge(q, e) for e in X)]
    def cyc(mut):
        S = set(X)
        while True:
            T = {q for q in S if any(edge(q, e, mut) for e in S)}
            if T == S: return sorted(S)
            S = T
    return dict(world=c['world'] and c['df'], n=c['n'], H=c['H'], X=X, lam={q: lam(q) for q in X}, sinks=sinks,
                good=[q for q in on if q in R[k] and good(q)], badsinks=[q for q in sinks if not good(q)],
                cycle=cyc(False), cycle_mut=cyc(True))
if __name__ == '__main__':
    for fn in sys.argv[1:]: print(fn.split('/')[-1], digraph(json.load(open(fn))))
