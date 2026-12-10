# §34.3z³⁴⁷: brute-force re-check (direct345/verify345.ctx: stages by definition, a/b by Kleene iteration).
# FullBaseExists(M) is True iff M refutes "in W(k)+DiagFree(k) some on-time q ∈ R_k has all lower covers in R_{k-1}".
# LateCover(M) is True iff M refutes LateCover (some on-time q in the late-cover configuration with Φ_q(λ) ≠ q).
import sys, json, glob
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
def FullBaseExists(M):
    c = ctx(M); k, R, h, L, top = c['k'], c['R'], c['h'], c['L'], c['top']
    return c['world'] and c['df'] and not any(all(r in R[k - 1] for r in L.covers_dn[q]) for q in R[k] if q != top and h[q] == k)
def LateCover(M):
    c = ctx(M); k, R, h, L, top, F, le = c['k'], c['R'], c['h'], c['L'], c['top'], c['F'], c['le']
    phi = lambda q, z: __import__('functools').reduce(lambda v, rr: L.join[v][F[rr][z]], L.covers_dn[q], 0)
    for q in R[k]:
        if q == top or h[q] != k: continue
        l = c['lam'](q)
        if l is None or not le[q][l] or l == q or l == top: continue
        if le[L.meet[l][phi(q, top)]][q] and phi(q, l) != q: return c['world']
    return False
if __name__ == '__main__':
    out = []
    for f in sorted(glob.glob('pc3_*.json')):
        if 'loc' in f or 'nodf' in f: continue
        for M in json.load(open(f)):
            if M['col'] == 'FB': out.append((len(ctx(M)['L'].S) if hasattr(ctx(M)['L'], 'S') else 0, f, M))
    print('FB models', len(out), 'all refute:', all(FullBaseExists(M) for _, _, M in out))
    print('LateCover refuted by any FB model:', any(LateCover(M) for _, _, M in out))
