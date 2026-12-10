# §34.3z³⁴⁸: worker brute-force re-check of brief run 39's counterexamples (own code; direct345/verify345.ctx for
# stages/world/DiagFree, own dip, violator, cut and restricted-stage search). Each function: True iff the model
# refutes the named statement.
import sys, json, glob, functools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
from ivl import stagesOf
def base(M):
    c = ctx(M); L, F, h, top, k, R, le, n = c['L'], c['F'], c['h'], c['top'], c['k'], c['R'], c['le'], c['n']
    phi = lambda q, z: functools.reduce(lambda v, rr: L.join[v][F[rr][z]], L.covers_dn[q], 0)
    Q = [q for q in R[k] if q != top and h[q] == k]
    rises = lambda q: le[q][c['A'][q]] and c['A'][q] != q
    dip = lambda q: c['lam'](q) is not None and le[L.meet[c['lam'](q)][phi(q, top)]][q]
    def Ex(x, y):
        dx = c['desc'](x); v = top
        for j in range(len(dx) - 1):
            if le[y][dx[j]]: v = L.meet[v][dx[j + 1]]
        return v
    def viol(q):          # extremal violator: R = all rows of R_k above q, w = Φ_q(⊤), any high y
        rows = [x for x in R[k] if le[q][x]]
        for y in range(n):
            if h[y] < k + 2: continue
            m = functools.reduce(lambda v, x: L.meet[v][Ex(x, y)], rows, top)
            if le[L.meet[m][phi(q, top)]][q]: return True
        return False
    def cut(w):
        if w == top or h[w] < k + 2: return False
        if not all(le[F[x][w]][w] for x in R[k] if le[x][w]): return False
        dom = [x for x in range(n) if le[x][w]]
        G = [[L.meet[F[x][y]][w] for y in range(n)] for x in range(n)]
        _, _, Rw = stagesOf(dom, le, w, 0, G, k, c['H'])
        return any(h[z] >= k + 1 for z in Rw[k])
    full = lambda q: all(rr in R[k - 1] for rr in L.covers_dn[q])
    phifix = lambda q: c['lam'](q) is not None and phi(q, c['lam'](q)) == q
    return c, Q, rises, dip, viol, cut, full, phifix
def SelfDip(M):
    c, Q, rises, dip, viol, cut, full, phifix = base(M)
    return c['world'] and c['df'] and not any(rises(q) or dip(q) or viol(q) for q in Q)
def DipOrCut(M):
    c = base(M)[0]
    return SelfDip(M) and not any(base(M)[5](w) for w in range(c['n']))
def NoCutPhiCertB(M):     # mutant of the lead: full-base Φ-fixed rows only
    c, Q, rises, dip, viol, cut, full, phifix = base(M)
    return DipOrCut(M) and not any(full(q) and phifix(q) for q in Q)
def NoCutPhiCert(M):      # the lead
    c, Q, rises, dip, viol, cut, full, phifix = base(M)
    return DipOrCut(M) and not any(phifix(q) for q in Q)
if __name__ == '__main__':
    B = '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run72/brief/cex/'
    for f in sorted(glob.glob(B + 'b39_*.json')):
        M = json.load(open(f)); nm = f.split('/')[-1]
        print(nm, 'SelfDip', SelfDip(M), 'DipOrCut', DipOrCut(M), 'NoCutPhiCertB', NoCutPhiCertB(M), 'NoCutPhiCert(lead) refuted', NoCutPhiCert(M))
