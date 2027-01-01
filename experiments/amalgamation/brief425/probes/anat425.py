"""brief425 anat425.py -- SAMPLES ONLY (stored models; never evidence).  For each stored HU_1 simple-cycle model print:
N, h(J), HJ2, #D2 (diag points of R_2), maximal D2 elements with |J-part of covJ|, X1 (joint cover J <= join of covJ
over D2), DOM (some D2 point's covJ contains every D2 point's covJ meet J), witness generator types (a-route a(z) z flat;
b-route; flat), HJ2T (y in R_2, y <= F(y,T(y)), J <= covT(y)), and CGS."""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief425/probes')
from lib425 import Model, load, cycle_of

def run(path):
    m = load(path)
    M = Model(m)
    if not M.HU1: return None
    C = cycle_of(m, M)
    le, R, A, F = M.le, M.R, M.A, M.F
    R2 = sorted(R[2]); flat = sorted(R[1])
    D2 = [y for y in R2 if C.diag(y)]
    mx = [y for y in D2 if not any(y != z and le[y][z] for z in D2)]
    cj = {y: M.meet(C.covJ(y), C.J) for y in D2}
    joint = M.bigjoin(cj.values())
    X1 = le[C.J][joint]
    DOM = any(all(le[cj[z]][cj[y]] for z in D2) for y in D2)
    W = [y for y in D2 if le[C.J][C.covJ(y)]]
    agen = {A[z] for z in flat}
    bgen = [y for y in range(M.n) if M.B[y] in R[1]]
    def gtype(y):
        t = []
        if y in R[1]: t.append('F')
        if any(le[y][g] for g in agen): t.append('A')
        if any(le[y][g] for g in bgen): t.append('B')
        return ''.join(t)
    HJ2T = any(le[y][F[y][C.T(y)]] and le[C.J][C.covT(y)] for y in R2)
    CGS = any(le[C.J][A[y]] for y in R2)
    return dict(f=path.split('/')[-1][:40], N=C.N, hJ=M.h[C.J], H=M.h[M.top], n=M.n, HJ2=bool(W), nD2=len(D2), nmax=len(mx),
                maxcov=[M.h[cj[y]] for y in mx], X1=X1, DOM=DOM, wtypes=sorted({gtype(y) for y in W}),
                maxW=[y for y in W if y in mx], HJ2T=HJ2T, CGS=CGS)

if __name__ == '__main__':
    paths = sys.argv[1:]
    if len(paths) == 1 and paths[0].endswith('models_in.json'): paths = json.load(open(paths[0]))
    for p in paths:
        try:
            r = run(p)
        except AssertionError as ex:
            print(p.split('/')[-1], 'SKIP', ex); continue
        if r: print(r, flush=True)
