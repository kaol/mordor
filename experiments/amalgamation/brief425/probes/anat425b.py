"""brief425 anat425b.py -- SAMPLES ONLY.  Generator anatomy of HJ2 witnesses.  For a generator g, d(g) = the largest
y <= g with y <= F(y, J v y) (diag is closed under joins, so d(g) exists).  Prints, per stored HU_1 simple-cycle model:
  maxflat: the maximal flat points z;  for each, whether d(a(z)) is an HJ2 witness (diag + J <= covJ);
  HJ2A: some flat z with d(a(z)) a witness;  HJ2B: some b-route generator g (F(x,g) <= x, x flat) with d(g) a witness;
  allmax: every maximal flat z works;  T-forms: HJ2T at d(a(z)) (y <= F(y,T(y)), J <= covT(y))."""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief425/probes')
from lib425 import Model, load, cycle_of

def dhull(C, g):
    M = C.M
    ys = [y for y in range(M.n) if M.le[y][g] and C.diag(y)]
    d = M.bigjoin(ys)
    assert C.diag(d) and M.le[d][g]
    return d

def run(path):
    m = load(path); M = Model(m)
    if not M.HU1: return None
    C = cycle_of(m, M); le = M.le
    flat = sorted(M.R[1])
    maxflat = [z for z in flat if not any(z != w and le[z][w] for w in flat)]
    da = {z: dhull(C, M.A[z]) for z in flat}
    wit = lambda y: le[C.J][C.covJ(y)]
    witT = lambda y: le[y][M.F[y][C.T(y)]] and le[C.J][C.covT(y)]
    bgen = [g for g in range(M.n) if any(le[M.F[x][g]][x] for x in flat)]
    bmax = [g for g in bgen if not any(g != w and le[g][w] for w in bgen)]
    return dict(f=path.split('/')[-1][:38], N=C.N, hJ=M.h[C.J], nmaxflat=len(maxflat),
                maxflat_ok=[int(wit(da[z])) for z in maxflat], HJ2A=any(wit(da[z]) for z in flat),
                HJ2B=any(wit(dhull(C, g)) for g in bmax), HJ2F=any(wit(dhull(C, z)) for z in maxflat),
                allmax=all(wit(da[z]) for z in maxflat), HJ2AT=any(witT(da[z]) for z in flat),
                topR2=M.top in M.R[2])

if __name__ == '__main__':
    paths = sys.argv[1:]
    if len(paths) == 1 and paths[0].endswith('models_in.json'): paths = json.load(open(paths[0]))
    for p in paths:
        try: r = run(p)
        except AssertionError as ex: print(p.split('/')[-1], 'SKIP', ex); continue
        if r: print(r, flush=True)
