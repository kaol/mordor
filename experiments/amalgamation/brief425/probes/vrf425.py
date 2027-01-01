"""brief425 vrf425.py -- independent brute-force check of a stored model (sets, F, k, S, sigma) against the statements
of brief425/brief.md, built only on lib425.py (no code shared with bk423/enc423/vrf4xx).
Usage: python3 vrf425.py MODEL.json [MODEL2.json ...]
Prints, for the simple cycle sigma on S (every step checked to be a real row-graph edge):
  HU1, N, J, h(J), and the truth of
  HJ2   : some y in R_2 with y <= F(y, J v y) and J <= covJ(y)
  HJ2A  : some flat z and y <= a(z) with y <= F(y, J v y) and J <= covJ(y)          (lead)
  HJ2B  : some y below a b-route point g (F(x,g) <= x, x flat) with diag and cover (mutant)
  HJF   : some flat y with diag and cover (refuted relative)
  HJ2T  : some y in R_2 with y <= F(y, T(y)) and J <= covT(y)
  HJ2AT : some y <= a(z), z flat, with y <= F(y,T(y)) and J <= covT(y)
  HJD/HJDA/HJDF : dominated hinge cover (lib425.hjd) at some y in R_2 / at y = a(z), z flat (lead HJDa) / at a flat y
  CGS   : some y in R_2 with J <= a(y);  CGA: some flat z with J <= a(z) or J <= a(a(z));  CGB: some b-route y with J <= a(y)
"""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief425/probes')
from lib425 import Model, Cyc, load, cycle_of, hjd

def check(m):
    M = Model(m); C = Cyc(M, m['S'], m['sigma']) if m.get('sigma') else cycle_of(m, M)
    le, A, R = M.le, M.A, M.R
    flat = sorted(R[1])
    bgen = [g for g in range(M.n) if any(le[M.F[x][g]][x] for x in flat)]
    below = lambda gens: [y for y in range(M.n) if any(le[y][g] for g in gens)]
    wit = lambda y: C.diag(y) and le[C.J][C.covJ(y)]
    out = dict(HU1=M.HU1, N=C.N, J=C.J, hJ=M.h[C.J], H=M.h[M.top], n=M.n,
               HJ2=any(wit(y) for y in R[2]),
               HJ2A=any(wit(y) for y in below([A[z] for z in flat])),
               HJ2B=any(wit(y) for y in below(bgen)),
               HJF=any(wit(y) for y in flat),
               HJ2T=any(le[y][M.F[y][C.T(y)]] and le[C.J][C.covT(y)] for y in R[2]),
               CGS=any(le[C.J][A[y]] for y in R[2]),
               CGA=any(le[C.J][A[z]] or le[C.J][A[A[z]]] for z in flat),
               CGB=any(le[C.J][A[y]] for y in bgen),
               HJ2AT=any(le[y][M.F[y][C.T(y)]] and le[C.J][C.covT(y)] for y in below([A[z] for z in flat])),
               HJD=any(hjd(C, y) for y in R[2]), HJDA=any(hjd(C, A[z]) for z in flat), HJDF=any(hjd(C, y) for y in flat))
    return out

if __name__ == '__main__':
    for p in sys.argv[1:]:
        print(p.split('/')[-1], check(load(p)), flush=True)
