"""brief425 anat425c.py -- BANK REPLAY (stored models; a failure on a stored HU_1 simple-cycle model is a refutation,
a pass is never evidence).  For each stored model: HJD (some y in R_2), HJDA (y = a(z), z flat: the lead HJDa),
HJDF (y flat: mutant), HJ2A, HJ2 (lib425.hjd / Cyc.hj)."""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief425/probes')
from lib425 import Model, Cyc, load, cycle_of, hjd
paths = sys.argv[1:]
if len(paths) == 1 and paths[0].endswith('models_in.json'): paths = json.load(open(paths[0]))
for p in paths:
    m = load(p); M = Model(m)
    if not M.HU1: print(p.split('/')[-1], 'not HU1'); continue
    try: C = Cyc(M, m['S'], m['sigma']) if m.get('sigma') else cycle_of(m, M)
    except AssertionError as ex: print(p.split('/')[-1], 'SKIP', ex); continue
    le, A = M.le, M.A; flat = sorted(M.R[1])
    belowA = [y for y in range(M.n) if any(le[y][A[z]] for z in flat)]
    r = dict(n=M.n, N=C.N, hJ=M.h[C.J], HJD=any(hjd(C, y) for y in M.R[2]), HJDA=any(hjd(C, A[z]) for z in flat),
             HJDF=any(hjd(C, y) for y in flat), HJ2A=any(C.hj(y) for y in belowA), HJ2=any(C.hj(y) for y in M.R[2]))
    print(p.split('/')[-1][:44], r, flush=True)
