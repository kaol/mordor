"""brief405 route405.py: SAMPLES ONLY.  For every stored HU_1 cycle model and its line join J, and every x in R_2 with
J !<= x, classify how x' = F(x, J) satisfies CrossStep: 'aboveJ', 'flat' (x' in R_1), 'b' (b(x') flat), 'a' (x' <= a(y)
for a flat y; also records whether y can be taken = x' itself, a flat point below x', or x's own route witness),
and how x itself is in R_2.  Purpose: suggest the decisive step of CrossStep_2; never evidence."""
import sys, glob, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bf405 import Model, load

files = sys.argv[1:] or sorted(f for f in glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json') if not f.endswith('index.json'))
C = collections.Counter(); ex = {}
for f in files:
    for i, m in enumerate(load(f)):
        if 'F' not in m or m.get('k', 2) != 2: continue
        try:
            M = Model(m); M.setF(m['F'])
        except Exception:
            continue
        if not M.mono or not M.HU(1): continue
        Ss = M.sc_sets()
        if not Ss: continue
        F = M.F; le = M.le; R = M.R; flat = M.flat; A = M.A; Bb = M.B
        for J in {M.Jof(S) for S in Ss}:
            if os.environ.get("JOUT") and J in R[2]: continue
            for x in R[2]:
                if le[J][x]: continue
                xr = 'flat' if x in flat else ('b' if Bb[x] in flat else 'a')
                xp = F[x][J]
                if le[J][xp]: r = 'aboveJ'
                elif xp in flat: r = 'flat'
                elif Bb[xp] in flat: r = 'b'
                elif any(le[xp][A[y]] for y in flat):
                    ws = [y for y in flat if le[xp][A[y]]]
                    r = 'a' + ('(x-flat-witness)' if x in flat and le[xp][A[x]] else '') + ('(J<=a(y))' if any(le[J][A[y]] for y in ws) else '')
                else: r = 'FAIL'
                C[(xr, r)] += 1; ex.setdefault((xr, r), (os.path.basename(f), J, x, xp))
for kk, c in sorted(C.items()): print(c, kk, ex[kk])
