"""brief405 gen405.py: SAMPLES ONLY.  How general is the column-closure property seen in replay405 (XA)?
For every stored HU_1 cycle model (and HU_0 models with 'HU0'), test, for B ranging over a class of columns:
  CLj(B): for every x in R_j:  F(x,B) in R_j  or  B <= F(x,B)        (j = 1, 2)
Classes: B = J (line join of a successor-closed S), B = an internal edge join, B any line join of a subset of rows,
B any element of height >= 4, B any element, B = top.  Prints the number of (model, B) pairs and failures per class."""
import sys, glob, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bf405 import Model, load

args = sys.argv[1:]
world = 1
if args and args[0] == 'HU0': world = 0; args = args[1:]
files = args or sorted(f for f in glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json') if not f.endswith('index.json'))
cnt = collections.Counter(); fl = collections.Counter(); ex = {}
for f in files:
    for i, m in enumerate(load(f)):
        if 'F' not in m or m.get('k', 2) != 2: continue
        try:
            M = Model(m); M.setF(m['F'])
        except Exception:
            continue
        if not M.mono or not M.HU(world): continue
        if world == 0 and M.HU(1): continue
        Ss = M.sc_sets()
        if not Ss and 'NOCYC' not in os.environ: continue
        if 'NOCYC' in os.environ and Ss: continue
        F = M.F; le = M.le; R = M.R; n = M.n
        def CL(j, B): return all(F[x][B] in R[j] or le[B][F[x][B]] for x in R[j])
        classes = {}
        classes['J'] = {M.Jof(S) for S in Ss}
        Ssc = M.max_sc()
        classes['edgejoin'] = {M.join(M.lam[c], M.lam[e]) for c in Ssc for e in M.E[c] if e in Ssc}
        classes['h>=4'] = {B for B in range(n) if M.h[B] >= 4}
        classes['all'] = set(range(n))
        classes['top'] = {M.top}
        lines = sorted({M.lam[c] for c in M.rows})
        lj = set()
        for c in M.rows:
            for d in M.rows:
                lj.add(M.join(M.lam[c], M.lam[d]))
        classes['pairlinejoin'] = lj
        classes['line'] = set(lines)
        jc = set(lines); ch = True
        while ch:
            ch = False
            for x in list(jc):
                for y in list(jc):
                    z = M.join(x, y)
                    if z not in jc: jc.add(z); ch = True
        classes['linejoinclosure'] = jc - set(lines)
        classes['above_a_line_h>=4'] = {B for B in range(n) if M.h[B] >= 4 and any(le[l][B] for l in lines)}
        classes['joins_of_h3'] = {M.join(x, y) for x in range(n) for y in range(n) if M.h[x] == 3 and M.h[y] == 3 and x != y}
        for nm, Bs in classes.items():
            for B in Bs:
                for j in (1, 2):
                    cnt[(nm, j)] += 1
                    if not CL(j, B):
                        fl[(nm, j)] += 1; ex.setdefault((nm, j), (os.path.basename(f), B))
for key in sorted(cnt): print(key, 'pairs', cnt[key], 'failures', fl[key], ex.get(key, ''))
