"""brief405 chk405.py: brute-force check of a model JSON (sets, F, k, S) from the statements, via bf405 (no tester
code).  Prints monotonicity, HU_0, HU_1, whether S is a successor-closed set of rows, J, p, u, b(u), the chain, the
sizes of R_1, R_2, and every statement of brief run 60:
  CC2 (ChainCross_2), XA (CrossStep_2), XS/XB (CrossStep on post-fixed points), LX (CrossStep at every join of <= 3
  landings), JB (JBridge: a flat y with J <= F(y,J)), JBT (a bridge), U2T, JFn, PS2, JS2, JS3, JP0.
usage: chk405.py model.json [...]   (a list file is checked entry by entry)"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bf405 import Model, load

for path in sys.argv[1:]:
    for i, m in enumerate(load(path)):
        M = Model(m, m.get('k', 2)); M.setF(m['F'])
        S = m.get('S') or sorted(M.max_sc())
        okS = bool(S) and all(c in M.rows for c in S) and all(any(e in S for e in M.E[c]) for c in S)
        st = M.stats(S) if okS else {}
        F = M.F; le = M.le; R = M.R
        lines = sorted({M.lam[c] for c in M.rows})
        Bs = set()
        for r in range(1, 4):
            for T in itertools.combinations(M.rows, r):
                z = M.bot
                for c in T: z = M.join(z, M.lam[c])
                Bs.add(z)
        LX = all(F[x][B] in R[2] or le[B][F[x][B]] for B in Bs for x in R[2] if not le[B][x])
        out = dict(mono=M.mono, HU0=M.HU(0), HU1=M.HU(1), S=S, S_ok=okS, n=M.n, top=M.top, R1=len(R[1]), R2=len(R[2]), LX=LX)
        if okS:
            J = st['J']
            out.update({k: st[k] for k in ('J', 'p', 'u', 'hu', 'bu', 'chain', 'CC2', 'XA', 'XS', 'XB', 'U2T', 'JFn', 'PS2', 'JS2', 'JS3', 'JP0')})
            out['JB'] = any(le[J][F[y][J]] for y in M.flat)
            out['JBT'] = any(F[y][M.top] == M.top for y in M.flat)
        print(os.path.basename(path), i, m.get('col', ''), out)
