"""brief412 an412.py: sample analysis (NOT evidence) of stored models: F^max transfer and row-level sufficient conditions."""
import sys, glob
from lm412 import *

def desc(M, q):
    w = M.L.top; ch = [w]
    while M.L.h[w] > 3:
        w = M.F[q][w]; ch.append(w)
        if len(ch) > M.n + 2: return None
    return ch   # d_0 = top ... d_m = lam_q

def fmax(M):
    """greatest monotone F' agreeing with F on the S-descents: F'(x,y) = meet of d_{i+1}(q), q in S, x <= q, y <= d_i(q), i < m."""
    Lt = M.L; n = M.n
    fixed = []
    for q in M.S:
        ch = desc(M, q)
        for i in range(len(ch) - 1): fixed.append((q, ch[i], ch[i + 1]))
    F2 = [[Lt.top] * n for _ in range(n)]
    for x in range(n):
        for y in range(n):
            v = Lt.top
            for (q, d, w) in fixed:
                if Lt.le[x][q] and Lt.le[y][d]: v = Lt.MT[v][w]
            F2[x][y] = v
    return F2

def analyse(d, name):
    M = Mod(d); Lt = M.L
    if not (M.cycle_ok() and M.HU0() and M.HO()): return None
    J = M.J()
    if J == Lt.top: return None
    F2 = fmax(M)
    M2 = Mod({'sets': d['sets'], 'F': F2, 'S': M.S})
    ge = all(Lt.le[M.F[x][y]][F2[x][y]] for x in range(M.n) for y in range(M.n))
    same = all(desc(M2, q) == desc(M, q) for q in M.S)
    res = dict(name=name, n=Lt.n, J=J, ge=ge, same=same, HU0m=M2.HU0(), HOm=M2.HO(), Lowm=M2.AllLow(), PJm=M2.PJ(), JOutm=M2.JOut(), BJm=M2.BJ())
    # row-level sufficient conditions (on the original F)
    res['RowPJ'] = any(Lt.le[M.F[q][J]][J] for q in M.S)
    res['PenultJ'] = any(Lt.le[J][desc(M, q)[-2]] for q in M.S)
    rl = []; sl = []
    for (p, c, t, U) in M.items():
        A = Lt.JN[M.lam(p)][M.lam(c)]
        Ts = [T for T in range(M.n) if Lt.le[A][T] and Lt.le[T][J]]
        rl.append(any(Lt.le[M.F[q][T]][T] for q in M.S if Lt.le[t][q] for T in Ts))
        sl.append(any(Lt.le[M.F[q][T]][T] for q in (p, c) for T in Ts))
    res['RowLow'] = all(rl); res['SelfLow'] = all(sl)
    return res

if __name__ == '__main__':
    fs = sys.argv[1:]
    for f in fs:
        d = load(f)
        if 'F' not in d or not d.get('S'): continue
        r = analyse(d, f.split('/')[-1])
        if r: print(r)
