"""brief412 dd412.py: brute-force evaluation (independent, on lm412) of the descent statements.
DescIn   : every hinge item (p,c,t) has a descent point d_j (j >= 1, h >= 4) of p or of c with lam_p v lam_c <= d_j <= J.
DescCross: some q in S has consecutive descent points d_i >= J >= d_{i+1} (i+1 <= m, so d_{i+1} may be the line).
RowPJ    : some q in S has F(q,J) <= J.        HOtop: outputs only at T = top."""
import sys
from lm412 import *

def desc(M, q):
    w = M.L.top; ch = [w]
    while M.L.h[w] > 3:
        w = M.F[q][w]; ch.append(w)
        if len(ch) > M.n + 2: return None
    return ch

def descin_items(M):
    Lt = M.L; J = M.J(); bad = []
    for (p, c, t, U) in M.items():
        A = Lt.JN[M.lam(p)][M.lam(c)]
        ok = any(Lt.le[A][w] and Lt.le[w][J] for q in (p, c) for w in desc(M, q)[1:-1])
        if not ok: bad.append((p, c, t))
    return bad

def desccross(M):
    Lt = M.L; J = M.J()
    for q in M.S:
        ch = desc(M, q)
        for i in range(len(ch) - 1):
            if Lt.le[J][ch[i]] and Lt.le[ch[i + 1]][J]: return True
    return False

def rowpj(M):
    J = M.J(); return any(M.L.le[M.F[q][J]][J] for q in M.S)

def HOtop(M):
    Lt = M.L
    return all((not M.prefixed(t, Lt.top)) or M.out(c, t, Lt.top) for (p, c, t, U) in M.items())

def report(d, name=''):
    M = Mod(d); Lt = M.L; J = M.J()
    r = dict(name=name, n=Lt.n, S=M.S, cyc=M.cycle_ok(), J=J, Jtop=(J == Lt.top), HU0=M.HU0(), HO=M.HO(), HOtop=HOtop(M),
             closed=M.closed(), AllLow=M.AllLow(), PJ=M.PJ(), JOut=M.JOut(), DescInBad=descin_items(M), DescCross=desccross(M),
             RowPJ=rowpj(M), OAF=M.OAF())
    return r

if __name__ == '__main__':
    for f in sys.argv[1:]:
        d = load(f)
        if 'F' not in d or not d.get('S'): continue
        print(report(d, f.split('/')[-1]))

def edgecross_bad(M, J_only=False):
    """items where neither p's nor c's descent has a step w0 -> w with lo <= w0 (lo = lam_p v lam_c, or J if J_only) and
    w <= J (brute force over the descents)."""
    Lt = M.L; J = M.J(); bad = []
    for (p, c, t, U) in M.items():
        lo = J if J_only else Lt.JN[M.lam(p)][M.lam(c)]
        ok = False
        for q in (p, c):
            ch = desc(M, q)
            for i in range(len(ch) - 1):
                if Lt.le[lo][ch[i]] and Lt.le[ch[i + 1]][J]: ok = True
        if not ok: bad.append((p, c, t))
    return bad

def rowcross(M):
    return desccross(M)

def atompj(M):
    """some hinge-item atom t (t <= p ^ c, p -> c inside S, lam_c !<= lam_p) has F(t,J) <= J."""
    J = M.J(); Lt = M.L
    return any(Lt.le[M.F[t][J]][J] for (p, c, t, U) in M.items())

def aout_bad(M):
    """items where c !<= F(t, lam_p v lam_c) v t (A-output; implies JOut and HO)."""
    Lt = M.L
    return [(p, c, t) for (p, c, t, U) in M.items() if not M.out(c, t, Lt.JN[M.lam(p)][M.lam(c)])]

def meetout_bad(M):
    """items where c !<= F(t, U ^ J) v t (U = hinge top; implies JOut)."""
    Lt = M.L; J = M.J()
    return [(p, c, t) for (p, c, t, U) in M.items() if not M.out(c, t, Lt.MT[U][J])]

def phub_bad(M):
    """S-rows with no atom below p = F(bot, J)."""
    Lt = M.L; p = M.F[Lt.bot][M.J()]
    return [c for c in M.S if not any(Lt.le[a][c] and Lt.le[a][p] for a in Lt.atoms)]

def hubx_bad(M):
    """pairs (x, c): F(x,J) <= x, c in S with no atom below both c and x (the hub of rows_le_of_jout_closed)."""
    Lt = M.L; J = M.J()
    return [(x, c) for x in range(M.n) if Lt.le[M.F[x][J]][x] for c in M.S
            if not any(Lt.le[a][c] and Lt.le[a][x] for a in Lt.atoms)]

def rowfloor_bad(M):
    """RowFloor(2) fails at c in S: for every y <= J with h(y) >= 4 some atom a <= m(y) = meet_{atoms t} F(t,y) has
    a !<= c.  (RowFloor and HU_0 imply PHub: every S-row has an atom below F(bot, J).)"""
    Lt = M.L; J = M.J(); bad = []
    def m(y):
        r = Lt.top
        for t in Lt.atoms: r = Lt.MT[r][M.F[t][y]]
        return r
    for c in M.S:
        if not any(Lt.le[y][J] and Lt.h[y] >= 4 and all(Lt.le[a][c] for a in Lt.atoms if Lt.le[a][m(y)])
                   for y in range(M.n)):
            bad.append(c)
    return bad
