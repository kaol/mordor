"""brief431 independent checker for saved models (cex/ and runs/): lattice + monotonicity + cycle + world + statements.
Usage: python3 chk431.py MODEL.json [...]   (written from the statements; uses lib431 only)
Prints per model: lattice/monotone/cycle validity, world flags, and the statements
  U2  : u = F(bot,top) in R_2            (HubStage; lead)       AU : some flat z with u <= a(z)
  BU  : b(u) in R_1 (some flat x, F(x,u) <= x)                  TC : TopCore (some flat z, F(a z, top) = top)
  UF  : F(u, top) = top                                          XD : d = F(bot,u) is bot or F(d,u) not<= d
  HEC : some flat z with c_{i+1} <= m_i v F(a z, top) for all i  (= TC by topCore_iff_cover)
"""
import sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief431/probes')
from lib431 import load, Model, Cyc, world


def check(path):
    m = load(path)
    M = Model(m)
    n, le, F = M.n, M.le, M.F
    lat = all(any(True for _ in [0]) for _ in [0])
    try:
        for x in range(n):
            for y in range(n):
                M.join(x, y); M.meet(x, y)
        lat = True
    except StopIteration:
        lat = False
    mono = all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2]
               for y in range(n) for y2 in range(n) if le[y][y2])
    C = Cyc(M, m['sigma'])
    W = world(M, C)
    u = F[M.bot][M.top]; d = F[M.bot][u]
    flat = W['flat']
    TC = [z for z in flat if F[M.a(z)][M.top] == M.top]
    HEC = [z for z in flat if all(le[C.row(i + 1)][M.join(C.atom(i), F[M.a(z)][M.top])] for i in range(C.N))]
    out = dict(n=n, lattice=lat, monotone=mono, simple=W['simple'], N=C.N, Jtop=W['Jtop'], HU0=W['HU0'],
               HU1=W['HU1'], XT=W['XT'], XE=W['XE'], tight3=W['tight3'],
               U2=u in W['R'][2], AU=any(le[u][M.a(z)] for z in flat), BU=M.b(u) in flat,
               TC=bool(TC), HEC=bool(HEC), HEC_eq_TC=set(TC) == set(HEC), UF=F[u][M.top] == M.top,
               XD=(d == M.bot or not le[F[d][u]][d]), h_u=M.h[u])
    return out, M, C, W


if __name__ == '__main__':
    for p in sys.argv[1:]:
        print(p.split('/')[-1], check(p)[0], flush=True)
