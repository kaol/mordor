from lib import *
P = load()
def Phi(c, q, y):
    v = 0
    for r in c.L.covers_dn[q]: v = c.jn[v][c.F[r][y]]
    return v
for i in [7, 17, 43, 50, 52, 66, 96, 100, 123, 124, 155, 158, 175, 199, 220, 236, 237]:
    M = P[i]; c = Ctx(M)
    w = max(len(a) for a in [[x for x in range(c.n) if c.h[x] == j] for j in range(c.H + 1)])
    print(i, M['src'], 'k', c.k, 'n', c.n, 'H', c.H, 'maxlevelwidth', w)
