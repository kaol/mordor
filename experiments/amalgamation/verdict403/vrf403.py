"""§34.3z⁴⁰³ independent brute-force checker (written from the statements, no tester code): lattice from the model's
'sets' (order = inclusion), F as an index matrix. Prints monotonicity, HU_0/HU_1, the cycle set S (rows, landings,
edges, successor-closed), J, p = F(⊥,J), u = F(⊥,⊤), stages R_0..R_3, the column-J chain, and the statements
JFlat, JFlat≠⊤, JoinPost0, PStage2, UStage2, JoinStage2/3, ChainCross_1/_2."""
import json, sys
def check(path, quiet=False):
    m = json.load(open(path)); sets = [frozenset(i for i in range(64) if s >> i & 1) if isinstance(s, int) else frozenset(s) for s in m['sets']]; F = m['F']; k = m.get('k', 2); n = len(sets)
    le = [[sets[i] <= sets[j] for j in range(n)] for i in range(n)]
    bot = next(i for i in range(n) if all(le[i][j] for j in range(n))); top = next(i for i in range(n) if all(le[j][i] for j in range(n)))
    def join(x, y):
        ubs = [z for z in range(n) if le[x][z] and le[y][z]]
        return next(z for z in ubs if all(le[z][w] for w in ubs))
    h = [None] * n
    order = sorted(range(n), key=lambda i: len(sets[i]))
    for i in order:
        below = [j for j in range(n) if le[j][i] and j != i]
        h[i] = 0 if not below else 1 + max(h[j] for j in below)
    mono = all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n) for y2 in range(n) if le[y][y2])
    def HU(j): return all(not le[F[s][B]][s] for s in range(n) if h[s] <= j for B in range(n) if h[B] >= k + 2 and le[s][B])
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    def b(y):
        w = bot
        while F[w][y] != w: w = F[w][y]
        return w
    R = [{w for w in range(n) if le[w][bot]}]
    for _ in range(3):
        D = R[-1]; gen = D | {a(x) for x in D} | {y for y in range(n) if b(y) in D}
        R.append({w for w in range(n) if any(le[w][g] for g in gen)})
    def lam(q):
        w = top
        for _ in range(n + 1):
            if h[w] <= k + 1: return w
            w = F[q][w]
    rows = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    Ssets = m.get('S')
    S = m['S']; okS = bool(S) and all(c in rows for c in S) and all(any(e in S for e in E[c]) for c in S)
    J = bot
    for c in S: J = join(J, lam(c))
    p = F[bot][J]; u = F[bot][top]
    ch = [bot]
    for _ in range(n + 1): ch.append(F[ch[-1]][J])
    chs = []
    for x in ch:
        if x not in chs: chs.append(x)
    cc = lambda r: all(x in R[r] or le[J][x] for x in ch)
    res = dict(mono=mono, HU0=HU(0), HU1=HU(1), S_ok=okS, J=J, hJ=h[J], Jtop=J == top, p=p, hp=h[p], Fbp=F[bot][p], u=u,
               JFlat=F[bot][p] == bot, JoinPost0=le[J][F[p][J]], PStage2=p in R[2], UStage2=u in R[2],
               JS2=J in R[2], JS3=J in R[3], CC1=cc(1), CC2=cc(2), chain=chs)
    if not quiet: print(path.split('/')[-1], res)
    return res
if __name__ == '__main__':
    for pth in sys.argv[1:]: check(pth)
