"""§34.3z⁴⁰⁴ independent brute-force check (from the statements): HU_0/HU_1, S successor-closed, u, J, R_1, the lines of
S with flatness and a(·), and AU / LU / LJ."""
import json, sys
def check(m):
    sets = m['sets']; F = m['F']; n = len(sets); S = m['S']
    le = [[(sets[i] & sets[j]) == sets[i] for j in range(n)] for i in range(n)]
    h = [None] * n
    for i in sorted(range(n), key=lambda i: bin(sets[i]).count('1')):
        bl = [j for j in range(n) if le[j][i] and j != i]; h[i] = 0 if not bl else 1 + max(h[j] for j in bl)
    top = max(range(n), key=lambda i: h[i]); bot = min(range(n), key=lambda i: h[i])
    mono = all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n) for y2 in range(n) if le[y][y2])
    HU = lambda j: all(not le[F[s][B]][s] for s in range(n) if h[s] <= j for B in range(n) if h[B] >= 4 and le[s][B])
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    def b(y):
        w = bot
        while F[w][y] != w: w = F[w][y]
        return w
    R0 = {bot}; gen = R0 | {a(bot)} | {y for y in range(n) if b(y) == bot}
    R1 = {w for w in range(n) if any(le[w][g] for g in gen)}
    def lam(q):
        w = top
        for _ in range(n + 1):
            if h[w] <= 3: return w
            w = F[q][w]
    rows = [q for q in range(n) if h[q] == 2 and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    okS = bool(S) and all(c in rows and any(e in S for e in E[c]) for c in S)
    def join(x, y):
        ub = [z for z in range(n) if le[x][z] and le[y][z]]
        return next(z for z in ub if all(le[z][w] for w in ub))
    J = bot
    for c in S: J = join(J, lam(c))
    u = F[bot][top]; lines = sorted({lam(c) for c in S})
    AU = any(le[u][a(y)] for y in R1)
    LU = any(F[bot][l] == bot and le[u][a(l)] for l in lines)
    LJ = any(F[bot][l] == bot and le[J][a(l)] for l in lines)
    return dict(mono=mono, HU0=HU(0), HU1=HU(1), S_ok=okS, u=u, J=J, lines=lines, flat=[l for l in lines if F[bot][l] == bot],
                a_lines=[a(l) for l in lines], AU=AU, LU=LU, LJ=LJ)
if __name__ == '__main__':
    for p in sys.argv[1:]:
        ms = json.load(open(p)); ms = ms if isinstance(ms, list) else [ms]
        for m in ms: print(p[:50], m.get('col'), check(m))
