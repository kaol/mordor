# Briefer run 33: definitional model API (plain Python on the full table F; no SAT).
# W0 is checked through (T): a(bot) = bot, h(top) >= 3, n1, and for every row x of Z (bot included) and every column y of
# height >= 3: not y <= F(x, y) (Ta) and not F(x, y) <= x (Tb; at x = bot this is ZT's phi(y) != bot).
import sys, itertools
sys.path.insert(0, '/home/user/mordor/experiments/separation')
from separator_stages import Lat


class M:
    def __init__(s, sets, F):
        s.L = L = Lat(sets); s.F = F; s.n = n = L.n; s.le = L.le; s.h = h = L.rank; s.bot = L.bot; s.top = L.top
        s.phi = F[s.bot]; s.Z = [y for y in range(n) if s.phi[y] == s.bot]; s.Zs = set(s.Z)
        s.atoms = [x for x in range(n) if h[x] == 1]; s.hi = [y for y in range(n) if h[y] > 2]
        s._d = {}

    def desc(s, x):
        if x not in s._d:
            z = s.top; out = []
            while z not in out: out.append(z); z = s.F[x][z]
            s._d[x] = out
        return s._d[x]

    def lidx(s, x): return next((j for j, z in enumerate(s.desc(x)) if s.h[z] <= 2), None)

    def lam(s, x):
        j = s.lidx(x); return None if j is None else s.desc(x)[j]

    def U(s, x):                                  # last high descent element of row x
        j = s.lidx(x); return None if not j else s.desc(x)[j - 1]

    def mono(s):
        le, F, n = s.le, s.F, s.n
        return all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n) for y2 in range(n) if le[y][y2])

    def W0(s):
        le, F, h = s.le, s.F, s.h
        if h[s.top] < 3: return False
        if any(y != s.bot and le[y][s.phi[y]] for y in range(s.n)): return False       # a(bot) = bot
        if not any(h[z] == 2 for z in s.Z): return False                               # n1
        for x in s.Z:
            for y in s.hi:
                if le[y][F[x][y]] or le[F[x][y]][x]: return False                       # Ta, Tb (ZT at x = bot)
        return True

    # ---- colours, K, mu
    def cols(s):
        return [c for c in s.atoms if c in s.Zs and any(s.phi[w] == c for w in range(s.n))]

    def fixed(s, q):
        p = s.lam(q); return q in s.Zs and s.h[q] == 1 and p is not None and p not in s.Zs and s.phi[p] == q

    def fixset(s): return {q for q in s.atoms if s.fixed(q)}

    def K(s, c): return {e for e in s.cols() if s.le[e][s.lam(c)]}

    def clos(s, X):
        X = set(X); fr = list(X)
        while fr:
            x = fr.pop()
            for e in s.K(x):
                if e not in X: X.add(e); fr.append(e)
        return X

    def cyc2(s):
        Za = [a for a in s.atoms if a in s.Zs]
        return [(c, d) for c, d in itertools.combinations(Za, 2) if s.lam(c) == d and s.lam(d) == c]

    def B(s, c, d): return s.L.meet[s.U(c)][s.U(d)]

    def cert1(s, z):
        p = s.lam(z)
        return z in s.Zs and z != s.bot and p is not None and p not in s.Zs and s.le[s.phi[p]][z]

    def meet_all(s, xs):
        m = s.top
        for x in xs: m = s.L.meet[m][x]
        return m

    def join_all(s, xs):
        m = s.bot
        for x in xs: m = s.L.join[m][x]
        return m
