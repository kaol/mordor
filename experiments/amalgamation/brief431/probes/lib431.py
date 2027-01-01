"""brief431 independent brute force (written from the statements, not from vrf4xx).

Model format (as banked): sets = list of bitmasks (element i is the down-set of join-irreducibles, or any set
representation ordered by inclusion), F = n x n matrix of element indices, S = cycle rows, sigma = {row: successor}.

Definitions (k = 2):
  h = height (longest chain from bot); lam(q) = first point of height <= 3 on (F q)^i top;
  rows = height-2 q with q < lam(q); edge b0 -> b1 iff b1 != b0, b1 <= lam(b0), lam(b1) != lam(b0).
  a(x) = gfp of F(x, .) (Kleene from top); b(y) = lfp of F(., y) (Kleene from bot).
  R_0 = {bot}; R_{j+1} = down(R_j u a(R_j) u b^-1(R_j)), exact.
  HT at s: every B >= s with h(B) >= 4 has F(s, B) not <= s.  HU_0 = HT at bot.
  flat = R_1.  U = {y : F(y, top) = top}.  u = F(bot, top).
  cycle: c_0 -> c_1 -> ... from sigma (must be one cycle through all of S and every step an edge).
  m_i = c_i meet c_{i+1} (edge atoms); trace atoms = atoms below some row of the cycle.
"""
import json


def load(path_or_model):
    m = path_or_model
    if isinstance(m, str):
        m = json.load(open(m))
    if isinstance(m, list):
        m = m[0]
    return m


class Model:
    def __init__(self, m):
        self.m = m
        sets = m['sets']
        self.F = F = m['F']
        self.n = n = len(sets)
        self.le = le = [[(sets[i] & sets[j]) == sets[i] for j in range(n)] for i in range(n)]
        order = sorted(range(n), key=lambda i: bin(sets[i]).count('1'))
        h = [0] * n
        for i in order:
            below = [j for j in range(n) if le[j][i] and j != i]
            h[i] = 1 + max(h[j] for j in below) if below else 0
        self.h = h
        self.bot = next(i for i in range(n) if all(le[i][j] for j in range(n)))
        self.top = next(i for i in range(n) if all(le[j][i] for j in range(n)))
        self._a = {}
        self._b = {}

    def join(self, x, y):
        le, n = self.le, self.n
        ub = [z for z in range(n) if le[x][z] and le[y][z]]
        return next(z for z in ub if all(le[z][w] for w in ub))

    def meet(self, x, y):
        le, n = self.le, self.n
        lb = [z for z in range(n) if le[z][x] and le[z][y]]
        return next(z for z in lb if all(le[w][z] for w in lb))

    def a(self, x):
        if x not in self._a:
            w = self.top
            while self.F[x][w] != w:
                w = self.F[x][w]
            self._a[x] = w
        return self._a[x]

    def b(self, y):
        if y not in self._b:
            w = self.bot
            while self.F[w][y] != w:
                w = self.F[w][y]
            self._b[y] = w
        return self._b[y]

    def desc(self, x, start=None):
        w = self.top if start is None else start
        out = [w]
        while self.F[x][w] != w:
            w = self.F[x][w]
            out.append(w)
        return out

    def lam(self, q):
        w = self.top
        for _ in range(self.n + 2):
            if self.h[w] <= 3:
                return w
            w = self.F[q][w]
        return None

    def down(self, S):
        return {w for w in range(self.n) if any(self.le[w][g] for g in S)}

    def stages(self, J=3):
        R = [self.down({self.bot})]
        for _ in range(J):
            gen = set(R[-1]) | {self.a(x) for x in R[-1]} | {y for y in range(self.n) if self.b(y) in R[-1]}
            R.append(self.down(gen))
        return R

    def HT(self, s):
        F, le, h = self.F, self.le, self.h
        return all(not le[F[s][B]][s] for B in range(self.n) if h[B] >= 4 and le[s][B])

    def pins(self, s):
        F, le, h = self.F, self.le, self.h
        return [B for B in range(self.n) if h[B] >= 4 and le[s][B] and le[F[s][B]][s]]

    def is_edge(self, b0, b1):
        lb0, lb1 = self.lam(b0), self.lam(b1)
        return b1 != b0 and lb0 is not None and lb1 is not None and self.le[b1][lb0] and lb1 != lb0

    def is_row(self, q):
        l = self.lam(q)
        return self.h[q] == 2 and l is not None and self.le[q][l] and l != q


class Cyc:
    """The encoder's chosen cycle (sigma)."""
    def __init__(self, M, sigma):
        self.M = M
        sig = {int(k): int(v) for k, v in sigma.items()}
        c0 = min(sig)
        cyc = [c0]
        while sig[cyc[-1]] != c0:
            cyc.append(sig[cyc[-1]])
            assert len(cyc) <= len(sig)
        self.ok_perm = len(cyc) == len(sig)
        self.c = cyc
        self.N = len(cyc)
        self.ok_edges = all(M.is_row(x) for x in cyc) and all(M.is_edge(cyc[i], cyc[(i + 1) % self.N])
                                                            for i in range(self.N))
        self.lines = [M.lam(x) for x in cyc]
        J = M.bot
        for l in self.lines:
            J = M.join(J, l)
        self.J = J
        self.m = [M.meet(cyc[i], cyc[(i + 1) % self.N]) for i in range(self.N)]
        self.trace = sorted({t for t in range(M.n) if M.h[t] == 1 and any(M.le[t][x] for x in cyc)})

    def row(self, i):
        return self.c[i % self.N]

    def atom(self, i):
        return self.m[i % self.N]


def world(M, C):
    """Return a dict of the hypothesis flags on cycle C."""
    R = M.stages(3)
    flat = R[1]
    HU0 = M.HT(M.bot)
    HU1 = HU0 and all(M.HT(t) for t in range(M.n) if M.h[t] == 1)
    XT = all(M.HT(t) for t in C.trace)
    XE = all(M.HT(t) for t in set(C.m))
    tight3 = all(M.h[z] <= 3 for z in R[3])
    return dict(HU0=HU0, HU1=HU1, XT=XT, XE=XE, Jtop=C.J == M.top, tight3=tight3, flat=flat, R=R,
                simple=C.ok_perm and C.ok_edges, m_ht=all(M.h[t] == 1 for t in C.m))
