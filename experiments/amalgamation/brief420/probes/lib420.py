"""brief420 lib420.py -- outside briefer's own brute force (written from the statements; shares no code with
vrf405/vrf416/vrf419/vrf417).  A model is a JSON dict with 'sets' (bitmask per element, order = inclusion), 'F'
(F[x][y] element index), optionally 'S' (cycle set) and 'k' (level, default 2).

Definitions (frontier §1, k = 2):
  h = longest-chain height from bot; flat(y) <=> F(bot,y) = bot; a(x) = gfp of F(x,.) (descent from top);
  b(y) = lfp of F(.,y) (ascent from bot); R_0 = down(bot), R_{j+1} = down(R_j u a(R_j) u b^-1(R_j));
  lam_q = first point of height <= k+1 on the descent top, F(q,top), F(q,F(q,top)), ...;
  rows = q with h(q) = k, q < lam_q;  edge c -> e iff e != c, e <= lam_c, lam_e != lam_c;
  HU_j: for every s with h(s) <= j and every B >= s with h(B) >= k+2: not F(s,B) <= s;
  cycle set S: nonempty set of rows, every member has an S-successor;
  hingeTop(s, L0, L1) = least z with L0 v L1 <= z and F(s,z) <= z.
"""
import json


class M:
    def __init__(self, m):
        if isinstance(m, list):
            m = m[0]
        self.raw = m
        self.sets = sets = m['sets']
        self.F = F = m['F']
        self.k = m.get('k', 2)
        self.S = list(m.get('S') or [])
        n = self.n = len(sets)
        self.le = le = [[(sets[i] & sets[j]) == sets[i] for j in range(n)] for i in range(n)]
        order = sorted(range(n), key=lambda i: bin(sets[i]).count('1'))
        h = [0] * n
        for i in order:
            h[i] = max([h[j] + 1 for j in range(n) if le[j][i] and j != i], default=0)
        self.h = h
        self.bot = next(i for i in range(n) if all(le[i][j] for j in range(n)))
        self.top = next(i for i in range(n) if all(le[j][i] for j in range(n)))
        self._a = {}
        self._b = {}
        # monotonicity check
        for x in range(n):
            for y in range(n):
                for x2 in range(n):
                    if le[x][x2] and not le[F[x][y]][F[x2][y]]:
                        raise ValueError('F not monotone in x')
                for y2 in range(n):
                    if le[y][y2] and not le[F[x][y]][F[x][y2]]:
                        raise ValueError('F not monotone in y')

    def join(self, x, y):
        ub = [z for z in range(self.n) if self.le[x][z] and self.le[y][z]]
        return next(z for z in ub if all(self.le[z][w] for w in ub))

    def meet(self, x, y):
        lb = [z for z in range(self.n) if self.le[z][x] and self.le[z][y]]
        return next(z for z in lb if all(self.le[w][z] for w in lb))

    def a(self, x):
        if x not in self._a:
            z = self.top
            while self.F[x][z] != z:
                z = self.F[x][z]
            self._a[x] = z
        return self._a[x]

    def b(self, y):
        if y not in self._b:
            z = self.bot
            while self.F[z][y] != z:
                z = self.F[z][y]
            self._b[y] = z
        return self._b[y]

    def down(self, gen):
        return {w for w in range(self.n) if any(self.le[w][g] for g in gen)}

    def stages(self, J=3):
        R = [self.down({self.bot})]
        for _ in range(J):
            D = R[-1]
            gen = set(D) | {self.a(x) for x in D} | {y for y in range(self.n) if self.b(y) in D}
            R.append(self.down(gen))
        return R

    def flat(self, y):
        return self.F[self.bot][y] == self.bot

    def lam(self, q):
        z = self.top
        for _ in range(self.n + 2):
            if self.h[z] <= self.k + 1:
                return z
            z = self.F[q][z]
        return None

    def rows(self):
        out = []
        for q in range(self.n):
            if self.h[q] != self.k:
                continue
            L = self.lam(q)
            if L is not None and self.le[q][L] and L != q:
                out.append(q)
        return out

    def edges_from(self, c, pool=None):
        R = self.rows() if pool is None else pool
        Lc = self.lam(c)
        return [e for e in R if e != c and self.le[e][Lc] and self.lam(e) != Lc]

    def HU(self, j):
        hi = self.k + 2
        return all(not self.le[self.F[s][B]][s] for s in range(self.n) if self.h[s] <= j
                   for B in range(self.n) if self.h[B] >= hi and self.le[s][B])

    def is_cycle_set(self, S=None):
        S = self.S if S is None else S
        R = set(self.rows())
        return bool(S) and all(c in R for c in S) and all(any(e in S for e in self.edges_from(c, list(R))) for c in S)

    def internal_edges(self, S=None):
        S = self.S if S is None else S
        R = self.rows()
        return [(p, c) for p in S for c in self.edges_from(p, R) if c in S]

    def hingeTop(self, s, L0, L1):
        j = self.join(L0, L1)
        pre = [z for z in range(self.n) if self.le[j][z] and self.le[self.F[s][z]][z]]
        return next(z for z in pre if all(self.le[z][w] for w in pre))

    def postfixed(self, x, z):
        return self.le[z][self.F[x][z]]


def load(path):
    return M(json.load(open(path)))
