"""brief423 lib423.py -- outside briefer's brute force for brief run 67, written from the frontier statements (no code
shared with vrf405/vrf416/vrf420/vrf422 or lib420).  Works on ANY finite lattice given as a list of distinct bitmasks
ordered by inclusion (joins/meets computed from the order, not by bit operations, so non-distributive lattices are
fine).  A model is a dict with 'sets', 'F' (F[x][y] index), optional 'S', 'sigma', 'k' (default 2).

Definitions (k = 2): h = longest chain from bot; flat(y) <=> F(bot,y) = bot; a(x) = gfp of F(x,.) = limit of the
descent top, F(x,top), ...; b(y) = lfp of F(.,y) = limit of the ascent from bot; R_0 = {bot},
R_{j+1} = down(R_j u a(R_j) u b^-1(R_j)); lam_q = first element of height <= 3 on the descent of row q; rows = height-2
q with q < lam_q; edge c -> e iff e != c, e <= lam_c, lam_e != lam_c; HU_j: h(s) <= j, B >= s, h(B) >= 4 => not
F(s,B) <= s.
"""
import json


class Lat:
    def __init__(self, sets):
        self.sets = list(sets)
        n = self.n = len(sets)
        S = self.sets
        self.le = le = [[(S[i] & S[j]) == S[i] for j in range(n)] for i in range(n)]
        self.upm = [sum(1 << j for j in range(n) if le[i][j]) for i in range(n)]   # bitmask of the up-set
        self.dnm = [sum(1 << j for j in range(n) if le[j][i]) for i in range(n)]
        order = sorted(range(n), key=lambda i: bin(S[i]).count('1'))
        h = [0] * n
        for i in order:
            h[i] = max([h[j] + 1 for j in range(n) if le[j][i] and j != i], default=0)
        self.h = h
        self.bot = next(i for i in range(n) if self.upm[i] == (1 << n) - 1)
        self.top = next(i for i in range(n) if self.dnm[i] == (1 << n) - 1)
        self._j = {}
        self._m = {}

    def join(self, x, y):
        key = (x, y) if x <= y else (y, x)
        r = self._j.get(key)
        if r is None:
            ub = self.upm[x] & self.upm[y]
            r = next(z for z in range(self.n) if (ub >> z) & 1 and (self.upm[z] & ub) == ub)
            self._j[key] = r
        return r

    def meet(self, x, y):
        key = (x, y) if x <= y else (y, x)
        r = self._m.get(key)
        if r is None:
            lb = self.dnm[x] & self.dnm[y]
            r = next(z for z in range(self.n) if (lb >> z) & 1 and (self.dnm[z] & lb) == lb)
            self._m[key] = r
        return r

    def joinall(self, xs):
        r = self.bot
        for x in xs: r = self.join(r, x)
        return r

    def distributive(self):
        n = self.n
        return all(self.meet(x, self.join(y, z)) == self.join(self.meet(x, y), self.meet(x, z))
                   for x in range(n) for y in range(n) for z in range(n))


class Model:
    def __init__(self, d, L=None):
        if isinstance(d, list): d = d[0]
        self.d = d
        self.L = L = L or Lat(d['sets'])
        self.F = F = d['F']
        self.k = d.get('k', 2)
        n = L.n
        le = L.le
        for x in range(n):
            for y in range(n):
                for x2 in range(n):
                    if le[x][x2] and not le[F[x][y]][F[x2][y]]: raise ValueError('not monotone in x')
                for y2 in range(n):
                    if le[y][y2] and not le[F[x][y]][F[x][y2]]: raise ValueError('not monotone in y')
        self.A = [self._a(x) for x in range(n)]
        self.B = [self._b(y) for y in range(n)]
        self.R = self._stages(3)
        self.lamd = {q: self._lam(q) for q in range(n) if L.h[q] == self.k}
        self.rows = [q for q, l in self.lamd.items() if l is not None and le[q][l] and l != q]

    def _a(self, x):
        z = self.L.top
        while self.F[x][z] != z: z = self.F[x][z]
        return z

    def _b(self, y):
        z = self.L.bot
        while self.F[z][y] != z: z = self.F[z][y]
        return z

    def down(self, gen):
        le = self.L.le
        return {w for w in range(self.L.n) if any(le[w][g] for g in gen)}

    def _stages(self, J):
        R = [self.down({self.L.bot})]
        for _ in range(J):
            D = R[-1]
            gen = set(D) | {self.A[x] for x in D} | {y for y in range(self.L.n) if self.B[y] in D}
            R.append(self.down(gen))
        return R

    def _lam(self, q):
        z = self.L.top
        for _ in range(self.L.n + 2):
            if self.L.h[z] <= self.k + 1: return z
            z = self.F[q][z]
        return None

    def flat(self, y): return self.F[self.L.bot][y] == self.L.bot

    def edges_from(self, c):
        le, lc = self.L.le, self.lamd[c]
        return [e for e in self.rows if e != c and le[e][lc] and self.lamd[e] != lc]

    def HU(self, j):
        L, F = self.L, self.F
        return all(not L.le[F[s][B]][s] for s in range(L.n) if L.h[s] <= j
                   for B in range(L.n) if L.h[B] >= self.k + 2 and L.le[s][B])

    def least_prefixed_above(self, phi, J):
        """least z >= J with phi(z) <= z (phi monotone): Kleene from J (z -> phi(z) v J)."""
        z = J
        while True:
            z2 = self.L.join(phi(z), J)
            if z2 == z: return z
            z = z2

    def gfp(self, phi):
        z = self.L.top
        while True:
            z2 = phi(z)
            if z2 == z: return z
            z = z2


def simple_cycles(nodes, adj, maxlen=12, cap=200000):
    out = []
    for st in nodes:
        stack = [(st, [st])]
        while stack:
            v, path = stack.pop()
            for w in adj[v]:
                if w == st and len(path) >= 2: out.append(path[:])
                elif w not in path and w > st and len(path) < maxlen: stack.append((w, path + [w]))
            if len(out) > cap: return out
    return out


def load(path):
    d = json.load(open(path))
    return d[0] if isinstance(d, list) else d
