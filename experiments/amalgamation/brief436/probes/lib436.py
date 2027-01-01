"""brief436 independent brute force (written from the definitions, not from the worker's vrf4xx).

Model JSON: {"sets": [bitmask per element], "F": [[index]], "k": 2, "S": [...], "sigma": {"c": e}}.
Order = set inclusion; height = longest chain from bottom (covering graph); joins/meets as least upper / greatest lower
bounds computed from the order. a(x) = gfp of y -> F(x,y) (iterate from top), b(y) = lfp of x -> F(x,y) (iterate from
bottom). Stages R_0 = down(bot), R_{j+1} = down(R_j u a(R_j) u b^{-1}(R_j)). lam(q) = first element of height <= 3 on
the descent (F q)^i top. Row edge b0 -> b1 iff b1 != b0, b1 <= lam(b0), lam(b1) != lam(b0).
"""
import json


class Lat:
    def __init__(self, m):
        self.m = m
        S = m['sets']
        self.n = n = len(S)
        self.sets = S
        self.le = [[(S[x] & S[y]) == S[x] for y in range(n)] for x in range(n)]
        le = self.le
        self.bot = next(x for x in range(n) if all(le[x][y] for y in range(n)))
        self.top = next(x for x in range(n) if all(le[y][x] for y in range(n)))
        order = sorted(range(n), key=lambda x: bin(S[x]).count('1'))
        h = [0] * n
        for x in order:
            below = [y for y in range(n) if y != x and le[y][x]]
            h[x] = 1 + max((h[y] for y in below), default=-1)
        self.h = h
        self.F = m['F']
        self._j = {}
        self._m = {}

    def join(self, x, y):
        key = (min(x, y), max(x, y))
        if key not in self._j:
            le = self.le
            ub = [z for z in range(self.n) if le[x][z] and le[y][z]]
            self._j[key] = next(z for z in ub if all(le[z][w] for w in ub))
        return self._j[key]

    def meet(self, x, y):
        key = (min(x, y), max(x, y))
        if key not in self._m:
            le = self.le
            lb = [z for z in range(self.n) if le[z][x] and le[z][y]]
            self._m[key] = next(z for z in lb if all(le[w][z] for w in lb))
        return self._m[key]

    def joinall(self, xs):
        r = self.bot
        for x in xs:
            r = self.join(r, x)
        return r

    def meetall(self, xs):
        r = self.top
        for x in xs:
            r = self.meet(r, x)
        return r

    def a(self, x):
        y = self.top
        while True:
            y2 = self.F[x][y]
            if y2 == y:
                return y
            y = y2

    def b(self, y):
        x = self.bot
        while True:
            x2 = self.F[x][y]
            if x2 == x:
                return x
            x = x2

    def down(self, X):
        le = self.le
        return {z for z in range(self.n) if any(le[z][x] for x in X)}

    def stages(self, J=3):
        R = [self.down({self.bot})]
        for _ in range(J):
            Rj = R[-1]
            gen = set(Rj) | {self.a(x) for x in Rj} | {y for y in range(self.n) if self.b(y) in Rj}
            R.append(self.down(gen))
        return R

    def lam(self, q):
        w = self.top
        while self.h[w] > 3:
            w = self.F[q][w]
        return w

    def rows(self):
        return [q for q in range(self.n) if self.h[q] == 2 and self.le[q][self.lam(q)] and q != self.lam(q)]

    def edge(self, b0, b1):
        return b1 != b0 and self.le[b1][self.lam(b0)] and self.lam(b1) != self.lam(b0)

    def ht(self, s, B):
        """True iff HT holds at s at column B (F(s,B) not <= s)."""
        return not self.le[self.F[s][B]][s]

    def pins(self, s):
        return [B for B in range(self.n) if self.h[B] >= 4 and self.le[s][B] and not self.ht(s, B)]

    def hingeTop(self, s, L0, L1):
        le, F = self.le, self.F
        return self.meetall([T for T in range(self.n) if le[L0][T] and le[L1][T] and le[F[s][T]][T]])


def load(path):
    m = json.load(open(path))
    return m[0] if isinstance(m, list) else m


def analyse(m):
    L = Lat(m)
    F, le, h = L.F, L.le, L.h
    sig = {int(k): v for k, v in m['sigma'].items()}
    pred = {e: c for c, e in sig.items()}
    # sigma is one simple cycle of real edges
    c0 = next(iter(sig))
    cyc = [c0]
    while sig[cyc[-1]] != c0:
        cyc.append(sig[cyc[-1]])
        assert len(cyc) <= len(sig)
    r = {}
    r['sigma_one_cycle'] = len(cyc) == len(sig)
    r['sigma_real_edges'] = all(h[c] == 2 and le[c][L.lam(c)] and c != L.lam(c) and L.edge(c, e) for c, e in sig.items())
    r['Jtop'] = L.joinall([L.lam(c) for c in sig]) == L.top
    R = L.stages(3)
    u = F[L.bot][L.top]
    d = F[L.bot][u]
    r['u'], r['d'], r['hu'], r['hd'] = u, d, h[u], h[d]
    r['u_in_R2'] = u in R[2]
    r['HU0'] = all(L.ht(L.bot, B) for B in range(L.n) if h[B] >= 4)
    r['HU1'] = all(L.ht(s, B) for s in range(L.n) if h[s] <= 1 for B in range(L.n) if h[B] >= 4 and le[s][B])
    eatoms = sorted({L.meet(c, e) for c, e in sig.items()})
    r['edge_atoms'] = eatoms
    r['XE'] = all(L.ht(t, B) for t in eatoms for B in range(L.n) if h[B] >= 4 and le[t][B])
    rows_d = [c for c in cyc if le[d][c]]
    r['rows_d'] = rows_d
    r['d_pins'] = L.pins(d)
    r['R'] = R
    r['L'] = L
    r['cyc'] = cyc
    r['pred'] = pred
    return r


if __name__ == '__main__':
    import sys
    for p in sys.argv[1:]:
        r = analyse(load(p))
        print(p.split('/')[-1], {k: v for k, v in r.items() if k not in ('R', 'L', 'cyc', 'pred')})
