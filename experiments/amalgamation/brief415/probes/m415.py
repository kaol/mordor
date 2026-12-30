"""brief415 m415.py: independent brute-force model library written from the brief's statements (shares no code with
lm412/vrf405/vrf410/vrf412/vrf414). Model = {'sets': bitmask per element (closure system), 'F': n x n table, 'S': rows}.
Order = inclusion; join = intersection of all upper bounds; meet = intersection when it is a member, else the largest
member below both; h = edge-height (longest chain from bottom)."""
import json

class Lat:
    def __init__(self, sets):
        self.sets = sets = list(sets); n = self.n = len(sets)
        self.idx = {s: i for i, s in enumerate(sets)}
        self.full = 0
        for s in sets: self.full |= s
        self.le = [[(sets[i] | sets[j]) == sets[j] for j in range(n)] for i in range(n)]
        self.bot = self.idx[min(sets, key=lambda s: bin(s).count('1'))]
        self.top = self.idx[self.full]
        h = [None] * n
        def hh(i):
            if h[i] is None:
                lows = [j for j in range(n) if j != i and self.le[j][i]]
                h[i] = 0 if not lows else 1 + max(hh(j) for j in lows)
            return h[i]
        for i in sorted(range(n), key=lambda i: bin(sets[i]).count('1')): hh(i)
        self.h = h
        def join(i, j):
            r = self.full
            for k in range(n):
                if self.le[i][k] and self.le[j][k]: r &= sets[k]
            return self.idx[r]
        def meet(i, j):
            lo = [k for k in range(n) if self.le[k][i] and self.le[k][j]]
            g = [k for k in lo if all(self.le[m][k] for m in lo)]
            return g[0]
        self.J = [[join(i, j) for j in range(n)] for i in range(n)]
        self.M = [[meet(i, j) for j in range(n)] for i in range(n)]
        self.atoms = [i for i in range(n) if h[i] == 1]
    def joinall(self, xs):
        r = self.bot
        for x in xs: r = self.J[r][x]
        return r
    def meetall(self, xs):
        r = self.top
        for x in xs: r = self.M[r][x]
        return r
    def atoms_below(self, x): return [a for a in self.atoms if self.le[a][x]]

class Model:
    def __init__(self, d, S=None):
        self.L = L = Lat(d['sets']); self.F = d['F']; self.S = list(S if S is not None else d['S'])
        self._lam = {}
    def desc(self, q):
        L = self.L; w = L.top; ch = [w]
        while L.h[w] > 3:
            w = self.F[q][w]; ch.append(w)
            if len(ch) > L.n + 2: return None
        return ch
    def lam(self, q):
        if q not in self._lam: self._lam[q] = self.desc(q)[-1]
        return self._lam[q]
    def edge(self, c, e):
        L = self.L; return c != e and L.le[e][self.lam(c)] and self.lam(e) != self.lam(c)
    def Jv(self): return self.L.joinall([self.lam(c) for c in self.S])
    def pref(self, t, T): return self.L.le[self.F[t][T]][T]
    def htop(self, t, A):
        L = self.L; c = [T for T in range(L.n) if L.le[A][T] and self.pref(t, T)]
        return [T for T in c if all(L.le[T][U] for U in c)][0]
    def items(self):
        L = self.L; out = []
        for p in self.S:
            for c in self.S:
                if self.edge(p, c) and not L.le[self.lam(c)][self.lam(p)]:
                    for t in L.atoms_below(L.M[p][c]):
                        out.append((p, c, t))
        return out
    def A(self, p, c): return self.L.J[self.lam(p)][self.lam(c)]
    def out(self, c, t, T): L = self.L; return L.le[c][L.J[self.F[t][T]][t]]
    def ho_item(self, p, c, t):
        L = self.L; A = self.A(p, c)
        return all(self.out(c, t, T) for T in range(L.n) if L.le[A][T] and self.pref(t, T))
    def ho_fails(self): return [it for it in self.items() if not self.ho_item(*it)]
    def hu0(self):
        L = self.L; return all(self.F[L.bot][B] != L.bot for B in range(L.n) if L.h[B] >= 4)
    def closed(self): return all(any(self.edge(p, c) for p in self.S) for c in self.S)
    def succ_ok(self): return all(any(self.edge(c, e) for e in self.S) for c in self.S)
    def jout_fails(self):
        J = self.Jv(); return [it for it in self.items() if not self.out(it[1], it[2], J)]
    def b(self, y):
        w = self.L.bot
        while True:
            w2 = self.F[w][y]
            if w2 == w: return w
            w = w2
    def bj(self): J = self.Jv(); return self.L.le[J][self.b(J)]
    def common(self, y):
        L = self.L; return [a for a in L.atoms if all(L.le[a][self.F[t][y]] for t in L.atoms)]
    def floor(self, c, y):
        L = self.L; J = self.Jv()
        return L.h[y] >= 4 and L.le[y][J] and all(L.le[a][c] for a in self.common(y))
    def rowfloor_fails(self):
        L = self.L; return [c for c in self.S if not any(self.floor(c, y) for y in range(L.n))]
    def edges(self): return [(a, b) for a in self.S for b in self.S if self.edge(a, b)]
    def edgefloor_fails(self, adj=False):
        L = self.L; bad = []
        for c in self.S:
            ys = [L.J[self.lam(a)][self.lam(b)] for (a, b) in self.edges()
                  if not adj or c in (a, b) or self.edge(b, c) or self.edge(c, a)]
            if not any(self.floor(c, y) for y in ys): bad.append(c)
        return bad
    def phub_fails(self):
        L = self.L; p = self.F[L.bot][self.Jv()]
        return [c for c in self.S if not any(L.le[a][p] for a in L.atoms_below(c))]
    def oaf(self):
        L = self.L
        for s in L.atoms:
            C = {c for c in self.S if L.le[s][c]}
            ch = True
            while ch:
                ch = False
                for c in list(C):
                    if not any(self.edge(c, e) for e in C) or not any(self.edge(p, c) for p in C): C.discard(c); ch = True
            if C: return False
        return True
    def mono(self):
        L = self.L; n = L.n; F = self.F
        return all(L.le[F[x][y]][F[x2][y]] and L.le[F[y][x]][F[y][x2]] for x in range(n) for x2 in range(n) if L.le[x][x2] for y in range(n))

def load(path, i=0):
    d = json.load(open(path)); return d[i] if isinstance(d, list) else d
