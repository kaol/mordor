"""brief410 independent lattice/model evaluator, written from the brief's statements (shares no code with the worker's
vrf405/vrf409). A model is {'sets': [bitmask per element], 'F': n x n table, 'S': [rows]}; the order is set inclusion,
joins/meets are least upper / greatest lower bounds inside the family, h = longest chain from the bottom."""
import json, itertools

class Model:
    def __init__(self, m, S=None):
        self.sets = m['sets']; self.F = m['F']; n = self.n = len(self.sets)
        st = self.sets
        self.le = [[(st[i] | st[j]) == st[j] for j in range(n)] for i in range(n)]
        le = self.le
        order = sorted(range(n), key=lambda i: bin(st[i]).count('1'))
        h = [0] * n
        for i in order:
            h[i] = max([h[j] + 1 for j in range(n) if j != i and le[j][i]], default=0)
        self.h = h
        self.bot = next(i for i in range(n) if all(le[i][j] for j in range(n)))
        self.top = next(i for i in range(n) if all(le[j][i] for j in range(n)))
        self._jn = {}; self._mt = {}
        self.S = list(S if S is not None else m.get('S', []))
    def join(self, x, y):
        k = (x, y)
        if k not in self._jn:
            ub = [z for z in range(self.n) if self.le[x][z] and self.le[y][z]]
            self._jn[k] = next(z for z in ub if all(self.le[z][w] for w in ub))
        return self._jn[k]
    def meet(self, x, y):
        k = (x, y)
        if k not in self._mt:
            lb = [z for z in range(self.n) if self.le[z][x] and self.le[z][y]]
            self._mt[k] = next(z for z in lb if all(self.le[w][z] for w in lb))
        return self._mt[k]
    def joinall(self, xs):
        r = self.bot
        for x in xs: r = self.join(r, x)
        return r
    def lam(self, q):
        w = self.top
        for _ in range(self.n + 2):
            if self.h[w] <= 3: return w
            w = self.F[q][w]
        return None
    def rows(self):
        return [q for q in range(self.n) if self.h[q] == 2 and self.lam(q) is not None and self.le[q][self.lam(q)] and self.lam(q) != q]
    def edge(self, c, e):
        return e != c and self.le[e][self.lam(c)] and self.lam(e) != self.lam(c)
    def b(self, y):
        w = self.bot
        while self.F[w][y] != w: w = self.F[w][y]
        return w
    def cl(self, t, A):
        """least F_t-prefixed point above A (Kleene: A, A v F(t,A), ...)."""
        w = A
        while True:
            w2 = self.join(A, self.F[t][w])
            w2 = self.join(w, w2)
            if w2 == w: return w
            w = w2
    def prefixed(self, t, T): return self.le[self.F[t][T]][T]
    def atoms(self): return [t for t in range(self.n) if self.h[t] == 1]
    def high(self, B): return self.h[B] >= 4
    def HT(self, t): return all(not self.le[self.F[t][B]][t] for B in range(self.n) if self.high(B) and self.le[t][B])
    def HU0(self): return self.HT(self.bot)
    def S_ok(self, S=None):
        S = self.S if S is None else S
        R = set(self.rows())
        return bool(S) and all(c in R for c in S) and all(any(self.edge(c, e) for e in S) for c in S)
    def J(self, S=None):
        S = self.S if S is None else S
        return self.joinall([self.lam(c) for c in S])
    def edges(self, S=None):
        S = self.S if S is None else S
        return [(p, c) for p in S for c in S if self.edge(p, c)]
    def hinge_items(self, S=None):
        """(p, c, t, U): edge p -> c inside S with lam_c !<= lam_p, atom t <= p ^ c, U = least F_t-prefixed >= lam_p v lam_c."""
        out = []
        for (p, c) in self.edges(S):
            if self.le[self.lam(c)][self.lam(p)]: continue
            for t in self.atoms():
                if self.le[t][p] and self.le[t][c]:
                    out.append((p, c, t, self.cl(t, self.join(self.lam(p), self.lam(c)))))
        return out
    def out_holds(self, p, c, t, T): return self.le[c][self.join(self.F[t][T], t)]
    def HO_all(self, S=None):
        """HingeOut hypothesis as stated: every F_t-prefixed T >= lam_p v lam_c."""
        for (p, c, t, U) in self.hinge_items(S):
            L = self.join(self.lam(p), self.lam(c))
            for T in range(self.n):
                if self.le[L][T] and self.prefixed(t, T) and not self.out_holds(p, c, t, T): return False
        return True
    def HO_U(self, S=None):
        return all(self.out_holds(p, c, t, U) for (p, c, t, U) in self.hinge_items(S))
    def prefixed_col(self, J): return [x for x in range(self.n) if self.le[self.F[x][J]][x]]
    def BJ(self, S=None):
        J = self.J(S); return self.le[J][self.b(J)]
    def chain(self, J):
        ch = [self.bot]
        while self.F[ch[-1]][J] != ch[-1]: ch.append(self.F[ch[-1]][J])
        return ch
    def flat(self, y): return self.F[self.bot][y] == self.bot
    def FlatCross(self, S=None):
        J = self.J(S)
        return all(self.flat(w) for w in self.chain(J) if not self.le[J][w])
    def distributive(self):
        n = self.n
        return all(self.meet(x, self.join(y, z)) == self.join(self.meet(x, y), self.meet(x, z)) for x in range(n) for y in range(n) for z in range(n))
    def modular(self):
        n = self.n
        return all(self.join(x, self.meet(y, z)) == self.meet(self.join(x, y), z) for x in range(n) for y in range(n) for z in range(n) if self.le[x][z])

def load(path, idx=None):
    d = json.load(open(path))
    if isinstance(d, list): d = d[idx or 0]
    return d
