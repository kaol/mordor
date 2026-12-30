"""brief412 lm412.py: independent brute-force lattice/model evaluator, written from the brief's statements (shares no
code with lat410.py, vrf410.py, vrf405.py). Model = {'sets': bitmask per element, 'F': n x n table, 'S': rows}.
Order = inclusion of the sets; join = least upper bound inside the family (computed by intersection of all upper
bounds, then checked to be a member); h = longest chain from bottom (edge-height)."""
import json, itertools

class L:
    def __init__(self, sets):
        self.sets = list(sets); n = self.n = len(sets)
        self.le = [[(sets[i] & ~sets[j]) == 0 for j in range(n)] for i in range(n)]
        idx = {s: i for i, s in enumerate(sets)}
        full = 0
        for s in sets: full |= s
        def lub(i, j):
            m = full
            for k in range(n):
                if self.le[i][k] and self.le[j][k]: m &= sets[k]
            return idx[m]   # in a closure system the meet of upper bounds is the least upper bound
        def glb(i, j):
            # greatest lower bound: largest set below both
            cands = [k for k in range(n) if self.le[k][i] and self.le[k][j]]
            g = max(cands, key=lambda k: bin(sets[k]).count('1'))
            assert all(self.le[k][g] for k in cands)
            return g
        self.JN = [[lub(i, j) for j in range(n)] for i in range(n)]
        self.MT = [[glb(i, j) for j in range(n)] for i in range(n)]
        order = sorted(range(n), key=lambda i: bin(sets[i]).count('1'))
        h = [0] * n
        for i in order:
            for j in order:
                if j != i and self.le[j][i]: h[i] = max(h[i], h[j] + 1)
        self.h = h
        self.bot = min(range(n), key=lambda i: bin(sets[i]).count('1'))
        self.top = max(range(n), key=lambda i: bin(sets[i]).count('1'))
        self.atoms = [i for i in range(n) if h[i] == 1]
    def joinall(self, xs):
        r = self.bot
        for x in xs: r = self.JN[r][x]
        return r
    def distributive(self):
        n = self.n; J = self.JN; M = self.MT
        return all(M[x][J[y][z]] == J[M[x][y]][M[x][z]] for x in range(n) for y in range(n) for z in range(n))

class Mod:
    def __init__(self, d, S=None):
        self.L = L(d['sets']); self.F = d['F']; self.S = list(S if S is not None else d.get('S', []))
        Lt = self.L; self.n = Lt.n
    def lam(self, q):
        w = self.L.top; seen = 0
        while self.L.h[w] > 3:
            w = self.F[q][w]; seen += 1
            if seen > self.n + 1: return None
        return w
    def isrow(self, q):
        l = self.lam(q); return self.L.h[q] == 2 and l is not None and self.L.le[q][l] and l != q
    def edge(self, c, e):
        return c != e and self.L.le[e][self.lam(c)] and self.lam(e) != self.lam(c)
    def cycle_ok(self, S=None):
        S = self.S if S is None else S
        return bool(S) and all(self.isrow(c) for c in S) and all(any(self.edge(c, e) for e in S) for c in S)
    def closed(self, S=None):
        S = self.S if S is None else S
        return all(any(self.edge(p, c) for p in S) for c in S)
    def J(self, S=None):
        S = self.S if S is None else S
        return self.L.joinall([self.lam(c) for c in S])
    def prefixed(self, t, T): return self.L.le[self.F[t][T]][T]
    def hingetop(self, t, A):
        """least F_t-prefixed point above A: brute force over all elements (not Kleene)."""
        c = [T for T in range(self.n) if self.L.le[A][T] and self.prefixed(t, T)]
        m = [T for T in c if all(self.L.le[T][U] for U in c)]
        assert len(m) == 1
        return m[0]
    def items(self, S=None):
        S = self.S if S is None else S; Lt = self.L
        out = []
        for p in S:
            for c in S:
                if self.edge(p, c) and not Lt.le[self.lam(c)][self.lam(p)]:
                    for t in Lt.atoms:
                        if Lt.le[t][p] and Lt.le[t][c]:
                            A = Lt.JN[self.lam(p)][self.lam(c)]
                            out.append((p, c, t, self.hingetop(t, A)))
        return out
    def out(self, c, t, T): return self.L.le[c][self.L.JN[self.F[t][T]][t]]
    def HO_item(self, p, c, t):
        Lt = self.L; A = Lt.JN[self.lam(p)][self.lam(c)]
        return all(self.out(c, t, T) for T in range(self.n) if Lt.le[A][T] and self.prefixed(t, T))
    def HO(self, S=None): return all(self.HO_item(p, c, t) for (p, c, t, U) in self.items(S))
    def HU0(self):
        Lt = self.L; return all(self.F[Lt.bot][B] != Lt.bot for B in range(self.n) if Lt.h[B] >= 4)
    def JOut(self, S=None):
        J = self.J(S); return all(self.out(c, t, J) for (p, c, t, U) in self.items(S))
    def AllLow(self, S=None):
        J = self.J(S); return all(self.L.le[U][J] for (p, c, t, U) in self.items(S))
    def PJ(self, S=None):
        J = self.J(S); return self.L.le[self.F[self.L.bot][J]][J]
    def b(self, y):
        w = self.L.bot
        for _ in range(self.n + 2):
            w2 = self.F[w][y]
            if w2 == w: return w
            w = w2
        raise RuntimeError
    def BJ(self, S=None):
        J = self.J(S); return self.L.le[J][self.b(J)]
    def OAF(self, S=None):
        S = self.S if S is None else S
        for s in self.L.atoms:
            C = {c for c in S if self.L.le[s][c]}
            ch = True
            while ch:
                ch = False
                for c in list(C):
                    if not any(self.edge(c, e) for e in C) or not any(self.edge(p, c) for p in C): C.discard(c); ch = True
            if C: return False
        return True

def load(path):
    d = json.load(open(path)); return d[0] if isinstance(d, list) else d
