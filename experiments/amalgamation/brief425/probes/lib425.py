"""brief425 lib425.py -- independent brute force (written from the statements in brief425/brief.md; shares no code with
brief423/probes, verdict423, direct424).  Order-based: le = subset on the stored bitmask 'sets' (true for every corpus
lattice, distributive or closure-system), joins/meets as least upper / greatest lower bounds, height = longest chain.

Model dict: {sets, F, S, sigma?}.  Definitions (k = 2):
  a(x)  = gfp of F(x,.) (descending Kleene from top);  b(y) = lfp of F(.,y) (ascending from bot)
  R_0 = {bot},  R_{j+1} = down(R_j u a(R_j) u {y : b(y) in R_j})
  lam(q) (h(q) = 2) = first point of height <= 3 on q's descent top, F(q,top), ...;  row: q < lam(q)
  edge b0 -> b1 (full row graph): b1 != b0, b1 <= lam(b0), lam(b1) != lam(b0)
  J = join of lam(c) over the cycle;  diag(y): y <= F(y, J v y)
  T(y) = least F(y,.)-prefixed point >= J v y
  covJ(y) = y v join{b1 : b0 -> b1 edge, b0 meet b1 an atom <= y, lam(b0) v lam(b1) <= J v y}
  covT(y) = same with lam(b0) v lam(b1) <= T(y)
"""
import json, itertools

class Model:
    def __init__(self, m):
        self.m = m
        sets = m['sets']; F = m['F']; n = self.n = len(sets)
        self.sets, self.F = sets, F
        le = self.le = [[(sets[i] & sets[j]) == sets[i] for j in range(n)] for i in range(n)]
        order = sorted(range(n), key=lambda i: bin(sets[i]).count('1'))
        h = [0] * n
        for i in order:
            bl = [j for j in range(n) if le[j][i] and j != i]
            h[i] = 0 if not bl else 1 + max(h[j] for j in bl)
        self.h = h
        self.top = max(range(n), key=lambda i: h[i]); self.bot = min(range(n), key=lambda i: h[i])
        assert all(le[self.bot][i] and le[i][self.top] for i in range(n))
        self._jn = {}; self._mt = {}
        # monotonicity
        for x in range(n):
            for y in range(n):
                for x2 in range(n):
                    if le[x][x2]: assert le[F[x][y]][F[x2][y]], ('mono x', x, x2, y)
                for y2 in range(n):
                    if le[y][y2]: assert le[F[x][y]][F[x][y2]], ('mono y', x, y, y2)
        self.A = [self._a(x) for x in range(n)]
        self.B = [self._b(y) for y in range(n)]
        R = [{i for i in range(n) if le[i][self.bot]}]
        for _ in range(3):
            gen = set(R[-1]) | {self.A[x] for x in R[-1]} | {y for y in range(n) if self.B[y] in R[-1]}
            R.append({w for w in range(n) if any(le[w][g] for g in gen)})
        self.R = R
        self.lam = {}
        for q in range(n):
            if h[q] != 2: continue
            w = self.top
            for _ in range(n + 2):
                if h[w] <= 3: break
                w = F[q][w]
            if h[w] <= 3: self.lam[q] = w
        self.rows = [q for q in self.lam if le[q][self.lam[q]] and self.lam[q] != q]
        self.E = {c: [e for e in self.rows if e != c and le[e][self.lam[c]] and self.lam[e] != self.lam[c]] for c in self.rows}
        self.HU1 = all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n) if h[B] >= 4 and le[s][B])
        self.HU0 = all(not le[F[self.bot][B]][self.bot] for B in range(n) if h[B] >= 4)

    def _a(self, x):
        w = self.top
        while self.F[x][w] != w: w = self.F[x][w]
        return w
    def _b(self, y):
        w = self.bot
        while self.F[w][y] != w: w = self.F[w][y]
        return w
    def join(self, x, y):
        k = (x, y) if x <= y else (y, x)
        if k not in self._jn:
            le = self.le; ub = [z for z in range(self.n) if le[x][z] and le[y][z]]
            r = [z for z in ub if all(le[z][w] for w in ub)]; assert len(r) == 1
            self._jn[k] = r[0]
        return self._jn[k]
    def meet(self, x, y):
        k = (x, y) if x <= y else (y, x)
        if k not in self._mt:
            le = self.le; lb = [z for z in range(self.n) if le[z][x] and le[z][y]]
            r = [z for z in lb if all(le[w][z] for w in lb)]; assert len(r) == 1
            self._mt[k] = r[0]
        return self._mt[k]
    def bigjoin(self, xs):
        r = self.bot
        for x in xs: r = self.join(r, x)
        return r

class Cyc:
    """one simple cycle of the model: sigma (successor map) over S, every step a real row-graph edge."""
    def __init__(self, M, S, sigma):
        self.M = M
        sig = {int(k): v for k, v in sigma.items()}
        c = [S[0]]
        while sig[c[-1]] != c[0]: c.append(sig[c[-1]])
        assert sorted(c) == sorted(S), 'sigma not one cycle on S'
        assert all(sig[x] in M.E[x] for x in c), 'sigma uses a non-edge'
        self.c = c; self.N = len(c)
        self.atoms = [M.meet(c[i], c[(i + 1) % self.N]) for i in range(self.N)]
        assert all(M.h[t] == 1 for t in self.atoms)
        self.J = M.bigjoin(M.lam[x] for x in c)
        # atom-graph edges of the full row graph: (b0, b1, atom)
        self.allE = [(b0, b1, M.meet(b0, b1)) for b0 in M.rows for b1 in M.E[b0] if M.h[M.meet(b0, b1)] == 1]

    def JV(self, y): return self.M.join(self.J, y)
    def diag(self, y): M = self.M; return M.le[y][M.F[y][self.JV(y)]]
    def T(self, y, base=None):
        M = self.M; base = self.JV(y) if base is None else base
        ps = [w for w in range(M.n) if M.le[base][w] and M.le[M.F[y][w]][w]]
        t = [w for w in ps if all(M.le[w][u] for u in ps)]; assert len(t) == 1
        return t[0]
    def cov(self, y, bound):
        M = self.M
        return M.bigjoin([y] + [b1 for (b0, b1, t) in self.allE if M.le[t][y]
                                and M.le[M.lam[b0]][bound] and M.le[M.lam[b1]][bound]])
    def covJ(self, y): return self.cov(y, self.JV(y))
    def covT(self, y): return self.cov(y, self.T(y))
    def hj(self, y): return self.diag(y) and self.M.le[self.J][self.covJ(y)]
    def cgs(self, y): return self.M.le[self.J][self.M.A[y]]

def load(path):
    m = json.load(open(path)); m = m[0] if isinstance(m, list) else m
    return m

def cycle_of(m, M):
    if 'sigma' in m and m['sigma']: return Cyc(M, m['S'], m['sigma'])
    S0 = m['S']
    for perm in itertools.permutations(S0[1:]):
        o_ = [S0[0]] + list(perm)
        if all(o_[(i + 1) % len(o_)] in M.E[o_[i]] for i in range(len(o_))):
            return Cyc(M, S0, {o_[i]: o_[(i + 1) % len(o_)] for i in range(len(o_))})
    raise AssertionError('no Hamiltonian cycle on S')

def covD(C, y):
    """HJD cover: y v join{b1 : b0 -> b1 full-graph atom edge, lam_b0 v lam_b1 <= T_y, m v F(m,T_y) <= F(y,T_y)}."""
    M = C.M; T = C.T(y); FyT = M.F[y][T]
    return M.bigjoin([y] + [b1 for (b0, b1, t) in C.allE
                            if M.le[M.join(t, M.F[t][T])][FyT] and M.le[M.lam[b0]][T] and M.le[M.lam[b1]][T]])

def hjd(C, y):
    M = C.M
    return M.le[y][M.F[y][C.T(y)]] and M.le[C.J][covD(C, y)]
