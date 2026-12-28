"""brief405 bf405.py: independent brute-force library, written from the statements of brief run 60 (k = 2).

No tester code is shared.  A model is a JSON with 'sets' (bitmasks or lists; order = inclusion) and 'F' (F[x][y] =
F(x, y), x the row argument).  Everything is computed by plain iteration:
  heights (longest chain from bottom), joins, a(x) = gfp of row x (descent from top), b(y) = lfp of column y (ascent
  from bottom), stages R_0 = {bot}, R_{j+1} = down(R_j u a(R_j) u b^-1(R_j)), landings (first point of height <= 3 on
  the descent of row q from top), rows (height 2, q < lam_q), edges c -> e (e != c, e <= lam_c, lam_e != lam_c),
  successor-closed sets S (every member has an out-edge into S), J = join of lam_c over S, p = F(bot, J),
  u = F(bot, top), the column-J chain x_0 = bot, x_{i+1} = F(x_i, J).
Statements evaluated per (model, S):
  CC2   ChainCross_2: every chain point lies in R_2 or above J
  CC1   ChainCross_1 (mutant)
  XS    CrossStep on column-J-post-fixed points: for every x in R_2 with x <= F(x,J), J !<= x: F(x,J) in R_2 or J <= F(x,J)
  XA    CrossStep for every x in R_2 (no post-fixed condition)
  XB    CrossStep on post-fixed points below b(J)
  JP0   J <= F(p, J);  JFn: J != top -> F(bot,p) = bot;  U2T: J = top -> u in R_2;  PS2: p in R_2;  JS3: J in R_3
  CB    ChainB: every chain point x with J !<= x has b(x) flat
  CA    ChainA: every chain point x with J !<= x lies below a(y) for a flat y, or is flat
"""
import json, itertools


class Model:
    def __init__(self, m, k=2):
        raw = m['sets']
        self.sets = [frozenset(i for i in range(64) if s >> i & 1) if isinstance(s, int) else frozenset(s) for s in raw]
        n = self.n = len(self.sets)
        self.F = m.get('F'); self.k = k
        s = self.sets
        self.le = [[s[i] <= s[j] for j in range(n)] for i in range(n)]
        le = self.le
        self.bot = next(i for i in range(n) if all(le[i][j] for j in range(n)))
        self.top = next(i for i in range(n) if all(le[j][i] for j in range(n)))
        h = [None] * n
        for i in sorted(range(n), key=lambda i: len(s[i])):
            bl = [j for j in range(n) if le[j][i] and j != i]
            h[i] = 0 if not bl else 1 + max(h[j] for j in bl)
        self.h = h
        self._join = {}

    def join(self, x, y):
        key = (x, y) if x <= y else (y, x)
        if key not in self._join:
            le = self.le; n = self.n
            ub = [z for z in range(n) if le[x][z] and le[y][z]]
            self._join[key] = next(z for z in ub if all(le[z][w] for w in ub))
        return self._join[key]

    # ---- map-dependent ----
    def setF(self, F):
        self.F = F; n = self.n; le = self.le; bot, top = self.bot, self.top
        self.mono = all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2]
                        for y in range(n) for y2 in range(n) if le[y][y2])
        self.A = []
        for x in range(n):
            w = top
            while F[x][w] != w: w = F[x][w]
            self.A.append(w)
        self.B = []
        for y in range(n):
            w = bot
            while F[w][y] != w: w = F[w][y]
            self.B.append(w)
        R = [{w for w in range(n) if le[w][bot]}]
        for _ in range(4):
            D = R[-1]; gen = D | {self.A[x] for x in D} | {y for y in range(n) if self.B[y] in D}
            R.append({w for w in range(n) if any(le[w][g] for g in gen)})
        self.R = R
        self.flat = {y for y in range(n) if F[bot][y] == bot}
        self.lam = {}
        for q in range(n):
            w = top
            for _ in range(n + 2):
                if self.h[w] <= self.k + 1: break
                w = F[q][w]
            self.lam[q] = w if self.h[w] <= self.k + 1 else None
        self.rows = [q for q in range(n) if self.h[q] == self.k and self.lam[q] is not None and le[q][self.lam[q]]
                     and self.lam[q] != q]
        self.E = {c: [e for e in self.rows if e != c and le[e][self.lam[c]] and self.lam[e] != self.lam[c]] for c in self.rows}

    def HU(self, j):
        F = self.F; le = self.le; h = self.h; n = self.n
        return all(not le[F[s][B]][s] for s in range(n) if h[s] <= j for B in range(n) if h[B] >= self.k + 2 and le[s][B])

    def HTat(self, t):
        F = self.F; le = self.le; h = self.h
        return all(not le[F[t][B]][t] for B in range(self.n) if h[B] >= self.k + 2 and le[t][B])

    def max_sc(self):
        S = set(self.rows)
        ch = True
        while ch:
            ch = False
            for c in list(S):
                if not any(e in S for e in self.E[c]): S.discard(c); ch = True
        return S

    def sc_sets(self, limit=16):
        """all nonempty successor-closed subsets of the maximal one (if it has <= limit rows; else only the maximal one
        and the minimal closed ones found by greedy pruning)."""
        M = sorted(self.max_sc())
        if not M: return []
        if len(M) > limit: return [tuple(M)]
        out = []
        for r in range(1, len(M) + 1):
            for T in itertools.combinations(M, r):
                Ts = set(T)
                if all(any(e in Ts for e in self.E[c]) for c in T): out.append(T)
        return out

    def Jof(self, S):
        J = self.bot
        for c in S: J = self.join(J, self.lam[c])
        return J

    def chain(self, J):
        F = self.F; ch = [self.bot]
        while True:
            nx = F[ch[-1]][J]
            if nx == ch[-1]: return ch
            ch.append(nx)

    def stats(self, S):
        F = self.F; le = self.le; bot, top = self.bot, self.top; R = self.R
        J = self.Jof(S); p = F[bot][J]; u = F[bot][top]; ch = self.chain(J)
        flat = self.flat
        def xstep(x): return F[x][J] in R[2] or le[J][F[x][J]]
        XS = all(xstep(x) for x in R[2] if le[x][F[x][J]] and not le[J][x])
        XB = all(xstep(x) for x in R[2] if le[x][F[x][J]] and not le[J][x] and le[x][self.B[J]])
        XA = all(xstep(x) for x in R[2] if not le[J][x])
        below = [x for x in ch if not le[J][x]]
        cross = next((i for i, x in enumerate(ch) if le[J][x]), None)
        return dict(J=J, hJ=self.h[J], Jtop=J == top, p=p, hp=self.h[p], pflat=p in flat, u=u, hu=self.h[u], uflat=u in flat,
                    bu=self.B[u], bJ=self.B[J], chain=ch, cross=cross,
                    CC2=all(x in R[2] or le[J][x] for x in ch), CC1=all(x in R[1] or le[J][x] for x in ch),
                    XS=XS, XB=XB, XA=XA, JP0=le[J][F[p][J]], JFn=(J == top) or (F[bot][p] == bot),
                    U2T=(J != top) or (u in R[2]), PS2=p in R[2], U2=u in R[2], JS3=J in R[3], JS2=J in R[2],
                    CB=all(self.B[x] in flat for x in below),
                    CA=all(x in flat or any(le[x][self.A[y]] for y in flat) for x in below))


def load(path):
    m = json.load(open(path)); return m if isinstance(m, list) else [m]
