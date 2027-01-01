"""brief428 lib428.py -- independent brute force for brief run 69, written from the statements in brief428/brief.md.
Shares no code with vrf405/vrf42x/lib425.  Works on any finite lattice given as a list of bitmasks 'sets' ordered by
inclusion (joins/meets computed as least upper / greatest lower bounds, so non-distributive closure systems work too).

Model dict: {sets, F, S?, sigma?}.  k = 2 throughout.
  a(x) = gfp F(x,.) (Kleene from top), b(y) = lfp F(.,y) (Kleene from bot)
  R_0 = down{bot}, R_{j+1} = down(R_j u a(R_j) u {y : b(y) in R_j})
  lam(q), h(q) = 2: first point of height <= 3 on top, F(q,top), F(q,F(q,top)), ...; row: q < lam(q)
  edge b0 -> b1: b1 != b0, b1 <= lam(b0), lam(b1) != lam(b0)
  cycle C = c_0..c_{N-1}; m_i = c_i meet c_{i+1}; J = join lam(c_i)
  T(y) = least F(y,.)-prefixed point >= J v y
  dominated(m, y): m v F(m, T(y)) <= F(y, T(y))
  HDXcov(y) = y v join{c_{i+1} : m_i dominated at y}
  HDX: some flat z, maximal in R_1, z <= a(z), J <= HDXcov(a(z))
"""
import json, itertools


class Lat:
    def __init__(self, sets):
        self.sets = sets
        n = self.n = len(sets)
        self.le = [[(sets[i] | sets[j]) == sets[j] for j in range(n)] for i in range(n)]
        le = self.le
        order = sorted(range(n), key=lambda i: bin(sets[i]).count('1'))
        h = [0] * n
        for i in order:
            below = [j for j in range(n) if le[j][i] and j != i]
            h[i] = 0 if not below else 1 + max(h[j] for j in below)
        self.h = h
        self.bot = [i for i in range(n) if all(le[i][j] for j in range(n))][0]
        self.top = [i for i in range(n) if all(le[j][i] for j in range(n))][0]
        self._j = {}
        self._m = {}
        self.H = h[self.top]

    def join(self, x, y):
        key = (min(x, y), max(x, y))
        r = self._j.get(key)
        if r is None:
            le = self.le
            ub = [z for z in range(self.n) if le[x][z] and le[y][z]]
            r = [z for z in ub if all(le[z][w] for w in ub)][0]
            self._j[key] = r
        return r

    def meet(self, x, y):
        key = (min(x, y), max(x, y))
        r = self._m.get(key)
        if r is None:
            le = self.le
            lb = [z for z in range(self.n) if le[z][x] and le[z][y]]
            r = [z for z in lb if all(le[w][z] for w in lb)][0]
            self._m[key] = r
        return r

    def J(self, xs):
        r = self.bot
        for x in xs:
            r = self.join(r, x)
        return r

    def is_distributive(self):
        n = self.n
        for x in range(n):
            for y in range(n):
                for z in range(n):
                    if self.meet(x, self.join(y, z)) != self.join(self.meet(x, y), self.meet(x, z)):
                        return False
        return True


class Mod:
    def __init__(self, m, check_mono=True):
        self.m = m
        self.L = L = Lat(m['sets'])
        self.F = F = m['F']
        n, le, h = L.n, L.le, L.h
        if check_mono:
            for x in range(n):
                for y in range(n):
                    fxy = F[x][y]
                    for x2 in range(n):
                        if le[x][x2] and not le[fxy][F[x2][y]]:
                            raise ValueError('F not monotone in x')
                    for y2 in range(n):
                        if le[y][y2] and not le[fxy][F[x][y2]]:
                            raise ValueError('F not monotone in y')
        self.a = [self._gfp(x) for x in range(n)]
        self.b = [self._lfp(y) for y in range(n)]
        R = [set(i for i in range(n) if le[i][L.bot])]
        for _ in range(3):
            gen = set(R[-1]) | {self.a[x] for x in R[-1]} | {y for y in range(n) if self.b[y] in R[-1]}
            R.append(set(w for w in range(n) if any(le[w][g] for g in gen)))
        self.R = R
        self.lam = {}
        for q in range(n):
            if h[q] != 2:
                continue
            w = L.top
            for _ in range(n + 1):
                if h[w] <= 3:
                    break
                w = F[q][w]
            if h[w] <= 3:                  # a descent stuck above height 3 has no landing
                self.lam[q] = w
        self.rows = [q for q in self.lam if le[q][self.lam[q]] and self.lam[q] != q]
        self.E = {c: [e for e in self.rows if e != c and le[e][self.lam[c]] and self.lam[e] != self.lam[c]]
                  for c in self.rows}
        self.HU1 = all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n)
                       if h[B] >= 4 and le[s][B])
        self.tight3 = all(h[z] <= 3 for z in R[3])

    def _gfp(self, x):
        w = self.L.top
        while self.F[x][w] != w:
            w = self.F[x][w]
        return w

    def _lfp(self, y):
        w = self.L.bot
        while self.F[w][y] != w:
            w = self.F[w][y]
        return w

    def least_prefixed(self, y, base):
        L, F = self.L, self.F
        ps = [w for w in range(L.n) if L.le[base][w] and L.le[F[y][w]][w]]
        r = [w for w in ps if all(L.le[w][u] for u in ps)]
        assert len(r) == 1
        return r[0]

    def maxflat(self):
        R1 = self.R[1]
        le = self.L.le
        return [z for z in R1 if not any(w in R1 and w != z and le[z][w] for w in range(self.L.n))]


class Cycle:
    def __init__(self, M, seq):
        self.M = M
        L = M.L
        self.c = list(seq)
        N = self.N = len(seq)
        assert len(set(seq)) == N, 'not simple'
        for i in range(N):
            assert seq[(i + 1) % N] in M.E[seq[i]], ('non-edge', seq[i], seq[(i + 1) % N])
        self.m = [L.meet(seq[i], seq[(i + 1) % N]) for i in range(N)]
        self.Jc = L.J(M.lam[x] for x in seq)

    def T(self, y):
        return self.M.least_prefixed(y, self.M.L.join(self.Jc, y))

    def dominated(self, i, y, T=None):
        M, L = self.M, self.M.L
        T = self.T(y) if T is None else T
        mi = self.m[i]
        return L.le[L.join(mi, M.F[mi][T])][M.F[y][T]]

    def hdxcov(self, y):
        L = self.M.L
        T = self.T(y)
        return L.J([y] + [self.c[(i + 1) % self.N] for i in range(self.N) if self.dominated(i, y, T)])

    def hdx_at(self, z):
        M, L = self.M, self.M.L
        y = M.a[z]
        return L.le[z][y] and L.le[self.Jc][self.hdxcov(y)]

    def rising_maxflat(self):
        M, L = self.M, self.M.L
        return [z for z in M.maxflat() if L.le[z][M.a[z]]]

    def HDX(self):
        return any(self.hdx_at(z) for z in self.rising_maxflat())

    def CGS(self):
        M, L = self.M, self.M.L
        return any(L.le[self.Jc][M.a[y]] for y in M.R[2])

    # ---- brief428: the joint bound T* and the JointDom family (written from the statements) ----
    def Tstar(self):
        """least w >= J_C with F(m_i, w) <= w for every edge atom m_i"""
        M, L = self.M, self.M.L
        ps = [w for w in range(L.n) if L.le[self.Jc][w] and all(L.le[M.F[mi][w]][w] for mi in self.m)]
        t = [w for w in ps if all(L.le[w][u] for u in ps)]
        assert len(t) == 1
        return t[0]

    def P(self, y, Ts=None):
        """T* <= F(y, T*)"""
        M, L = self.M, self.M.L
        Ts = self.Tstar() if Ts is None else Ts
        return L.le[Ts][M.F[y][Ts]]

    def jdom(self, y, Ts=None):
        """F(m_i, T*) <= F(y, T*) for every edge atom (hypothesis of jointAtom_gfp at s = y)"""
        M, L = self.M, self.M.L
        Ts = self.Tstar() if Ts is None else Ts
        return all(L.le[M.F[mi][Ts]][M.F[y][Ts]] for mi in self.m)

    def phi_fixed(self):
        M, L = self.M, self.M.L
        Ts = self.Tstar()
        return L.J([M.F[mi][Ts] for mi in self.m]) == Ts

    def cols(self):
        M, L = self.M, self.M.L
        Ts = self.Tstar(); a = M.a; R1 = sorted(M.R[1]); mf = M.maxflat()
        return dict(
            JSA=any(self.P(a[z], Ts) for z in R1),
            JSAR=any(self.P(a[z], Ts) for z in R1 if L.le[z][a[z]]),
            JSWR=all(self.P(a[z], Ts) for z in mf if L.le[z][a[z]]),
            JUNR=L.le[Ts][L.J([M.F[a[z]][Ts] for z in R1 if L.le[z][a[z]]])],
            JSR=any(self.P(y, Ts) for y in M.R[2]),
            JPA=any(L.le[self.Jc][M.F[a[z]][self.Jc]] for z in R1),
            JPF=any(L.le[self.Jc][M.F[y][self.Jc]] for y in R1),
            JPW=all(L.le[self.Jc][M.F[a[z]][self.Jc]] for z in mf),
            JPR2=any(L.le[self.Jc][M.F[y][self.Jc]] for y in M.R[2]),
            JSF=any(self.P(y, Ts) for y in R1),
            JSW=all(self.P(a[z], Ts) for z in mf),
            JDA=any(self.jdom(a[z], Ts) for z in R1),
            JUN=L.le[Ts][L.J([M.F[a[z]][Ts] for z in R1])],
            AU=all(any(L.le[mi][a[z]] for z in R1) for mi in self.m),
            AUR=all(any(L.le[mi][z] and L.le[z][a[z]] for z in R1) for mi in self.m),
            AUM=all(L.le[mi][a[mi]] for mi in self.m),
            AUA=all(any(L.le[mi][a[z]] for z in R1) for mi in self.m),
            DIRU=any(all(L.le[M.F[a[z]][Ts]][M.F[a[zs]][Ts]] for z in R1) for zs in R1),
            DIRT=any(all(L.le[L.meet(M.F[a[z]][Ts], Ts)][M.F[a[zs]][Ts]] for z in R1) for zs in R1),
            HDX=self.HDX(), CGS=self.CGS(), PHI=self.phi_fixed(), Tstar=Ts, Jtop=(self.Jc == L.top), Ttop=(Ts == L.top))


def load(path):
    m = json.load(open(path))
    return m[0] if isinstance(m, list) else m


def cycle_seq(m, M):
    if m.get('sigma'):
        sig = {int(k): v for k, v in m['sigma'].items()}
        S = m['S']
        seq = [S[0]]
        while sig[seq[-1]] != seq[0]:
            seq.append(sig[seq[-1]])
        if sorted(seq) != sorted(S):
            return None
        return seq
    S = m['S']
    for perm in itertools.permutations(S[1:]):
        o = [S[0]] + list(perm)
        if all(o[(i + 1) % len(o)] in M.E[o[i]] for i in range(len(o))):
            return o
    return None
