"""brief393 lat393.py: independent brute-force lattice code (no import from separator_stages, lat390 or the testers),
written from the statements of frontier §1 / brief393 §3. A model is a JSON dict with 'sets' (bitmask closed sets of a
closure system; the lattice is the family ordered by inclusion) and 'F' (n x n table, F[x][y] = index of F(x, y)).
Heights: longest chain from the bottom. k = 2 throughout unless given."""
import json, itertools


class Model:
    def __init__(self, m, k=2):
        if isinstance(m, str):
            m = json.load(open(m))
        if isinstance(m, list):
            m = m[0]
        self.raw = m
        self.k = m.get('k', k)
        sets = m['sets']
        n = len(sets)
        self.n = n
        self.F = m['F']
        pos = {v: i for i, v in enumerate(sets)}
        self.le = [[(sets[i] | sets[j]) == sets[j] for j in range(n)] for i in range(n)]
        self.mt = [[pos[sets[i] & sets[j]] for j in range(n)] for i in range(n)]
        ups = [[j for j in range(n) if self.le[i][j]] for i in range(n)]
        self.jn = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                common = [t for t in ups[i] if self.le[j][t]]
                least = [t for t in common if all(self.le[t][o] for o in common)]
                assert len(least) == 1
                self.jn[i][j] = least[0]
        bots = [i for i in range(n) if all(self.le[i][j] for j in range(n))]
        tops = [i for i in range(n) if all(self.le[j][i] for j in range(n))]
        assert len(bots) == 1 and len(tops) == 1
        self.bot, self.top = bots[0], tops[0]
        order = sorted(range(n), key=lambda i: bin(sets[i]).count('1'))
        h = [0] * n
        for j in order:
            h[j] = max([h[i] + 1 for i in range(n) if i != j and self.le[i][j]] or [0])
        self.h = h
        F = self.F
        for x in range(n):
            for x2 in ups[x]:
                for y in range(n):
                    assert self.le[F[x][y]][F[x2][y]] and self.le[F[y][x]][F[y][x2]], 'F not monotone'
        self.u = F[self.bot][self.top]
        self.atoms = [t for t in range(n) if h[t] == 1]
        self._lam = {}
        k = self.k
        self.rows = [q for q in range(n) if h[q] == k and self.lam(q) is not None and q != self.lam(q) and self.le[q][self.lam(q)]]

    # ---- basic lattice ops
    def J(self, xs):
        z = self.bot
        for x in xs:
            z = self.jn[z][x]
        return z

    def M(self, xs):
        z = self.top
        for x in xs:
            z = self.mt[z][x]
        return z

    def lam(self, q):
        """first point of height <= k+1 on the descent (F q)^i top."""
        if q in self._lam:
            return self._lam[q]
        z, seen = self.top, 0
        while self.h[z] > self.k + 1 and seen <= self.n + 1:
            z = self.F[q][z]
            seen += 1
        r = z if self.h[z] <= self.k + 1 else None
        self._lam[q] = r
        return r

    def edge(self, c, e):
        return e != c and self.le[e][self.lam(c)] and self.lam(e) != self.lam(c)

    def least_prefixed(self, lo, ts):
        """least T >= lo with F(t,T) <= T for every t in ts (top qualifies; meets of such T qualify)."""
        cand = [T for T in range(self.n) if self.le[lo][T] and all(self.le[self.F[t][T]][T] for t in ts)]
        x = self.M(cand)
        assert x in cand
        return x

    def high(self, B):
        return self.h[B] >= self.k + 2

    def closed_at_row(self, s, r):
        """land closure: no A with A <= F(s,A) v lam_r and A not <= lam_r (checked by brute force)."""
        L = self.lam(r)
        return all(self.le[A][L] or not self.le[A][self.jn[self.F[s][A]][L]] for A in range(self.n))

    # ---- S-structure
    def structure(self, S):
        S = sorted(S)
        E = [(c, e) for c in S for e in S if self.edge(c, e)]
        tr = sorted({t for t in self.atoms if self.le[t][self.u] and any(self.le[t][c] for c in S)})
        tme = [(c, e, t) for (c, e) in E for t in tr if self.le[t][c] and self.le[t][e]]
        change = [(c, e) for (c, e) in E if not any(self.le[t][c] and self.le[t][e] for t in tr)]
        eat = sorted({t for (_, _, t) in tme})
        carried = {}
        for (c, e, t) in tme:
            carried[(c, e, t)] = any((p, c) in E and self.le[t][p] for p in S)
        Jall = self.J([self.lam(c) for c in S])
        return dict(S=S, E=E, tr=tr, tme=tme, change=change, eat=eat, carried=carried, J=Jall)

    def hinge_top(self, t, c, e):
        return self.least_prefixed(self.jn[self.lam(c)][self.lam(e)], [t])

    def region_pins(self, c, e, t):
        U = self.hinge_top(t, c, e)
        return [B for B in range(self.n) if self.high(B) and self.le[self.lam(c)][B] and self.le[B][U] and self.le[self.F[t][B]][t]]

    def output(self, e, t, T):
        return self.le[e][self.jn[self.F[t][T]][t]]


def simple_cycles(m, maxlen=9):
    rows = m.rows
    succ = {c: [e for e in rows if m.edge(c, e)] for c in rows}
    out = []
    idx = {c: i for i, c in enumerate(rows)}

    def dfs(start, path, onp):
        c = path[-1]
        for e in succ[c]:
            if e == start and len(path) >= 2:
                out.append(list(path))
            elif idx[e] > idx[start] and e not in onp and len(path) < maxlen:
                onp.add(e); path.append(e)
                dfs(start, path, onp)
                path.pop(); onp.discard(e)
    for s in rows:
        dfs(s, [s], {s})
    return out


def chordless(m, cyc):
    L = len(cyc)
    for i in range(L):
        for j in range(L):
            if j in (i, (i + 1) % L):
                continue
            if m.edge(cyc[i], cyc[j]):
                return False
    return True
