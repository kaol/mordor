"""brief407 bf407.py: brute-force evaluator written from the statements (brief run 61). Shares no code with the
worker's testers or verdict405/vrf405.py: the lattice is rebuilt from the bitmask family 'sets' (order = inclusion,
join = least member containing the union, height = longest chain from bottom).

Definitions (k = 2): h = height; lam(q) = first element of height <= 3 on (F q)^i top; rows: h(q) = 2, q < lam(q);
edge c -> e iff e != c, e <= lam(c), lam(e) != lam(c); cycle set S: nonempty set of rows each with an S-successor;
J = join of lam(c), c in S; p = F(bot, J); u = F(bot, top); trace atoms of S: atoms below a row of S.
HU0: no B with h(B) >= 4 has F(bot,B) = bot.  HT at t: for every B >= t with h(B) >= 4, F(t,B) not <= t.
JBridge: some flat y (F(bot,y) = bot) has J <= F(y,J).
"""
import json, sys


class Lat:
    def __init__(s, sets):
        s.sets = list(sets); n = s.n = len(sets)
        s.le = [[(sets[i] | sets[j]) == sets[j] for j in range(n)] for i in range(n)]
        pos = {x: i for i, x in enumerate(sets)}
        s.bot = min(range(n), key=lambda i: bin(sets[i]).count('1'))
        s.top = max(range(n), key=lambda i: bin(sets[i]).count('1'))
        assert all(s.le[s.bot][i] and s.le[i][s.top] for i in range(n))
        def jn(i, j):
            c = [t for t in range(n) if s.le[i][t] and s.le[j][t]]
            m = [t for t in c if all(s.le[t][t2] for t2 in c)]
            assert len(m) == 1; return m[0]
        s.join = [[jn(i, j) for j in range(n)] for i in range(n)]
        def mt(i, j):
            c = [t for t in range(n) if s.le[t][i] and s.le[t][j]]
            m = [t for t in c if all(s.le[t2][t] for t2 in c)]
            assert len(m) == 1; return m[0]
        s.meet = [[mt(i, j) for j in range(n)] for i in range(n)]
        order = sorted(range(n), key=lambda i: bin(sets[i]).count('1'))
        h = [0] * n
        for j in order:
            h[j] = max([h[i] + 1 for i in range(n) if i != j and s.le[i][j]] or [0])
        s.h = h
        s.covers_up = [[j for j in range(n) if j != i and s.le[i][j] and h[j] == h[i] + 1 and True] for i in range(n)]
        # covers: j > i with nothing strictly between
        s.covers_up = [[j for j in range(n) if j != i and s.le[i][j] and not any(t not in (i, j) and s.le[i][t] and s.le[t][j] for t in range(n))] for i in range(n)]


class Model:
    def __init__(s, L, F, k=2):
        s.L = L; s.F = F; s.k = k; n = L.n; le = L.le; h = L.h; top = L.top; bot = L.bot
        s.n = n
        for x in range(n):
            for x2 in range(n):
                if le[x][x2]:
                    for y in range(n):
                        assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'F not monotone'
        def lam(q):
            v = top
            for _ in range(n + 3):
                if h[v] <= k + 1: return v
                v = F[q][v]
            return None
        s.lam = [lam(q) for q in range(n)]
        s.rows = [q for q in range(n) if h[q] == k and s.lam[q] is not None and le[q][s.lam[q]] and s.lam[q] != q]
        s.succ = {c: [e for e in s.rows if e != c and le[e][s.lam[c]] and s.lam[e] != s.lam[c]] for c in s.rows}

    def a(s, x):
        v = s.L.top
        while s.F[x][v] != v: v = s.F[x][v]
        return v

    def b(s, y):
        v = s.L.bot
        while s.F[v][y] != v: v = s.F[v][y]
        return v

    def flat(s, y): return s.F[s.L.bot][y] == s.L.bot

    def core(s, V=None):
        V = set(s.rows if V is None else V)
        while True:
            T = {c for c in V if any(e in V for e in s.succ[c])}
            if T == V: return V
            V = T

    def is_cycle_set(s, S):
        S = set(S); return bool(S) and S <= set(s.rows) and all(any(e in S for e in s.succ[c]) for c in S)

    def J(s, S):
        z = s.L.bot
        for c in S: z = s.L.join[z][s.lam[c]]
        return z

    def high(s, B): return s.L.h[B] >= s.k + 2

    def HT_at(s, t):
        L = s.L; F = s.F
        return all(not L.le[F[t][B]][t] for B in range(s.n) if s.high(B) and L.le[t][B])

    def HU0(s):
        return all(s.F[s.L.bot][B] != s.L.bot for B in range(s.n) if s.high(B))

    def HU1(s):
        return s.HU0() and all(s.HT_at(t) for t in range(s.n) if s.L.h[t] == 1)

    def trace_atoms(s, S):
        L = s.L
        return sorted({t for t in range(s.n) if L.h[t] == 1 and any(L.le[t][c] for c in S)})

    def traceHT(s, S): return all(s.HT_at(t) for t in s.trace_atoms(S))

    def jbridge_witnesses(s, S):
        J = s.J(S); L = s.L
        return [y for y in range(s.n) if s.flat(y) and L.le[J][s.F[y][J]]]

    def stages(s, m=3):
        L = s.L; n = s.n
        A = [s.a(x) for x in range(n)]; B = [s.b(y) for y in range(n)]
        R = [{w for w in range(n) if L.le[w][L.bot]}]
        for _ in range(m):
            D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
            R.append({w for w in range(n) if any(L.le[w][g] for g in gen)})
        return R


def load(fn):
    M = json.load(open(fn)); Ms = M if isinstance(M, list) else [M]
    out = []
    for m in Ms:
        L = Lat(m['sets']); out.append((m, Model(L, m['F'], m.get('k', 2))))
    return out


if __name__ == '__main__':
    for fn in sys.argv[1:]:
        for m, M in load(fn):
            S = m.get('S') or sorted(M.core())
            print(fn, 'n', M.n, 'S', S, 'cycle set', M.is_cycle_set(S), 'J', M.J(S), 'top', M.L.top,
                  'HU0', M.HU0(), 'HU1', M.HU1(), 'traceHT', M.traceHT(S), 'JBridge', M.jbridge_witnesses(S))
