"""brief390 lat390.py: independent brute-force lattice code for k = 2 RegionJoinTop anatomy (no shared code with
separator_stages or the testers). A model is a JSON dict with 'sets' (bitmask closed sets, index 0 = bottom, last = top)
and 'F' (n x n table, F[x][y] = index of F(x, y)). Written from the statements of frontier §1 / brief390 §3."""
import json, itertools

class M:
    def __init__(s, m, k=2):
        if isinstance(m, str): m = json.load(open(m))
        if isinstance(m, list): m = m[0]
        s.raw = m; s.k = k
        S = m['sets']; n = len(S); s.n = n; s.F = m['F']
        ix = {v: i for i, v in enumerate(S)}
        s.le = [[(S[i] & ~S[j]) == 0 for j in range(n)] for i in range(n)]
        s.mt = [[ix[S[i] & S[j]] for j in range(n)] for i in range(n)]
        def jn(i, j):
            cand = [t for t in range(n) if s.le[i][t] and s.le[j][t]]
            best = [t for t in cand if all(s.le[t][o] for o in cand)]
            assert len(best) == 1; return best[0]
        s.jn = [[jn(i, j) for j in range(n)] for i in range(n)]
        bot = [i for i in range(n) if all(s.le[i][j] for j in range(n))]; top = [i for i in range(n) if all(s.le[j][i] for j in range(n))]
        assert bot == [0] and len(top) == 1; s.top = top[0]
        # height = length of the longest chain from bottom
        order = sorted(range(n), key=lambda i: bin(S[i]).count('1'))
        h = [0] * n
        for j in order:
            h[j] = max([h[i] + 1 for i in range(n) if i != j and s.le[i][j]] or [0])
        s.h = h
        F = s.F
        for x in range(n):
            for x2 in range(n):
                if s.le[x][x2]:
                    for y in range(n):
                        assert s.le[F[x][y]][F[x2][y]] and s.le[F[y][x]][F[y][x2]], 'F not monotone'
        s.u = F[0][s.top]
        s.atoms = [t for t in range(n) if h[t] == 1]
        s.HU0 = all(F[0][B] != 0 for B in range(n) if h[B] >= k + 2)
        s.lamc = {}
        s.rows = [q for q in range(n) if h[q] == k and s.lam(q) is not None and s.le[q][s.lam(q)] and q != s.lam(q)]
        s.E = {c: [x for x in s.rows if x != c and s.le[x][s.lam(c)] and s.lam(x) != s.lam(c)] for c in s.rows}
    def lam(s, q):
        if q in s.lamc: return s.lamc[q]
        z = s.top
        for _ in range(s.n + 2):
            if s.h[z] <= s.k + 1: s.lamc[q] = z; return z
            z = s.F[q][z]
        s.lamc[q] = None; return None
    def join(s, xs):
        z = 0
        for x in xs: z = s.jn[z][x]
        return z
    def meet(s, xs):
        z = s.top
        for x in xs: z = s.mt[z][x]
        return z
    def least(s, lo, ts):
        """least T >= lo with F(t,T) <= T for every t in ts (exists: top qualifies, meets of prefixed are prefixed)."""
        cand = [T for T in range(s.n) if s.le[lo][T] and all(s.le[s.F[t][T]][T] for t in ts)]
        x = s.meet(cand); assert x in cand; return x
    def pin(s, t, B): return s.le[s.F[t][B]][t]
    def high(s, B): return s.h[B] >= s.k + 2
    def desc(s, t, T):
        out = [T]; z = T
        for _ in range(s.n + 2):
            z2 = s.F[t][z]
            if z2 == z: break
            out.append(z2); z = z2
        return out

class Conf:
    """A row set S (every row with an S-successor) in model m: trace atoms, trace-meet edges, change edges, regions."""
    def __init__(s, m, S):
        s.m = m; s.S = list(S)
        assert all(q in m.rows for q in S), 'rows'
        assert all(any(e in S for e in m.E[c]) for c in S), 'successor-closed'
        s.edges = [(c, e) for c in S for e in m.E[c] if e in S]
        s.lines = {c: m.lam(c) for c in S}
        s.J = m.join(s.lines.values())
        s.tatoms = [t for t in m.atoms if m.le[t][m.u] and any(m.le[t][c] for c in S)]
        s.lab = {}
        for (c, e) in s.edges:
            mm = m.mt[c][e]
            s.lab[(c, e)] = mm if (m.h[mm] == 1 and m.le[mm][m.u]) else None   # None = change edge
        s.tme = [(c, e, s.lab[(c, e)]) for (c, e) in s.edges if s.lab[(c, e)] is not None]
        s.che = [(c, e) for (c, e) in s.edges if s.lab[(c, e)] is None]
    def U(s, c, e, t):
        m = s.m; return m.least(m.jn[s.lines[c]][s.lines[e]], [t])
    def region(s, c, e, t):
        m = s.m; U = s.U(c, e, t)
        return [B for B in range(m.n) if m.high(B) and m.le[s.lines[c]][B] and m.le[B][U]]
    def regpins(s):
        m = s.m; out = []
        for (c, e, t) in s.tme:
            for B in s.region(c, e, t):
                if m.pin(t, B): out.append((c, e, t, B))
        return out
    def Tjoint(s): return s.m.least(s.J, s.tatoms)
    def Tu(s): return s.m.least(s.J, [s.m.u])

def simple_cycles(m, S):
    S = sorted(S); out = []
    adj = {c: [e for e in m.E[c] if e in S] for c in S}
    def dfs(start, v, path, seen):
        for w in adj[v]:
            if w == start: out.append(list(path))
            elif w > start and w not in seen:
                seen.add(w); path.append(w); dfs(start, w, path, seen); path.pop(); seen.discard(w)
    for st in S: dfs(st, st, [st], {st})
    return out

def minimal_sets(m, S):
    """vertex sets of simple cycles in S that are successor-closed and minimal (every cycle inside is Hamiltonian)."""
    cyc = simple_cycles(m, S); sets = {frozenset(c) for c in cyc}; out = []
    for V in sets:
        if all(any(e in V for e in m.E[c]) for c in V) and not any(W < V for W in sets if all(any(e in W for e in m.E[c]) for c in W)):
            out.append(V)
    return out
