"""brief367 brute-force library, written from the statements in docs/frontier.md §1 (not from ex47/cc4).
Model = dict(sets, F, k). Lattice from separator_stages.Lat; h = rank (longest chain from bottom).
  a(x) = gfp of y -> F(x,y)   (Kleene from top);   b(y) = lfp of x -> F(x,y)   (Kleene from bottom)
  R_0 = {bot}, R_{j+1} = down(R_j u a(R_j) u b^{-1}(R_j))
  lam(q) = first descent point (F q)^i top of height <= k+1
  rows   = height-k q (q != top) with q < lam(q)            (the NCCr vertex set)
  edge c -> e iff c != e, e <= lam(c), lam(e) != lam(c)
  core   = largest successor-closed subset of rows (nonempty iff a directed cycle exists)
  HU_j   = no x with h x <= j and a high y >= x (h y >= k+2) with F(x,y) <= x
  bridge = r with F(bot,r) = bot and F(r,top) = top."""
import sys, json, itertools
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss


class M:
    def __init__(s, sets, F, k):
        s.L = L = ss.Lat(sets); s.F = F; s.k = k
        n = s.n = L.n; le = s.le = L.le; s.h = h = L.rank; s.top = top = L.top
        for x in range(n):
            for x2 in range(n):
                if le[x][x2]:
                    for y in range(n):
                        assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'monotone'
        s.A = [s._a(x) for x in range(n)]; s.B = [s._b(y) for y in range(n)]
        s.R = [{w for w in range(n) if le[w][0]}]
        for _ in range(k + 2):
            D = s.R[-1]; gen = set(D) | {s.A[x] for x in D} | {y for y in range(n) if s.B[y] in D}
            s.R.append({w for w in range(n) if any(le[w][g] for g in gen)})
        s.lam = [s._lam(q) for q in range(n)]
        s.rows = [q for q in range(n) if h[q] == k and q != top and s.lam[q] is not None and le[q][s.lam[q]] and s.lam[q] != q]
        s.E = {c: [e for e in s.rows if e != c and le[e][s.lam[c]] and s.lam[e] != s.lam[c]] for c in s.rows}
        V = set(s.rows)
        while True:
            T = {c for c in V if any(e in V for e in s.E[c])}
            if T == V: break
            V = T
        s.core = sorted(V)
        s.high = [y for y in range(n) if h[y] >= k + 2]

    def _a(s, x):
        v = s.top
        while s.F[x][v] != v: v = s.F[x][v]
        return v

    def _b(s, y):
        v = 0
        while s.F[v][y] != v: v = s.F[v][y]
        return v

    def desc(s, q):
        out = [s.top]
        for _ in range(s.n + 1):
            nx = s.F[q][out[-1]]
            if nx == out[-1]: break
            out.append(nx)
        return out

    def _lam(s, q):
        for u in s.desc(q):
            if s.h[u] <= s.k + 1: return u
        return None

    def prev_high(s, q):
        """the descent point just before lam(q) (height >= k+2)"""
        d = s.desc(q); i = d.index(s.lam[q]); return d[i - 1]

    def HU(s, j):
        le, F = s.le, s.F
        return not any(le[x][y] and le[F[x][y]][x] for x in range(s.n) if s.h[x] <= j for y in s.high)

    def bridges(s, height=None):
        return [r for r in range(s.n) if s.F[0][r] == 0 and s.F[r][s.top] == s.top
                and (height is None or s.h[r] == height)]

    def simple_cycles(s, V=None, maxlen=12, limit=20000):
        V = set(s.core if V is None else V); out = []; order = sorted(V)
        pos = {c: i for i, c in enumerate(order)}
        def dfs(start, path, seen):
            if len(out) >= limit: return
            for e in s.E[path[-1]]:
                if e not in V or pos[e] < pos[start]: continue
                if e == start and len(path) >= 2: out.append(list(path)); continue
                if e in seen or len(path) >= maxlen: continue
                seen.add(e); path.append(e); dfs(start, path, seen); path.pop(); seen.discard(e)
        for c in order: dfs(c, [c], {c})
        return out

    def chordless(s, cy):
        m = len(cy)
        for i, c in enumerate(cy):
            for j, e in enumerate(cy):
                if j in (i, (i + 1) % m) : continue
                if e in s.E[c]: return False
        return True

    def meet(s, xs):
        t = s.top
        for x in xs: t = s.L.meet[t][x]
        return t

    def join(s, xs):
        t = 0
        for x in xs: t = s.L.join[t][x]
        return t


def load(fn):
    D = json.load(open(fn)); D = D[0] if isinstance(D, list) else D
    return M(D['sets'], D['F'], D.get('k', 3))
