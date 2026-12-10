# Brute-force model helpers (independent of the repo testers; stages by definition, a/b by Kleene iteration).
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss
class Ctx:
    def __init__(s, M, F=None, extra=2):
        s.M = M; s.k = M['k']; L = s.L = ss.Lat(M['sets']); s.F = F if F is not None else M['F']
        s.n = L.n; s.le = L.le; s.h = L.rank; s.top = L.top; s.H = L.height; s.jn = L.join; s.mt = L.meet
        s.A = [s.a(x) for x in range(s.n)]; s.B = [s.b(y) for y in range(s.n)]
        s.R = s.stages(s.k + extra)
    def a(s, x):
        v = s.top
        for _ in range(s.H + 2): v = s.F[x][v]
        return v
    def b(s, y):
        v = 0
        for _ in range(s.H + 2): v = s.F[v][y]
        return v
    def stages(s, K):
        R = [{0}]
        for _ in range(K):
            D = R[-1]; gen = set(D) | {s.A[x] for x in D} | {y for y in range(s.n) if s.B[y] in D}
            R.append({w for w in range(s.n) if any(s.le[w][g] for g in gen)})
        return R
    def desc(s, g):
        out = [s.top]
        for _ in range(s.H + 1): out.append(s.F[g][out[-1]])
        return out
    def good(s, g): return s.le[g][s.A[g]] or g in s.desc(g)
    def lam(s, q, k=None):
        k = s.k if k is None else k
        return next((z for z in s.desc(q) if s.h[z] <= k + 1), None)
    def world(s, k=None):
        k = s.k if k is None else k; R = s.R; h = s.h
        return s.top not in R[k + 1] and all(h[z] <= k + 1 for z in R[k + 1]) and any(h[z] > k for z in R[k])
    def diagfree(s, k=None):
        k = s.k if k is None else k
        return not any(s.h[r] >= i and s.le[r][s.F[r][r]] for i in range(1, k) for r in s.R[i])
    def goods(s, k=None):
        k = s.k if k is None else k
        return [g for g in s.R[k] if g != s.top and s.h[g] >= k and s.good(g)]
def load(fn='pool.json'):
    return [m for m in json.load(open(fn))]
class Sub:
    """A monotone map G on the up-set dom = [r, top] (dict of dicts), heights relative to r."""
    def __init__(s, c, r, G):
        s.c = c; s.r = r; s.dom = [x for x in range(c.n) if c.le[r][x]]; s.G = G
        hg = {}
        for x in sorted(s.dom, key=lambda x: c.h[x]):
            hg[x] = max([hg[w] + 1 for w in c.L.covers_dn[x] if w in hg] or [0])
        s.hg = hg; top = c.top
        def a(x):
            v = top
            for _ in range(c.H + 2): v = G[x][v]
            return v
        def b(y):
            v = r
            for _ in range(c.H + 2): v = G[v][y]
            return v
        s.A = {x: a(x) for x in s.dom}; s.B = {y: b(y) for y in s.dom}
        R = [{r}]
        for _ in range(3):
            D = R[-1]; gen = set(D) | {s.A[x] for x in D} | {y for y in s.dom if s.B[y] in D}
            R.append({w for w in s.dom if any(c.le[w][g] for g in gen)})
        s.R = R
    def desc(s, g):
        out = [s.c.top]
        for _ in range(s.c.H + 1): out.append(s.G[g][out[-1]])
        return out
    def good(s, g): return s.c.le[g][s.A[g]] or g in s.desc(g)
    def w1(s):  # backGood1_one_all hypotheses
        return s.c.top not in s.R[2] and all(s.hg[z] <= 2 for z in s.R[2])
    def goods1(s):
        return [g for g in s.R[1] if g != s.c.top and s.hg[g] >= 1 and s.good(g)]
def rounded(c, r):
    dom = [x for x in range(c.n) if c.le[r][x]]
    return Sub(c, r, {x: {y: c.jn[c.F[x][y]][r] for y in dom} for x in dom})
