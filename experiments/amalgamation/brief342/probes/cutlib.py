# brief run 35: definitional helpers (plain Python on a full table F; no SAT). Used by explore*.py and the replays.
import sys, os, json
A = '/home/user/mordor/experiments/amalgamation'
sys.path.insert(0, A); sys.path.insert(0, os.path.join(A, '..', 'separation'))
from bank import M

class C:
    """Cut data for a W0 model m. h = rank. Candidate cut: w != top, h(w) >= 3, phi(top) <= w."""
    def __init__(s, m):
        s.m = m; L = m.L; s.L = L; s.n = L.n; s.le = L.le; s.h = L.rank; s.bot = L.bot; s.top = L.top; s.F = m.F
        s.meet = L.meet; s.join = L.join
        s.phT = s.F[s.bot][s.top]
        s.Zs = set(m.Z); s.hi = [y for y in range(s.n) if s.h[y] > 2]
        s.cuts = [w for w in range(s.n) if w != s.top and s.h[w] > 2 and s.le[s.phT][w]]
    def rdesc(s, x, w, F=None):
        F = F or s.F; v = w; out = []
        while v not in out: out.append(v); v = s.meet[F[x][v]][w]
        return out
    def rlam(s, x, w, F=None):
        d = s.rdesc(x, w, F); return next((v for v in d if s.h[v] <= 2), None)
    def viol(s, w, F=None):
        """Tb_w violators (c, y): c atom of Z below w, y high <= w, F(c,y) ^ w <= c."""
        F = F or s.F; out = []
        for c in s.m.atoms:
            if not s.le[c][w]: continue
            for y in s.hi:
                if s.le[y][w] and s.le[s.meet[F[c][y]][w]][c]: out.append((c, y))
        return out
    def fixed_w(s, w, F=None):
        """mu-fixed atoms of F_w (restricted map on [bot, w]): q in Z below w, restricted landing p not in Z, phi(p) = q."""
        F = F or s.F; out = []
        for q in s.m.atoms:
            if not s.le[q][w]: continue
            p = s.rlam(q, w, F)
            if p is not None and F[s.bot][p] != s.bot and F[s.bot][p] == q: out.append(q)
        return out

def load_pool(path='pool_w0.json'):
    for x in json.load(open(path)):
        yield x, M(x['sets'], x['F'])
