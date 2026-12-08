# Briefer's definitional model API (plain Python on the full table F; written from the definitions in frontier §1).
import sys, itertools
sys.path.insert(0, '/home/user/mordor/experiments/separation')
from separator_stages import Lat

class M:
    def __init__(s, sets, F):
        L = s.L = Lat(sets); s.F = F; n = s.n = L.n; s.le = L.le; s.h = L.rank; s.bot, s.top = L.bot, L.top
        h, le, bot = s.h, s.le, s.bot
        s.phi = F[bot]; s.Zs = {y for y in range(n) if s.phi[y] == bot}
        s.atoms = [x for x in range(n) if h[x] == 1]; s.hi = [y for y in range(n) if h[y] > 2]
        s.cols = [c for c in s.atoms if c in s.Zs and any(s.phi[w] == c for w in range(n))]
        s.PJ = [z for z in s.Zs if h[z] == 2 and sum(le[c][z] for c in s.cols) >= 2]
        s._d = {}
    def desc(s, x):
        if x not in s._d:
            z = s.top; d = []
            while z not in d: d.append(z); z = s.F[x][z]
            s._d[x] = d
        return s._d[x]
    def lidx(s, x): return next((j for j, z in enumerate(s.desc(x)) if s.h[z] <= 2), None)
    def lam(s, x):
        j = s.lidx(x); return None if j is None else s.desc(x)[j]
    def tb(s, x): return all(not s.le[s.F[x][y]][x] for y in s.hi)
    def cg(s, x):
        l = s.lam(x); return l is not None and any(s.le[e][l] and not s.le[e][x] for e in s.cols)
    def dp(s, m):
        l = s.lam(m); return l is not None and not s.le[l][m]
    def fixed(s, q):
        l = s.lam(q); return s.h[q] == 1 and q in s.Zs and l is not None and l not in s.Zs and s.phi[l] == q
    def cert1(s, z):
        l = s.lam(z); return z in s.Zs and z != s.bot and l is not None and l not in s.Zs and s.le[s.phi[l]][z]
    # worlds
    def base(s):
        h, le = s.h, s.le
        mono = True  # stored models are monotone (checked by their testers); recheck cheaply on demand with monotone()
        abot = not any(y != s.bot and le[y][s.phi[y]] for y in range(s.n))
        return abot and h[s.top] >= 3 and all(h[z] <= 2 for z in s.Zs) and any(h[z] == 2 for z in s.Zs)
    def monotone(s):
        n, le, F = s.n, s.le, s.F
        return all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n) for y2 in range(n) if le[y][y2])
    def W0(s):
        return s.base() and all(s.lam(x) is not None for x in s.Zs) and all(s.tb(x) for x in s.Zs if x != s.bot)
    def nofix(s): return not any(s.fixed(q) for q in s.Zs)
    def Wb(s, tbset=None, cg=True):   # W without NoFix: colour rows land, Tb (+CG) at colour rows, PJ rows land, some PJ
        tbset = s.cols if tbset is None else tbset
        return (s.base() and bool(s.PJ) and all(s.lam(c) is not None for c in s.cols) and all(s.tb(c) for c in tbset)
                and (not cg or all(s.cg(c) for c in s.cols)) and all(s.lam(m) is not None for m in s.PJ))
    def cyc2(s):
        lm = {c: s.lam(c) for c in s.cols}
        return [(c, e) for c, e in itertools.combinations(s.cols, 2) if lm[c] == e and lm[e] == c]
    def stair(s, c, e):
        u = s.desc(c)[:s.lidx(c) + 1]; v = s.desc(e)[:s.lidx(e) + 1]
        return u, v
    def frontier(s, c, e):
        """UHB frontier as in ks_probe perfrd: the two landings + low meets u_j ^ v_k (j < i(c), k < i(e) i.e. both
        descent elements high) whose index parents are both high.  Returns list of (j, k, z)."""
        u = s.desc(c)[:s.lidx(c)]; v = s.desc(e)[:s.lidx(e)]; mt = s.L.meet; h = s.h
        out = [(len(u), 0, s.lam(c)), (0, len(v), s.lam(e))]
        for j in range(1, len(u)):
            for k in range(1, len(v)):
                if h[mt[u[j-1]][v[k]]] > 2 and h[mt[u[j]][v[k-1]]] > 2: out.append((j, k, mt[u[j]][v[k]]))
        return out
    def fullfrontier(s, c, e):
        """Minimal low corners of the whole staircase (landings included), as in anat.py."""
        u, v = s.stair(c, e); mt = s.L.meet; h = s.h; out = []
        for j in range(len(u)):
            for k in range(len(v)):
                z = mt[u[j]][v[k]]
                if h[z] <= 2 and (j == 0 or h[mt[u[j-1]][v[k]]] > 2) and (k == 0 or h[mt[u[j]][v[k-1]]] > 2): out.append((j, k, z))
        return out
