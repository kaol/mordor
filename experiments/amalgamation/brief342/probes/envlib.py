# brief run 36: definitional helpers for envN cuts (plain Python on a full table F; no SAT).
# Everything here is computed from the definitions in RaiseLift.lean / EnvLand.lean:
#   candidate cut w: w != top, h(w) >= 3, phi(top) <= w
#   envE(x, y) at high y = meet { u_{j+1}(x) : y <= u_j(x) }  (u_j = row x's descent from top); F(x, y) at low y
#   envN(c, y) for an atom c of Z: meet of envE(m, y) over the lines m of Z above c, else envE(c, y)
#   envN violator at w: atom c of Z, c <= w, high y <= w, envN(c, y) meet w <= c
#   RN4 world: W0 + n1 (bank.M.w0) + NSL + non-base (N >= 2, >= 3 colours, a bad pair, a pair-join, colours unbounded in Z)
#              + some candidate cut
import sys, os, json
A = '/home/user/mordor/experiments/amalgamation'
sys.path.insert(0, A); sys.path.insert(0, os.path.join(A, '..', 'separation'))
from bank import M, width

class E:
    def __init__(s, m):
        s.m = m; L = m.L; s.L = L; s.n = L.n; s.le = le = L.le; s.h = h = L.rank; s.bot = L.bot; s.top = L.top
        s.F = F = m.F; s.meet = L.meet; s.join = L.join; s.phi = phi = F[s.bot]
        s.Zs = set(m.Z); s.hi = [y for y in range(s.n) if h[y] > 2]
        s.phT = phi[s.top]
        s.cuts = [w for w in range(s.n) if w != s.top and h[w] > 2 and le[s.phT][w]]
        s.lines = m.M2; s.atoms = m.atoms
        s.cols = [c for c in s.atoms if any(phi[y] == c for y in range(s.n))]
        s._env = {}
        s.rel = {c: ([l for l in s.lines if le[c][l]] or [c]) for c in s.atoms}
    def envE(s, x, y):
        if (x, y) not in s._env:
            if s.h[y] <= 2: s._env[x, y] = s.F[x][y]
            else:
                r = s.top
                for t in s.m.desc(x):
                    if s.le[y][t]: r = s.meet[r][s.F[x][t]]
                s._env[x, y] = r
        return s._env[x, y]
    def envN(s, c, y):
        r = s.top
        for l in s.rel[c]: r = s.meet[r][s.envE(l, y)]
        return r
    def viol(s, w):
        le, meet = s.le, s.meet; out = []
        for c in s.atoms:
            if not le[c][w]: continue
            for y in s.hi:
                if le[y][w] and le[meet[s.envN(c, y)][w]][c]: out.append((c, y))
        return out
    def clean(s): return [w for w in s.cuts if not s.viol(w)]
    def nsl(s): return all(s.m.lam(l) is not None and not s.le[s.m.lam(l)][l] for l in s.lines)
    def nonbase(s):
        m, le = s.m, s.le
        if m.N is None or m.N < 2 or len(s.cols) < 3: return False
        if any(m.lam(c) is None for c in s.cols): return False
        K = {c: {d for d in s.cols if le[d][m.lam(c)]} for c in s.cols}
        bad = any(not (K[a] & K[b]) for i, a in enumerate(s.cols) for b in s.cols[i + 1:])
        PJ = any(sum(le[c][l] for c in s.cols) >= 2 for l in s.lines)
        unb = not any(all(le[c][z] for c in s.cols) for z in m.Z)
        return bad and PJ and unb
    def rn4world(s): return s.m.w0 and s.h[s.top] >= 3 and s.nsl() and s.nonbase() and bool(s.cuts)
    def fixed(s): return [q for q in s.atoms if s.m.fixed(q)]

def load(path):
    d = json.load(open(path)); d = d if isinstance(d, list) else [d]
    for x in d:
        F = json.loads(x['F']) if isinstance(x['F'], str) else x['F']
        yield x, M(x['sets'], F)
