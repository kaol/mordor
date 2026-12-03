"""Brief run 29: definitional model library (plain Python, full table F). Replay only, no SAT."""
import sys, json, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
import tight_probe as tp
ss = tp.ss
class Mdl:
    def __init__(s, sets, F):
        s.L = L = ss.Lat(sets); s.F = F; n = s.n = L.n; le = s.le = L.le; h = s.h = L.rank; s.bot = bot = L.bot; s.top = top = L.top
        s.phi = phi = F[bot]; s.Z = {y for y in range(n) if phi[y] == bot}
        s.atoms = [a for a in range(n) if h[a] == 1]; s.hi = [y for y in range(n) if h[y] > 2]
        s.cols = [a for a in s.atoms if a in s.Z and any(phi[w] == a for w in range(n))]
        s.hcs = {t for t in s.atoms if any(phi[X] == t for X in s.hi)}
        s._lam = {}
    def desc(s, x):
        out = [s.top]
        while s.F[x][out[-1]] not in out: out.append(s.F[x][out[-1]])
        return out
    def li(s, x): return next((j for j, y in enumerate(s.desc(x)) if s.h[y] <= 2), None)
    def lam(s, x):
        if x not in s._lam:
            j = s.li(x); s._lam[x] = None if j is None else s.desc(x)[j]
        return s._lam[x]
    def K(s, x):
        p = s.lam(x); return set() if p is None else {d for d in s.cols if s.le[d][p]}
    def self_(s, c): return s.lam(c) is not None and s.le[c][s.lam(c)]
    def exit_(s, x): p = s.lam(x); return p is not None and p not in s.Z
    def fixed(s, q): return q in s.Z and s.h[q] == 1 and s.exit_(q) and s.phi[s.lam(q)] == q
    def S(s, m): return [q for q in s.atoms if s.le[q][m] and s.lam(q) == m]
    def wits(s, m):
        S_ = s.S(m)
        return [t for t in s.hcs if s.le[t][m] and t not in S_ and not any(s.lam(t) is not None and s.le[q][s.lam(t)] for q in S_)]
    def star(s, m): return m in s.Z and s.h[m] == 2 and bool(s.S(m)) and not s.wits(m)
    def bad(s): return [(c, d) for c, d in itertools.combinations(s.cols, 2) if not (s.K(c) & s.K(d))]
    def kedge_bad(s): return [(c, d) for c, d in s.bad() if s.le[d][s.lam(c) if s.lam(c) is not None else s.bot] and s.lam(c) is not None or (s.lam(d) is not None and s.le[c][s.lam(d)])]
    def minimal(s, noNF=False):
        """W - Tb - unboundedness (the §319-§321 minimal world)."""
        L, n, le, h, bot, top, phi, Z, F = s.L, s.n, s.le, s.h, s.bot, s.top, s.phi, s.Z, s.F
        ok = all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n) for y2 in range(n) if le[y][y2])
        ok &= not any(y != bot and le[y][phi[y]] for y in range(n)) and all(h[y] <= 2 for y in Z) and any(h[y] == 2 for y in Z) and h[top] >= 3
        PJ = {m for m in Z if h[m] == 2 and sum(le[c][m] for c in s.cols) >= 2}
        ok &= bool(PJ) and all(s.lam(c) is not None and any(le[d][s.lam(c)] and d != c for d in s.cols) for c in s.cols)
        ok &= all(s.lam(m) is not None for m in PJ)
        if not noNF: ok &= not any(s.fixed(q) for q in s.atoms)
        return ok
def load(fn):
    out = []
    for d in json.load(open(fn)):
        F = d['F'] if isinstance(d['F'], list) else json.loads(d['F'])
        out.append(Mdl(d['sets'], F))
    return out
