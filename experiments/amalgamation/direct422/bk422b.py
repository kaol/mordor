"""§34.3z⁴²² bk422b = bk422 + CWL (SAT = no flat z with lam_c <= a(z) for a flat row c of C and a witness). bk422 = bk421 + CWF (SAT = no flat z with a(z) >= a flat row of C and J_C <= a(z) or J_C <= a(a(z))) and
CWA (same with any row of C). Witness and cover literals are forced TRUE from below only (sound for UNSAT).
"""
"""§34.3z⁴²¹ bk421 = brief420 bk420 + columns EAF (SAT = the simple cycle has an edge whose meet atom is not in R_1) and
SRF (SAT = no row of the simple cycle is in R_1); same negative-stage-literal polarity as CGS.
"""
"""brief420 bk420.py (+ CGS: SAT = a simple directed cycle C with no y in R_2 having J_C <= a(y); CGS1: same with R_1.
  Only negative stage literals, so UNSAT is sound; SAT replayed by brute force (J_C, R_j, a recomputed)): copy of direct419/bk419b.py (bk417 lineage, upward-closure stages) plus the cycle-atom columns
(SAT = counterexample; S is forced to be ONE simple directed cycle via a chosen successor permutation and positions):
  AJ   SAT = a simple directed cycle C of rows (under the flags) whose meet-atom join s_C = join_i (c_{i-1} meet c_i) is
            NOT in R_2                         (AtomJoinStage(2), the lead, fails)
  AJ1  SAT = ... s_C NOT in R_1 (not flat)      (mutant AtomJoinFlat)
  AJJ  SAT = ... J_C = join of the lines of C NOT in R_2   (mutant: JoinStage_2 on the cycle)
  AJA  SAT = ... s_C in neither R_1 nor down a(R_1)  (programme B: a-route only; needs exact R_1, see note)
Only NEGATIVE stage literals are asserted for AJ/AJ1/AJJ, so the upward-closure stages are sound in both directions
(a true counterexample satisfies every clause; in any model the forced r_j contain the true R_j).  AJA asserts
"no flat y with s_C <= a(y)" through r(1,y): sound for UNSAT; SAT replayed by brute force (lib420)."""
"""§34.3z⁴¹⁹: bk418 plus columns D2T, D2M, D2S (as in enc419; SAT = fails at every internal edge) and flag XFA
(some atom t with F(bot,t) = bot has a high post-fixed point; exact under AB)."""
"""§34.3z⁴¹⁸: copy of brief417/probes/bk417.py (brief run 65) with the worker's columns added:
  flags HAd (AH_1 only at y in R_1 with h(y) <= d), TA / NA (AH_1 only at y in R_1 above some / no trace atom, an atom
  below a row of S); column HT2 (every internal edge join j has no F(bot,.)-prefixed z >= j in R_1 u down a(R_1):
  D2 HingeTopRoute fails).  SAT models are checked by direct418/vrf418.py."""
"""brief417 bk417.py -- Birkhoff encoding of the k = 2 cycle world (brief run 65, outside briefer).

New encoding lineage (not order, not one-hot): every corpus lattice used here is a ring of sets (checked at load:
closed under union and intersection), hence distributive, and an element is determined by the set of join-irreducibles
(JIs) below it.  F(x, y) is encoded by |JI| booleans f[x][y][p] <=> p <= F(x, y), constrained to be a down-set of the JI
poset.  Then  u <= F(x,y)  is an AND of |JI(u)| literals,  F(x,y) <= v  an AND of negative literals,  height = popcount.
Monotonicity in each argument is bitwise along covers.  (On the 72-element lattice F costs 72*72*7 = 36288 variables.)

Stages (k = 2), one-directional forcing (so every true model satisfies the clauses with r_j = the true R_j; UNSAT is
sound; SAT models are replayed exactly by brute force in this file and again by vrf417.py):
  r0 = {bot};  r_{j+1} forced by: r_j[x];  r_j[x] and w <= F(x, w)  (w post-fixed in row x, so w <= a(x));
  r_j[x] and F(x, y) <= x  (x pre-fixed in column y, so b(y) <= x);  down-closure along covers.
  (b(y) in R_j iff some x in R_j has F(x,y) <= x;  w <= a(x) iff some w' >= w has w' <= F(x,w'): both routes complete.)

World flags (joined by '+'); "high" means height >= k+2 = 4:
  EHj   every z in R_j has height <= 3                       (EH_2 = R_2 of height <= k+1)
  AHj   for x in R_j and high z: not z <= F(x,z)               (a(x) of height <= 3)
  TKj   for x in R_j and high z: not F(x,z) <= x               (TK_j)
  HUj   for s of height <= j and high B >= s: not F(s,B) <= s (HU_j)
  AB    a(bot) = bot: no w != bot with w <= F(bot, w)
  TOj   top not in R_j
  W     = EH2+AH2+TK2  (R_3 tight, by tight_succ_iff at k = 2; HU_1 follows by hu_of_world, so W also adds HU1, and AB
          (aBot_eq_bot_of_cycle_hu2: HU_1 and a cycle force a(bot) = bot) -- both redundant theorems, flagged in output)
  Wbare = EH2+AH2+TK2 only
Cycle part: rows = elements q of height 2; descent d_0 = top, d_{i+1} = F(q, d_i) (bits), landing lam_q = first d_i of
height <= 3; X(q) <=> landed and q < lam_q.  Edge c -> e: e != c, e <= lam_c, lam_e != lam_c.
Columns (SAT meaning printed per run):
  CY    SAT = a nonempty set S of rows, S subset of X, every member with an out-edge into S   (a cycle set)
  vac   SAT = the world alone has a model (no cycle asked)
  ED    SAT = the world with one edge c -> e between rows of X (vacuity of the cycle's local configuration)
  PA2   SAT = the world with a directed path c0 -> c1 -> c2 of three distinct rows of X
Options: FIX=model.json (F fixed to a stored model on the same sets), CUBE=q1,q2 (assume S(q)), NEG=x1,.. (assume not S(x)),
         LEAST=q (S(q) and not S(x) for rows x < q in row order).
Usage: python3 bk417.py LATTICE.json COL FLAGS [OUT.json]
"""
import sys, json, itertools, time, os
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

K = int(__import__('os').environ.get('K', '2'))   # level k (default 2)

def load(path):
    d = json.load(open(path))
    sets = list(d['sets']); S = set(sets)
    assert len(S) == len(sets)
    assert all((a | b) in S and (a & b) in S for a in S for b in S), 'not a ring of sets'
    return d, sets

class Lat:
    def __init__(self, sets):
        self.sets = sets; n = self.n = len(sets); self.idx = {s: i for i, s in enumerate(sets)}
        le = self.le = [[(sets[a] & sets[b]) == sets[a] for b in range(n)] for a in range(n)]
        self.bot = min(range(n), key=lambda i: bin(sets[i]).count('1')); self.top = max(range(n), key=lambda i: bin(sets[i]).count('1'))
        assert all(le[self.bot][i] and le[i][self.top] for i in range(n))
        lt = lambda a, b: le[a][b] and a != b
        self.dn = [[b for b in range(n) if lt(b, a) and not any(lt(b, c) and lt(c, a) for c in range(n))] for a in range(n)]
        self.up = [[b for b in range(n) if a in self.dn[b]] for a in range(n)]
        self.ji = [a for a in range(n) if len(self.dn[a]) == 1]
        self.J = [frozenset(p for p, j in enumerate(self.ji) if le[j][a]) for a in range(n)]
        assert len(set(self.J)) == n, 'JI sets not injective'
        self.fromJ = {self.J[a]: a for a in range(n)}
        self.h = [len(self.J[a]) for a in range(n)]
        # check height = longest chain length via covers
        hh = [0] * n
        for a in sorted(range(n), key=lambda i: self.h[i]):
            hh[a] = max([hh[b] + 1 for b in self.dn[a]], default=0)
        assert hh == self.h, 'height != #JI'
        self.H = self.h[self.top]
        m = len(self.ji)
        # JI poset: p below q
        self.jdn = [[p for p in range(m) if p != q and le[self.ji[p]][self.ji[q]]] for q in range(m)]
        self.join = lambda a, b: self.fromJ[self.J[a] | self.J[b]]

def build(L, col, flags, fix=None, cube=(), neg=()):
    n, m, h, J = L.n, len(L.ji), L.h, L.J
    bot, top = L.bot, L.top
    hi = [z for z in range(n) if h[z] >= K + 2]
    pool = {}
    def v(*key):
        if key not in pool: pool[key] = len(pool) + 1
        return pool[key]
    cls = []
    add = cls.append
    f = lambda x, y, p: v('f', x, y, p)
    le_F = lambda u, x, y: [f(x, y, p) for p in J[u]]                 # u <= F(x,y)  <=> AND
    F_le = lambda x, y, w: [-f(x, y, p) for p in range(m) if p not in J[w]]  # F(x,y) <= w <=> AND
    for x in range(n):
        for y in range(n):
            for q in range(m):
                for p in L.jdn[q]: add([-f(x, y, q), f(x, y, p)])
            for x2 in L.up[x]:
                for p in range(m): add([-f(x, y, p), f(x2, y, p)])
            for y2 in L.up[y]:
                for p in range(m): add([-f(x, y, p), f(x, y2, p)])
    if fix is not None:
        for x in range(n):
            for y in range(n):
                for p in range(m): add([f(x, y, p)] if p in J[fix[x][y]] else [-f(x, y, p)])
    # stages, forced
    r = lambda j, x: v('r', j, x)
    for x in range(n): add([r(0, x)] if x == bot else [-r(0, x)])
    fl0 = [t for t in flags.split('+') if t]
    if 'W' in fl0 or 'Wbare' in fl0: fl0 = fl0 + [f'EH{K}']          # W / Wbare read R_K (fixed: stages built to R_K)
    NST = max([2] + [int(t[2:]) for t in fl0 if t[:2] in ('EH', 'AH', 'TK', 'TO') and t[2:].isdigit()])
    for j in range(NST):
        for x in range(n):
            add([-r(j, x), r(j + 1, x)])
            for x2 in L.dn[x]: add([-r(j + 1, x), r(j + 1, x2)])
            for w in range(n):
                # x in R_j, w post-fixed in row x  ->  w in R_{j+1}
                add([-r(j, x)] + [-l for l in le_F(w, x, w)] + [r(j + 1, w)])
                # x in R_j, F(x,w) <= x  ->  w in R_{j+1}   (column w pre-fixed at x)
                add([-r(j, x)] + [-l for l in F_le(x, w, x)] + [r(j + 1, w)])
    fl = [t for t in flags.split('+') if t]
    notes = []
    if 'W' in fl:
        fl = [t for t in fl if t != 'W'] + [f'EH{K}', f'AH{K}', f'TK{K}', f'HU{K-1}'] + (['AB'] if K == 2 else []); notes.append(f'W = EH{K}+AH{K}+TK{K} (R_{K+1} tight) + HU{K-1} (hu_of_world)' + (' + AB (aBot_eq_bot_of_cycle_hu2)' if K == 2 else ''))
    if 'Wbare' in fl: fl = [t for t in fl if t != 'Wbare'] + [f'EH{K}', f'AH{K}', f'TK{K}']
    for t in fl:
        if t[:2] == 'EH':
            j = int(t[2:])
            for z in range(n):
                if h[z] > K + 1: add([-r(j, z)])
        elif t[:2] == 'AH' and t[2:].isdigit():
            j = int(t[2:])
            for x in range(n):
                for z in hi: add([-r(j, x)] + [-l for l in le_F(z, x, z)])
        elif t[:2] == 'TK':
            j = int(t[2:])
            for x in range(n):
                for z in hi: add([-r(j, x)] + [-l for l in F_le(x, z, x)])
        elif t[:2] == 'HU':
            j = int(t[2:])
            for s in range(n):
                if h[s] > j: continue
                for B in hi:
                    if L.le[s][B]: add([-l for l in F_le(s, B, s)])
        elif t == 'AB':
            for w in range(n):
                if w != bot: add([-l for l in le_F(w, bot, w)])
        elif t in ('AHP1', 'AHQ1'):
            # AH_1 restricted to y in R_1 lying above two distinct rows c, e of S (AHP1), or equal to their join c v e (AHQ1)
            rws = [q for q in range(n) if h[q] == K]
            for y in range(n):
                for c, e in itertools.combinations(rws, 2):
                    if not (L.le[c][y] and L.le[e][y]): continue
                    if t == 'AHQ1' and L.join(c, e) != y: continue
                    for z in hi: add([-v('S', c), -v('S', e), -r(1, y)] + [-l for l in le_F(z, y, z)])
        elif t in ('AHL1', 'AHN1', 'AHR1', 'AHU1', 'AHJ1'):
            # AH_1 restricted to y in R_1 that lie below a line of S (AHL1), equal a line of S (AHN1), lie below a row
            # of S (AHR1), equal the hub u = F(bot,top) (AHU1), lie below the join J of the lines of S (AHJ1)
            rws = [q for q in range(n) if h[q] == K]
            nopost = lambda y: [[-l for l in le_F(z, y, z)] for z in hi]
            for y in range(n):
                for tail in nopost(y):
                    if t == 'AHU1':
                        add([-r(1, y)] + [-f(bot, top, p) if p in J[y] else f(bot, top, p) for p in range(m)] + tail)
                    elif t == 'AHJ1':
                        add([-r(1, y)] + [-v('Jb', p) for p in J[y]] + tail)
                    else:
                        for c in rws:
                            if t == 'AHL1': add([-v('S', c), -r(1, y)] + [-v('Lm', c, p) for p in J[y]] + tail)
                            elif t == 'AHN1': add([-v('S', c), -r(1, y)] + [-v('Lm', c, p) if p in J[y] else v('Lm', c, p) for p in range(m)] + tail)
                            elif t == 'AHR1' and L.le[y][c]: add([-v('S', c), -r(1, y)] + tail)
            if t == 'AHJ1':   # Jb[p] <-> some c in S has p below lam_c (so J = join of the lines, a ring-of-sets union)
                for p in range(m):
                    ts = []
                    for c in rws:
                        tt = v('JbS', c, p); ts.append(tt)
                        add([-tt, v('S', c)]); add([-tt, v('Lm', c, p)]); add([tt, -v('S', c), -v('Lm', c, p)])
                    add([-v('Jb', p)] + ts)
                    for tt in ts: add([v('Jb', p), -tt])
        elif t[:2] == 'HA':
            d = int(t[2:])
            for y in range(n):
                if h[y] <= d:
                    for z in hi: add([-r(1, y)] + [-l for l in le_F(z, y, z)])
        elif t in ('TA', 'NA'):
            rws = [q for q in range(n) if h[q] == K]
            atoms = [x for x in range(n) if h[x] == 1]
            for x in atoms:
                cs = [c for c in rws if L.le[x][c]]
                add([-v('tr', x)] + [v('S', c) for c in cs])
                for c in cs: add([v('tr', x), -v('S', c)])
            for y in range(n):
                below = [x for x in atoms if L.le[x][y]]
                for z in hi:
                    post = [-l for l in le_F(z, y, z)]
                    if t == 'TA':
                        for x in below: add([-v('tr', x), -r(1, y)] + post)
                    else: add([-r(1, y)] + post + [v('tr', x) for x in below])
        elif t == 'XFA':
            ts = []
            for x in range(n):
                if h[x] != 1: continue
                for z in hi:
                    tt = v('xfa', x, z); ts.append(tt)
                    for p in range(m): add([-tt, -f(bot, x, p)])
                    for l in le_F(z, x, z): add([-tt, l])
            add(ts)
        elif t == 'NTK1':   # vacuity helper: some x in R_1 has a high lower cell F(x,z) <= x (TK_1 fails; replayed)
            ts = []
            for x in range(n):
                for z in hi:
                    tt = v('ntk', x, z); ts.append(tt); add([-tt, r(1, x)])
                    for l in F_le(x, z, x): add([-tt, l])
            add(ts)
        elif t[:2] == 'TO':
            add([-r(int(t[2:]), top)])
        else: raise SystemExit('unknown flag ' + t)
    # cycle part
    rows = [q for q in range(n) if h[q] == K]
    NS = L.H - (K + 1)
    def popge(bits, kk, name):   # aux var o <-> (popcount(bits) >= kk), by subsets (m small)
        o = v(*name)
        subs = list(itertools.combinations(bits, kk))
        for sub in subs: add([-l for l in sub] + [o])      # any kk-subset all true -> o
        # o -> some kk-subset all true: o -> at least kk true: for every (len-kk+1)-subset, some true
        for sub in itertools.combinations(bits, len(bits) - kk + 1): add([-o] + list(sub))
        return o
    D = lambda q, i, p: v('D', q, i, p)
    Lm = lambda q, p: v('Lm', q, p)
    X = lambda q: v('X', q)
    for q in rows:
        for p in range(m): add([D(q, 0, p)])
        land = []
        for i in range(NS + 1):
            hiq = popge([D(q, i, p) for p in range(m)], K + 2, ('hiD', q, i))
            if i < NS:
                for z in hi:
                    e = v('E', q, i, z)
                    for p in range(m): add([-e, D(q, i, p)] if p in J[z] else [-e, -D(q, i, p)])
                    add([e] + [-D(q, i, p) if p in J[z] else D(q, i, p) for p in range(m)])
                    for p in range(m):
                        add([-e, -f(q, z, p), D(q, i + 1, p)]); add([-e, f(q, z, p), -D(q, i + 1, p)])
                add([-hiq] + [v('E', q, i, z) for z in hi])
            if i >= 1:
                ld = v('land', q, i); land.append(ld)
                add([-ld, v('hiD', q, i - 1)]); add([-ld, -hiq]); add([ld, -v('hiD', q, i - 1), hiq])
                for p in range(m): add([-ld, -D(q, i, p), Lm(q, p)]); add([-ld, D(q, i, p), -Lm(q, p)])
        # X(q) -> landed, q <= lam, lam != q
        add([-X(q)] + land)
        for p in J[q]: add([-X(q), Lm(q, p)])
        add([-X(q)] + [Lm(q, p) for p in range(m) if p not in J[q]])
    def G(c, e):   # one-directional edge
        g = v('G', c, e)
        add([-g, X(c)]); add([-g, X(e)])
        for p in J[e]: add([-g, Lm(c, p)])
        nn = [v('N', c, e, p) for p in range(m)]
        for p in range(m): add([-nn[p], Lm(c, p)]); add([-nn[p], -Lm(e, p)])
        add([-g] + nn)
        return g
    Sq = lambda q: v('S', q)
    if col == 'CY':
        add([Sq(q) for q in rows])
        for c in rows:
            add([-Sq(c), X(c)])
            ts = []
            for e in rows:
                if e == c: continue
                t = v('T', c, e); ts.append(t); add([-t, Sq(e)]); add([-t, G(c, e)])
            add([-Sq(c)] + ts)
    if col == 'HT2':
        # dzp(z) <- z F(bot,.)-prefixed and (z in R_1 or z <= a(y) for some y in R_1); gap(y,z) <- some w >= z post-fixed in row y
        for z in hi:
            pre_ = [-l for l in F_le(bot, z, z)]
            add([v('dzp', z), -r(1, z)] + pre_)
            for y in range(n):
                add([v('dzp', z), -r(1, y), -v('gap', y, z)] + pre_)
                for w in hi:
                    if L.le[z][w]: add([v('gap', y, z)] + [-l for l in le_F(w, y, w)])
    meetof = lambda x, y: L.fromJ[L.J[x] & L.J[y]]
    if col in ('D2T', 'D2M', 'D2S', 'D2MS', 'D2MST'):
        rws = [q for q in range(n) if h[q] == K]
        meets = {meetof(c, e) for c in rws for e in rws if c != e}
        for y in range(n):
            for z in hi:
                for w in hi:
                    if L.le[z][w]: add([v('gap', y, z)] + [-l for l in le_F(w, y, w)])
        if col == 'D2T':
            atoms = [x for x in range(n) if h[x] == 1]
            for x in atoms:
                for c in rws:
                    if L.le[x][c]: add([v('tr', x), -v('S', c)])
            for y in range(n):
                for x in atoms:
                    if L.le[x][y]: add([v('ytr', y), -v('tr', x)])
            for z in hi:
                pre_ = [-l for l in F_le(bot, z, z)]
                for y in range(n): add([v('dzX', bot, z), -r(1, y), -v('gap', y, z), -v('ytr', y)] + pre_)
        else:
            for t0 in meets:
                for z in hi:
                    pre_ = [-l for l in F_le(bot if col == 'D2M' else t0, z, z)]
                    for y in range(n):
                        if col in ('D2M', 'D2MS', 'D2MST') and not L.le[t0][y]: continue
                        if col == 'D2MST' and not L.le[y][z]: continue
                        add([v('dzX', t0, z), -r(1, y), -v('gap', y, z)] + pre_)
    if col in ('JA2', 'JE2', 'JE1', 'FB2', 'HT2', 'D2T', 'D2M', 'D2S', 'D2MS', 'D2MST'):
        # FB2 (FlatBelow(2), calibrated mutant, refuted at 72 by s416): no internal edge join j has y in R_1 with
        # y <= j <= a(y).
        # cycle set S as in CY, and at EVERY internal edge c -> e (c, e in S, e <= lam_c, lam_e != lam_c) the join
        # j = lam_c v lam_e avoids: JA2: R_1 and ↓a(R_1) (no y in R_1 with j <= a(y), i.e. no post-fixed z >= j in a row
        # y of R_1); JE2: all of R_2 (JA2 plus the b-route: no x in R_1 with F(x, j) <= x); JE1: R_1 only.
        # The edge test is written out inside each clause (escape literals: c or e not in S, e not <= lam_c, or
        # lam_c = lam_e via eq(c,e) -> equal), so a true counterexample satisfies every clause.
        add([Sq(q) for q in rows])
        for c in rows:
            add([-Sq(c), X(c)])
            ts = []
            for e in rows:
                if e == c: continue
                t = v('T', c, e); ts.append(t); add([-t, Sq(e)]); add([-t, G(c, e)])
            add([-Sq(c)] + ts)
        for c in rows:
            for e in rows:
                if e == c: continue
                eq = v('eq', c, e)
                for p in range(m): add([-eq, -Lm(c, p), Lm(e, p)]); add([-eq, Lm(c, p), -Lm(e, p)])
                O = [v('O', c, e, p) for p in range(m)]
                for p in range(m):
                    add([-O[p], Lm(c, p), Lm(e, p)]); add([O[p], -Lm(c, p)]); add([O[p], -Lm(e, p)])
                esc = [-Sq(c), -Sq(e), eq] + [-Lm(c, p) for p in J[e]]
                for z in hi:
                    jle = [O[p] for p in range(m) if p not in J[z]]          # escape: j not <= z
                    jeq = jle + [-O[p] for p in J[z]]                        # escape: j != z
                    if col in ('JA2', 'JE2'):
                        for y in range(n): add(esc + jle + [-r(1, y)] + [-l for l in le_F(z, y, z)])
                    if col == 'FB2':   # escape y not <= j: some p in J(y) outside j
                        for y in range(n): add(esc + jle + [-O[p] for p in J[y]] + [-r(1, y)] + [-l for l in le_F(z, y, z)])
                    if col == 'JE2':
                        for x in range(n): add(esc + jeq + [-r(1, x)] + [-l for l in F_le(x, z, x)])
                    if col in ('JE1', 'JE2'):
                        add(esc + jeq + [-r(1, z)])
                    if col == 'HT2': add(esc + jle + [-v('dzp', z)])
                    if col == 'D2T': add(esc + jle + [-v('dzX', bot, z)])
                    if col in ('D2M', 'D2S', 'D2MS', 'D2MST'): add(esc + jle + [-v('dzX', meetof(c, e), z)])
    if col in ('AJ', 'AJ1', 'AJJ', 'AJA', 'CGS', 'CGS1', 'CGSA', 'EAF', 'SRF', 'CWF', 'CWA', 'CWL'):
        rws = [q for q in range(n) if h[q] == K]
        add([Sq(q) for q in rws])
        for c in rws: add([-Sq(c), X(c)])
        Tc = lambda c, e: v('Tc', c, e)
        for c in rws:
            outs = []; ins = []
            for e in rws:
                if e == c: continue
                t = Tc(c, e); outs.append(t); ins.append(Tc(e, c))
                add([-t, Sq(c)]); add([-t, Sq(e)]); add([-t, G(c, e)])
            add([-Sq(c)] + outs); add([-Sq(c)] + ins)
            for a1, a2 in itertools.combinations(outs, 2): add([-a1, -a2])
            for a1, a2 in itertools.combinations(ins, 2): add([-a1, -a2])
        # single cycle: one root, positions 0..R-1, successor of a non-root gets position + 1
        R_ = len(rws); rt = lambda q: v('rt', q); ps = lambda q, i: v('ps', q, i)
        add([rt(q) for q in rws])
        for a1, a2 in itertools.combinations(rws, 2): add([-rt(a1), -rt(a2)])
        for q in rws:
            add([-rt(q), Sq(q)]); add([-rt(q), ps(q, 0)]); add([rt(q), -ps(q, 0)])
            add([-Sq(q)] + [ps(q, i) for i in range(R_)])
            for i in range(R_): add([-ps(q, i), Sq(q)])
            for i1, i2 in itertools.combinations(range(R_), 2): add([-ps(q, i1), -ps(q, i2)])
        for c in rws:
            for e in rws:
                if e == c: continue
                for i in range(R_):
                    if i + 1 < R_: add([-Tc(c, e), rt(e), -ps(c, i), ps(e, i + 1)])
                    else: add([-Tc(c, e), rt(e), -ps(c, i)])
        sb = lambda p: v('sb', p)
        for p in range(m):
            sup = []
            for c in rws:
                for e in rws:
                    if e != c and p in J[c] and p in J[e]:
                        sup.append(Tc(c, e)); add([-Tc(c, e), sb(p)])
            add([-sb(p)] + sup)
        if col in ('AJJ', 'CGS', 'CGS1', 'CGSA', 'EAF', 'SRF', 'CWF', 'CWA', 'CWL'):
            for p in range(m):
                ts = []
                for c in rws:
                    tt = v('JbS', c, p); ts.append(tt)
                    add([-tt, Sq(c)]); add([-tt, Lm(c, p)]); add([tt, -Sq(c), -Lm(c, p)])
                add([-v('Jb', p)] + ts)
                for tt in ts: add([v('Jb', p), -tt])
            vec = lambda p: v('Jb', p)
        else: vec = sb
        if col in ('CGS', 'CGS1'):
            # CycleGfpStage negated: no y in R_2 (CGS) / R_1 (CGS1) has J_C <= a(y), i.e. for every y and every w:
            # not r_j(y)  or  J_C not <= w  or  not (w <= F(y, w))   (J_C <= a(y) iff some w >= J_C is post-fixed in row y)
            jj = 2 if col == 'CGS' else 1
            for y in range(n):
                for w in range(n):
                    if h[w] <= K + 1: continue          # J_C has two distinct lines (height >= K + 2), so w is high
                    add([-r(jj, y)] + [v('Jb', p) for p in range(m) if p not in J[w]] + [-l for l in le_F(w, y, w)])
        if col in ('CWF', 'CWA', 'CWL'):
            his = [w for w in range(n) if h[w] > K + 1]
            wit = lambda z: v('wit', z)
            for z in range(n):
                for w in his:
                    mis = [v('Jb', p) for p in range(m) if p not in J[w]]
                    add([wit(z)] + mis + [-l for l in le_F(w, z, w)])
                    for w2 in range(n):
                        if w2 == bot: continue
                        add([wit(z)] + mis + [-l for l in le_F(w2, z, w2)] + [-l for l in le_F(w, w2, w)])
            for z in range(n):
                for c in rws:
                    cv = v('cov', z, c)
                    for w1 in range(n):
                        if L.le[c][w1]: add([cv] + [-l for l in le_F(w1, z, w1)])
                    if col == 'CWL':
                        cl = v('covL', z, c)
                        for w1 in range(n): add([cl] + [Lm(c, p) for p in range(m) if p not in J[w1]] + [-l for l in le_F(w1, z, w1)])
                        add([-r(1, z), -Sq(c), -r(1, c), -cl, -wit(z)])
                    else: add([-r(1, z), -Sq(c), -cv, -wit(z)] + ([-r(1, c)] if col == 'CWF' else []))
        if col == 'EAF':
            mf = lambda x, y: L.fromJ[L.J[x] & L.J[y]]
            alts = []
            for c in rws:
                for e in rws:
                    if e == c: continue
                    ax = v('eaf', c, e); alts.append(ax); add([-ax, Tc(c, e)]); add([-ax, -r(1, mf(c, e))])
            add(alts)
        if col == 'SRF':
            for c in rws: add([-Sq(c), -r(1, c)])
        if col == 'CGSA':
            # CycleGfpARoute negated: no flat z with J_C <= a(z) (as CGS1), and no flat z, w2 post-fixed in row z
            # (w2 <= a(z)), w >= J_C post-fixed in row w2  (J_C <= a(a(z)) iff such w2, w exist)
            for y in range(n):
                for w in range(n):
                    if h[w] <= K + 1: continue
                    add([-r(1, y)] + [v('Jb', p) for p in range(m) if p not in J[w]] + [-l for l in le_F(w, y, w)])
            for z in range(n):
                for w2 in range(n):
                    if w2 == bot: continue
                    for w in range(n):
                        if h[w] <= K + 1: continue
                        add([-r(1, z)] + [-l for l in le_F(w2, z, w2)] + [v('Jb', p) for p in range(m) if p not in J[w]]
                            + [-l for l in le_F(w, w2, w)])
        for x in (range(n) if col not in ('CGS', 'CGS1', 'CGSA', 'EAF', 'SRF', 'CWF', 'CWA', 'CWL') else []):
            mism = [-vec(p) for p in J[x]] + [vec(p) for p in range(m) if p not in J[x]]
            if col in ('AJ', 'AJJ'): add([-r(2, x)] + mism)
            if col == 'AJ1': add([-r(1, x)] + mism)
            if col == 'AJA':
                add([-r(1, x)] + mism)
                for y in range(n):
                    for z in range(n):
                        if L.le[x][z]: add([-r(1, y)] + mism + [-l for l in le_F(z, y, z)])
    if col in ('JAA', 'JAC'):
        # JAC: as JAA but the S-successor choice T is a permutation of S (exactly one chosen successor and one chosen
        # predecessor per row of S) and the selected edge is a chosen one, so it lies on a cycle of S's edge graph.
        # JAA (ARoute-for-all-edges, negated): a cycle set S and ONE selected internal edge c -> e of S (sel -> c, e in S
        # and G(c, e), the real edge) whose join j = lam_c v lam_e is below no a(y), y in R_1 (no high z >= j with
        # z <= F(y, z)) and is not in R_1.  SAT = some cycle set has an internal edge whose join escapes R_1 and ↓a(R_1).
        add([Sq(q) for q in rows])
        for c in rows:
            add([-Sq(c), X(c)])
            ts = []
            for e in rows:
                if e == c: continue
                t = v('T', c, e); ts.append(t); add([-t, Sq(e)]); add([-t, G(c, e)])
            add([-Sq(c)] + ts)
        if col == 'JAC':
            for c in rows:
                outs = [v('T', c, e) for e in rows if e != c]; ins = [v('T', e, c) for e in rows if e != c]
                add([-Sq(c)] + ins)
                for i1 in range(len(outs)):
                    for i2 in range(i1 + 1, len(outs)):
                        add([-outs[i1], -outs[i2]]); add([-ins[i1], -ins[i2]])
        sels = []
        for c in rows:
            for e in rows:
                if e == c: continue
                sl = v('sel', c, e); sels.append(sl)
                add([-sl, Sq(c)]); add([-sl, Sq(e)]); add([-sl, G(c, e)])
                if col == 'JAC': add([-sl, v('T', c, e)])
                O = [v('O', c, e, p) for p in range(m)]
                for p in range(m):
                    add([-O[p], Lm(c, p), Lm(e, p)]); add([O[p], -Lm(c, p)]); add([O[p], -Lm(e, p)])
                for z in hi:
                    jle = [O[p] for p in range(m) if p not in J[z]]
                    jeq = jle + [-O[p] for p in J[z]]
                    for y in range(n): add([-sl] + jle + [-r(1, y)] + [-l for l in le_F(z, y, z)])
                    add([-sl] + jeq + [-r(1, z)])
        add(sels)
    elif col == 'ED':
        ts = []
        for c in rows:
            for e in rows:
                if e != c: ts.append(G(c, e))
        add(ts)
    elif col == 'PA2':
        ts = []
        for c0, c1, c2 in itertools.permutations(rows, 3):
            t = v('P3', c0, c1, c2); add([-t, G(c0, c1)]); add([-t, G(c1, c2)]); ts.append(t)
        add(ts)
    elif col in ('AJ', 'AJ1', 'AJJ', 'AJA', 'CGS', 'CGS1', 'CGSA', 'EAF', 'SRF', 'CWF', 'CWA', 'CWL'): pass
    elif col in ('vac', 'CY', 'JAA', 'JAC', 'JA2', 'JE2', 'JE1', 'FB2', 'HT2', 'D2T', 'D2M', 'D2S', 'D2MS', 'D2MST'): pass
    else: raise SystemExit('unknown col ' + col)
    assum = [Sq(q) for q in cube] + [-Sq(q) for q in neg]
    return pool, cls, assum, rows, notes

def brute(L, F):
    n, le, h = L.n, L.le, L.h
    for x in range(n):
        for y in range(n):
            for x2 in L.up[x]: assert le[F[x][y]][F[x2][y]]
            for y2 in L.up[y]: assert le[F[x][y]][F[x][y2]]
    def a(x):
        z = L.top
        while F[x][z] != z: z = F[x][z]
        return z
    def b(y):
        z = L.bot
        while F[z][y] != z: z = F[z][y]
        return z
    A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
    R = [{L.bot}]
    for _ in range(K + 1):
        D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
        R.append({w for w in range(n) if any(le[w][g] for g in gen)})
    lam = {}
    for q in range(n):
        if h[q] != K: continue
        d = L.top; seen = 0
        while h[d] > K + 1 and seen <= L.H:
            d2 = F[q][d]
            if d2 == d: break
            d = d2; seen += 1
        if h[d] <= K + 1 and le[q][d] and d != q: lam[q] = d
    return A, B, R, lam

def main():
    path, col, flags = sys.argv[1], sys.argv[2], sys.argv[3]
    out = sys.argv[4] if len(sys.argv) > 4 else None
    d, sets = load(path); L = Lat(sets)
    fix = json.load(open(os.environ['FIX']))['F'] if os.environ.get('FIX') else None
    if fix is not None: assert json.load(open(os.environ['FIX']))['sets'] == sets
    rows_all = [q for q in range(L.n) if L.h[q] == K]
    cube = [int(t) for t in os.environ.get('CUBE', '').split(',') if t]
    neg = [int(t) for t in os.environ.get('NEG', '').split(',') if t]
    if os.environ.get('LEAST'):
        q0 = int(os.environ['LEAST']); cube = [q0]; neg = [x for x in rows_all if x < q0]
    t0 = time.time()
    pool, cls, assum, rows, notes = build(L, col, flags, fix, cube, neg)
    sem = {'CWL': 'SAT = a simple cycle with NO flat z having lam_c <= a(z) for a flat row c of C and J_C <= a(z) or a(a(z))', 'CWF': 'SAT = a simple cycle with NO flat z having a(z) >= a flat row of C and J_C <= a(z) or a(a(z))', 'CWA': 'SAT = a simple cycle with NO flat z having a(z) >= a row of C and J_C <= a(z) or a(a(z))', 'EAF': 'SAT = a simple directed cycle with an edge whose meet atom is NOT in R_1 (EAF fails)', 'SRF': 'SAT = a simple directed cycle with NO row in R_1 (SRF fails)', 'CGSA': 'SAT = a simple directed cycle C with NO y in R_1 u down a(R_1) having J_C <= a(y) (CycleGfpARoute(2) fails)', 'CGS': 'SAT = a simple directed cycle C with NO y in R_2 having J_C <= a(y) (CycleGfpStage(2) fails)', 'CGS1': 'SAT = a simple directed cycle C with NO flat y (R_1) having J_C <= a(y) (mutant CycleGfpFlat)', 'AJ': 'SAT = a simple directed cycle whose meet-atom join s_C is NOT in R_2 (AtomJoinStage fails)', 'AJ1': 'SAT = a simple directed cycle whose s_C is NOT flat (mutant AtomJoinFlat holds-fails)', 'AJJ': 'SAT = a simple directed cycle whose line join J_C is NOT in R_2 (mutant)', 'AJA': 'SAT = a simple directed cycle whose s_C is neither flat nor below a(y) for a flat y',
           'JA2': 'SAT = a cycle set S in which NO internal edge join lies in R_1 or below a(y), y in R_1 (ARoute(2) fails)',
           'JE2': 'SAT = a cycle set S in which NO internal edge join lies in R_2 (EdgeJoinStage_2(2) fails)',
           'JAC': 'SAT = a cycle set S with an internal edge ON A CYCLE of S whose join is in neither R_1 nor below a(y), y in R_1',
           'JAA': 'SAT = a cycle set S with an internal edge whose join is in neither R_1 nor below a(y), y in R_1 (ARoute-for-all fails)',
           'FB2': 'SAT = a cycle set S in which NO internal edge join j has a y in R_1 with y <= j <= a(y) (FlatBelow(2) fails)',
           'JE1': 'SAT = a cycle set S in which NO internal edge join lies in R_1 (mutant JE1)', 'CY': 'SAT = a cycle set S (nonempty, S within X, every member has an out-edge into S) exists under the flags',
           'D2T': 'SAT = D2 with the witness above a trace atom fails at every internal edge', 'D2M': 'SAT = D2 with the witness above m = p meet c fails at every internal edge', 'D2S': 'SAT = D2 with the hinge top over m = p meet c fails at every internal edge', 'D2MS': 'SAT = D2 with witness above m and hinge top over m fails at every internal edge', 'D2MST': 'SAT = no internal edge has a flat y with m <= y <= T_m <= a(y)',
           'HT2': 'SAT = a cycle set S in which NO internal edge has its hinge top (least F(bot,.)-prefixed z >= j) in R_1 or below a(y), y in R_1 (D2 fails)',
           'vac': 'SAT = the flags alone have a model', 'ED': 'SAT = the flags with one edge between rows of X',
           'PA2': 'SAT = the flags with a path c0->c1->c2 of distinct rows of X'}[col]
    print(f'bk417 K={K} {path} n={L.n} H={L.H} JI={len(L.ji)} rows={rows} col={col} flags={flags} cube={cube} neg={neg} FIX={bool(fix)}', flush=True)
    print('  ' + sem, *notes, flush=True)
    print(f'  vars={len(pool)} clauses={len(cls)} build {time.time()-t0:.1f}s', flush=True)
    s = Cadical153(bootstrap_with=cls)
    res = s.solve(assumptions=assum)
    dt = time.time() - t0
    print(f'RESULT {col} {flags} cube={cube} neg={neg}: {"SAT" if res else "UNSAT"} {dt:.1f}s', flush=True)
    if res:
        mdl = set(l for l in s.get_model() if l > 0)
        F = [[L.fromJ[frozenset(p for p in range(len(L.ji)) if pool[('f', x, y, p)] in mdl)] for y in range(L.n)] for x in range(L.n)]
        A, B, R, lam = brute(L, F)
        Sset = [q for q in rows if pool.get(('S', q)) in mdl] if col in ('CY', 'JA2', 'JE2', 'JE1', 'FB2', 'JAA', 'JAC', 'HT2', 'D2T', 'D2M', 'D2S', 'D2MS', 'D2MST', 'AJ', 'AJ1', 'AJJ', 'AJA', 'CGS', 'CGS1', 'CGSA', 'EAF', 'SRF', 'CWF', 'CWA', 'CWL') else []
        if col in ('AJ', 'AJ1', 'AJJ', 'AJA', 'CGS', 'CGS1', 'CGSA', 'EAF', 'SRF', 'CWF', 'CWA', 'CWL'):
            sig = {c: e for c in rows for e in rows if e != c and pool.get(('Tc', c, e)) in mdl}
            Sset = sorted(sig)
            print('  cycle successor map:', sig)
            out_extra = {'sigma': sig}
        else: out_extra = {}
        # replay cycle
        if col in ('CY', 'JA2', 'JE2', 'JE1', 'FB2', 'JAA', 'JAC', 'HT2', 'D2T', 'D2M', 'D2S', 'D2MS', 'D2MST', 'AJ', 'AJ1', 'AJJ', 'AJA', 'CGS', 'CGS1', 'CGSA', 'EAF', 'SRF', 'CWF', 'CWA', 'CWL'):
            for c in Sset:
                assert c in lam
                assert any(e in Sset and e != c and L.le[e][lam[c]] and e in lam and lam[e] != lam[c] for e in Sset), c
        print('  replay: monotone ok; lam =', {q: lam[q] for q in sorted(lam)}, 'S =', Sset)
        if col in ('JAA', 'JAC'):
            bad = [(c, e) for c in Sset for e in Sset if e != c and L.le[e][lam[c]] and lam[e] != lam[c]
                   and not (L.join(lam[c], lam[e]) in R[1] or any(L.le[L.join(lam[c], lam[e])][A[y]] for y in R[1]))]
            assert bad, 'no escaping edge'
            print('  replay: internal edges whose join escapes R_1 and ↓a(R_1):', bad)
        if col in ('JA2', 'JE2', 'JE1', 'FB2'):
            for c in Sset:
                for e in Sset:
                    if e != c and L.le[e][lam[c]] and lam[e] != lam[c]:
                        jj = L.join(lam[c], lam[e])
                        inA = jj in R[1] or any(L.le[jj][A[y]] for y in R[1])
                        inFB = any(L.le[y][jj] and L.le[jj][A[y]] for y in R[1])
                        assert {'FB2': not inFB, 'JA2': not inA, 'JE2': jj not in R[2], 'JE1': jj not in R[1]}[col], (c, e, jj)
            print('  replay: every internal edge join avoids the stage (', col, ')')
        if col in ('AJ', 'AJ1', 'AJJ', 'AJA', 'CGS', 'CGS1', 'CGSA', 'EAF', 'SRF', 'CWF', 'CWA', 'CWL'):
            sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief420/probes')
            from vrf420 import check as vchk
            rr = vchk({'sets': sets, 'F': F, 'S': Sset, 'sigma': {str(a): b for a, b in sig.items()}, 'k': K})
            Jc = L.bot
            for c in Sset: Jc = L.join(Jc, lam[c])
            cgs_w = {jx: [y for y in R[jx] if L.le[Jc][A[y]]] for jx in (1, 2)}
            print('  CGS replay: J_C =', Jc, 'h', L.h[Jc], ' witnesses in R_1:', cgs_w[1], ' in R_2:', cgs_w[2])
            claim = {'AJ': not rr['s_in_R2'], 'AJ1': not rr['s_in_R1'], 'AJJ': not rr['J_in_R2'],
                     'AJA': not rr['s_in_R1'] and not rr['s_aroute'], 'CGS': not cgs_w[2], 'CGS1': not cgs_w[1],
                     'CGSA': not cgs_w[1] and not any(L.le[Jc][A[A[z]]] for z in R[1]),
                     'EAF': any(L.fromJ[L.J[c] & L.J[e]] not in R[1] for c, e in sig.items()), 'SRF': not any(c in R[1] for c in Sset),
                     'CWF': not any(L.le[c][A[z]] and c in R[1] for z in R[1] if L.le[Jc][A[z]] or L.le[Jc][A[A[z]]] for c in Sset),
                     'CWA': not any(L.le[c][A[z]] for z in R[1] if L.le[Jc][A[z]] or L.le[Jc][A[A[z]]] for c in Sset),
                     'CWL': not any(L.le[lam[c]][A[z]] and c in R[1] for z in R[1] if L.le[Jc][A[z]] or L.le[Jc][A[A[z]]] for c in Sset)}[col]
            hu_ok = all((rr['HU1'] if t == 'HU1' else rr['HU0'] if t == 'HU0' else True) for t in flags.split('+') if t)
            print('  vrf420 replay:', rr)
            print('  vrf420 verdict:', 'ok' if (claim and hu_ok and rr['edges_ok'] and rr['single_cycle']) else 'REPLAY FAIL')
        print('  R1 =', sorted(R[1]), ' maxh R2 =', max(L.h[z] for z in R[2]), f' maxh R{K+1} =', max(L.h[z] for z in R[K + 1]), ' a(bot) =', A[L.bot], ' top in R2:', L.top in R[2])
        if out:
            json.dump(dict({'sets': sets, 'k': K, 'F': F, 'S': Sset, 'col': col, 'flags': flags, 'lattice': path}, **{kk: {str(a): b for a, b in vv.items()} for kk, vv in out_extra.items()}), open(out, 'w'))
            print('  model ->', out)

if __name__ == '__main__':
    main()
