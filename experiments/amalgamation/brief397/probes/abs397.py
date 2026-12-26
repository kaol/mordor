"""brief397 abs397.py: abstract-lattice search for WinOutQ(2) on the 6-cycle triangle (brief run 57, question 1).

Searches ALL lattices with exactly N elements (free order, free joins, longest-chain heights <= HMAX) and a map F given
on the first arguments X = {bot, t1, t2, t3, the six rows} (any monotone F on X extends to a monotone F on all of L by
F(x,y) = join{F(x',y) : x' in X, x' <= x}; the extension does not change anything the statement reads).

Named elements (fixed indices): 0 bot, 1 top, 2 t1, 3 t2, 4 t3, rows 5 j31, 6 a, 7 j12, 8 b, 9 j23, 10 c; the rest free.
Six-cycle j31 -> a -> j12 -> b -> j23 -> c -> j31; t1 <= j31, a, j12; t2 <= j12, b, j23; t3 <= j23, c, j31; atoms of
height 1, rows of height 2, t_i <= u = F(bot, top).  Lines lam_q are pointers: either the TRUE landing (first point of
height <= 3 on the descent (F q)^i top; group 'land') or an abstract point of height 3 above q with the closure axiom
A <= F(q,A) v lam_q => A <= lam_q (group 'clos'), or nothing but height 3 above q (neither).
Edges: e <= lam_c, lam_e != lam_c on the six cycle edges; min1: no other S-row e has e <= lam_c with lam_e != lam_c.
J = join of the six lines (pointer, exact), Q = least F_t1-prefixed bound of lam_j31 v lam_a v lam_j12 (pointer, exact).

Hypothesis groups (assumption literals; core = minimal set needed for UNSAT at this N):
  mono1 : F monotone in the first argument on X            land / clos : how the lines are tied to F
  min1  : min1 clauses                                     Jne  : J != top
  u     : t_i <= F(bot, top)
  out1  : t1's outputs at every F_t1-prefixed T >= lam_a v lam_j12: j12 <= F(t1,T) v t1    (variants: out1J, out1Q, out1D)
  out2  : t2's output at J: J F_t2-prefixed => j23 <= F(t2,J) v t2
Negated conclusion (always): Q != top and a <= F(t1,Q) v t1   (HeadGapQ fails at t1)   [mode 'hgq']
  or HeadGap form: J F_t1-prefixed and a <= F(t1,J) v t1                                [mode 'hg']
  or 'hyp': no conclusion (hypothesis-model column).
SAT = a counterexample to the statement made of the active groups (model printed, dumped as JSON, then replayed by
vrf_abs397.py); UNSAT = the statement holds on every N-element lattice of height <= HMAX.
usage: abs397.py N HMAX mode groups(comma) [core] [solver]
"""
import sys, json, time, itertools
from pysat.formula import IDPool
from pysat.solvers import Solver

N = int(sys.argv[1]); HMAX = int(sys.argv[2]); MODE = sys.argv[3]
GROUPS = set(sys.argv[4].split(',')) if len(sys.argv) > 4 and sys.argv[4] else set()
CORE = len(sys.argv) > 5 and sys.argv[5] == 'core'
SOLVER = sys.argv[6] if len(sys.argv) > 6 else 'cadical153'
EXTRA = {}
for a in sys.argv[7:]:
    k, v = a.split('='); EXTRA[k] = v

BOT, TOP, T1, T2, T3 = 0, 1, 2, 3, 4
J31, A, J12, B, J23, C = 5, 6, 7, 8, 9, 10
ROWS = [J31, A, J12, B, J23, C]
SUCC = {J31: A, A: J12, J12: B, B: J23, J23: C, C: J31}
ATOMS = [T1, T2, T3]
ABOVE = {T1: [J31, A, J12], T2: [J12, B, J23], T3: [J23, C, J31]}
X = [BOT, T1, T2, T3] + ROWS
XI = {x: i for i, x in enumerate(X)}
NAMED = 11
assert N > NAMED
E = range(N)
M = HMAX - 3

pool = IDPool()
v = lambda *a: pool.id(a)
cls = []
def add(c): cls.append(c)
sel = {}
def S(g):
    if g not in sel: sel[g] = v('SEL', g)
    return sel[g]
def gadd(g, c):
    if g in GROUPS or g in ('always',):
        add(c + ([-S(g)] if g != 'always' else []))

le = lambda x, y: v('le', x, y)
# ---- partial order
for x in E:
    add([le(x, x)]); add([le(BOT, x)]); add([le(x, TOP)])
    for y in E:
        if x != y: add([-le(x, y), -le(y, x)])
        for z in E:
            if len({x, y, z}) == 3: add([-le(x, y), -le(y, z), le(x, z)])
# ---- joins (one-hot)
def jn(x, y, z):
    if x == y: return None
    if x > y: x, y = y, x
    return v('jn', x, y, z)
for x in E:
    for y in E:
        if x < y:
            add([jn(x, y, z) for z in E])
            for z in E:
                for z2 in E:
                    if z < z2: add([-jn(x, y, z), -jn(x, y, z2)])
                add([-jn(x, y, z), le(x, z)]); add([-jn(x, y, z), le(y, z)])
                for m in E:
                    add([-jn(x, y, z), -le(x, m), -le(y, m), le(z, m)])
def LEJ(e, z, t):
    """literal for e <= z v t"""
    key = ('LEJ', e, z, t)
    if key in pool.obj2id: return pool.id(key)
    l = pool.id(key)
    if z == t:
        add([-l, le(e, z)]); add([l, -le(e, z)])
    else:
        for m in E:
            add([-jn(z, t, m), -l, le(e, m)]); add([-jn(z, t, m), l, -le(e, m)])
    return l
# ---- heights: G(x,i) <=> h(x) >= i (longest chain), i = 1..HMAX
G = lambda x, i: v('G', x, i)
for x in E:
    for i in range(2, HMAX + 1): add([-G(x, i), G(x, i - 1)])
    if x == BOT: add([-G(x, 1)])
    else: add([G(x, 1)])
    for y in E:
        if x == y: continue
        for i in range(1, HMAX):
            add([-le(x, y), -G(x, i), G(y, i + 1)])
        add([-le(x, y), -G(x, HMAX)])
    for i in range(2, HMAX + 1):
        ws = []
        for y in E:
            if y == x: continue
            w = v('Gw', x, y, i); ws.append(w)
            add([-w, le(y, x)]); add([-w, G(y, i - 1)])
        add([-G(x, i)] + ws)
def hEq(x, i):
    return [G(x, i)] + ([-G(x, i + 1)] if i + 1 <= HMAX else [])
for t in ATOMS:
    for l in hEq(t, 1): add([l])
for r in ROWS:
    for l in hEq(r, 2): add([l])
# symmetry breaking among free elements: a height-sorted linear extension
for x in range(NAMED, N):
    for y in range(x + 1, N):
        add([-le(y, x)])
        for i in range(1, HMAX + 1): add([-G(x, i), G(y, i)])
# ---- frame order facts
for t in ATOMS:
    for r in ABOVE[t]: add([le(t, r)])
# ---- F on X: one-hot f(i,y,z), P(i,y,w) <=> w <= F(X_i, y)
f = lambda i, y, z: v('f', i, y, z)
P = lambda i, y, w: v('P', i, y, w)
for i in range(len(X)):
    for y in E:
        add([f(i, y, z) for z in E])
        for z in E:
            for z2 in E:
                if z < z2: add([-f(i, y, z), -f(i, y, z2)])
            for w in E:
                add([-f(i, y, z), -P(i, y, w), le(w, z)]); add([-f(i, y, z), P(i, y, w), -le(w, z)])
        for y2 in E:
            if y2 != y:
                for z in E: add([-le(y, y2), -f(i, y, z), P(i, y2, z)])
for i in range(len(X)):
    for j in range(len(X)):
        if i != j:
            for y in E:
                for z in E: gadd('mono1', [-le(X[i], X[j]), -f(i, y, z), P(j, y, z)])
for t in ATOMS: gadd('u', [P(XI[BOT], TOP, t)])
for Bb in E: gadd('hu0', [-G(Bb, 4), -f(XI[BOT], Bb, BOT)])     # HU_0: F(bot,B) != bot at every column of height >= 4
PF = lambda t, T: v('PF', t, T)          # F(t,T) <= T
for t in (T1, T2, T3):
    for T in E:
        for z in E:
            add([-f(XI[t], T, z), -PF(t, T), le(z, T)]); add([-f(XI[t], T, z), PF(t, T), -le(z, T)])
# ---- lines
lam = lambda q, z: v('lam', q, z)
for q in ROWS:
    add([lam(q, z) for z in E])
    for z in E:
        for z2 in E:
            if z < z2: add([-lam(q, z), -lam(q, z2)])
        add([-lam(q, z), le(q, z)])
        for l in hEq(z, 3): add([-lam(q, z), l])
    add([-lam(q, q)])
    iq = XI[q]
    if 'land' in GROUPS:     # true landing: first point of height <= 3 on the descent (F q)^s top
        dp = lambda s, z: v('dp', q, s, z)
        low = lambda s: v('low', q, s)
        for s in range(M + 1):
            add([dp(s, z) for z in E])
            for z in E:
                for z2 in E:
                    if z < z2: add([-dp(s, z), -dp(s, z2)])
                add([-dp(s, z), -low(s), -G(z, 4)]); add([-dp(s, z), low(s), G(z, 4)])
        gadd('land', [dp(0, TOP)])
        for s in range(M):
            for y in E:
                for z in E: add([-dp(s, y), -f(iq, y, z), dp(s + 1, z)])
        gadd('land', [low(M)])
        for s in range(M + 1):
            for z in E:
                gadd('land', [-dp(s, z), -low(s)] + ([low(s - 1)] if s > 0 else []) + [lam(q, z)])
    if 'clos' in GROUPS:     # closure axiom for the row's own F(q,.)
        for Aa in E:
            for z in E:
                for w in E:
                    for m in E:
                        if w == z: jl = [] if m == z else None
                        else: jl = [-jn(w, z, m)]
                        if jl is None: continue
                        gadd('clos', [-lam(q, z), -f(iq, Aa, w)] + jl + [-le(Aa, m), le(Aa, z)])
lle = lambda q, m: v('lle', q, m)        # lam_q <= m
for q in ROWS:
    for z in E:
        for m in E:
            add([-lam(q, z), -lle(q, m), le(z, m)]); add([-lam(q, z), lle(q, m), -le(z, m)])
# edges and min1
for c in ROWS:
    e = SUCC[c]
    for z in E:
        add([-lam(c, z), le(e, z)]); add([-lam(c, z), -lam(e, z)])
    for e2 in ROWS:
        if e2 in (c, e): continue
        # not (e2 <= lam_c and lam_e2 != lam_c)
        for z in E:
            gadd('min1', [-lam(c, z), -le(e2, z), lam(e2, z)])
# J and Q
ub = lambda m: v('ub', m)
ub1 = lambda m: v('ub1', m)
ub2 = lambda m: v('ub2', m)
for m in E:
    [add([-ub(m), lle(q, m)]) for q in ROWS]; add([ub(m)] + [-lle(q, m) for q in ROWS])
    R1 = ABOVE[T1]
    [add([-ub1(m), lle(q, m)]) for q in R1]; add([ub1(m)] + [-lle(q, m) for q in R1])
    [add([-ub2(m), lle(q, m)]) for q in (A, J12)]; add([ub2(m)] + [-lle(q, m) for q in (A, J12)])
Jp = lambda x: v('Jp', x)
Qp = lambda x: v('Qp', x)
add([Jp(x) for x in E]); add([Qp(x) for x in E])
for x in E:
    for x2 in E:
        if x < x2: add([-Jp(x), -Jp(x2)]); add([-Qp(x), -Qp(x2)])
    add([-Jp(x), ub(x)]); add([-Qp(x), ub1(x)]); add([-Qp(x), PF(T1, x)])
    for m in E:
        add([-Jp(x), -ub(m), le(x, m)])
        add([-Qp(x), -ub1(m), -PF(T1, m), le(x, m)])
gadd('Jne', [-Jp(TOP)])
# t1 outputs
for T in E:
    for z in E:
        gadd('out1', [-ub2(T), -PF(T1, T), -f(XI[T1], T, z), LEJ(J12, z, T1)])
        gadd('out1J', [-Jp(T), -PF(T1, T), -f(XI[T1], T, z), LEJ(J12, z, T1)])
        gadd('out1Q', [-Qp(T), -f(XI[T1], T, z), LEJ(J12, z, T1)])
# t2 output at J
for x in E:
    for z in E:
        gadd('out2', [-Jp(x), -PF(T2, x), -f(XI[T2], x, z), LEJ(J23, z, T2)])
# generic per-edge groups (brief397): region HT 'rht_<edge>', outputs at every prefixed T 'oall_<edge>', output at J 'oJ_<edge>'
EDGES = {'head1': (J31, A, T1), 'car1': (A, J12, T1), 'head2': (J12, B, T2), 'car2': (B, J23, T2),
         'head3': (J23, C, T3), 'car3': (C, J31, T3)}
for nm, (c, e, t) in EDGES.items():
    it = XI[t]
    ube = lambda m, c=c, e=e: v('ube', c, e, m)
    for m in E:
        add([-ube(m), lle(c, m)]); add([-ube(m), lle(e, m)]); add([ube(m), -lle(c, m), -lle(e, m)])
    if ('rht_' + nm) in GROUPS:
        Up = lambda x, nm=nm: v('Up', nm, x)
        add([Up(x) for x in E])
        for x in E:
            for x2 in E:
                if x < x2: add([-Up(x), -Up(x2)])
            add([-Up(x), ube(x)]); add([-Up(x), PF(t, x)])
            for m2 in E: add([-Up(x), -ube(m2), -PF(t, m2), le(x, m2)])
        for Bb in E:
            for x in E:
                for z in E:
                    gadd('rht_' + nm, [-G(Bb, 4), -lle(c, Bb), -Up(x), -le(Bb, x), -f(it, Bb, z), -le(z, t)])
    for T in E:
        for z in E:
            gadd('oall_' + nm, [-ube(T), -PF(t, T), -f(it, T, z), LEJ(e, z, t)])
            gadd('oJ_' + nm, [-Jp(T), -PF(t, T), -f(it, T, z), LEJ(e, z, t)])
# brief397: the next atom's output at Q = Q_t1 (unconditional), QJ as an assumption, J F_t2-prefixed
for x in E:
    for z in E: gadd('oQ2', [-Qp(x), -f(XI[T2], x, z), LEJ(J23, z, T2)])
    if x != TOP: gadd('qjas', [-Qp(x), Jp(x)])
    gadd('j2pref', [-Jp(x), PF(T2, x)])
# negated conclusion
if MODE == 'hgq':
    add([-Qp(TOP)])
    for x in E:
        for z in E: add([-Qp(x), -f(XI[T1], x, z), LEJ(A, z, T1)])
elif MODE == 'hg':
    for x in E:
        add([-Jp(x), PF(T1, x)])
        for z in E: add([-Jp(x), -f(XI[T1], x, z), LEJ(A, z, T1)])
elif MODE == 'hyp':
    pass
elif MODE in ('hgq_any', 'hgq_every'):     # HeadGapQ fails at SOME (resp. EVERY) edge atom, at its own head
    hs = []
    for (c, e, t), nm in ((EDGES['head1'], 1), (EDGES['head2'], 2), (EDGES['head3'], 3)):
        R = ABOVE[t]
        ubt = lambda m, R=R, t=t: v('ubt', t, m)
        for m in E:
            [add([-ubt(m), lle(q, m)]) for q in R]; add([ubt(m)] + [-lle(q, m) for q in R])
        Qt = lambda x, t=t: v('Qt', t, x)
        add([Qt(x) for x in E])
        for x in E:
            for x2 in E:
                if x < x2: add([-Qt(x), -Qt(x2)])
            add([-Qt(x), ubt(x)]); add([-Qt(x), PF(t, x)])
            for m in E: add([-Qt(x), -ubt(m), -PF(t, m), le(x, m)])
        g = v('hgany', t); hs.append(g)
        add([-g, -Qt(TOP)])
        for x in E:
            for z in E: add([-g, -Qt(x), -f(XI[t], x, z), LEJ(e, z, t)])
    if MODE == 'hgq_every':
        for g in hs: add([g])
    else: add(hs)
elif MODE in ('snq', 'sqjp', 'snq1'):   # SomeNextOutQ / SomeQJP fail at EVERY edge atom (snq1: at t1 only = NextOutQ(t1) mutant)
    NEXT = {T1: (T2, 'car2'), T2: (T3, 'car3'), T3: (T1, 'car1')}
    for t in ((T1,) if MODE == 'snq1' else ATOMS):
        R = ABOVE[t]
        ubt = lambda m, t=t: v('ubt', t, m)
        for m in E:
            [add([-ubt(m), lle(q, m)]) for q in R]; add([ubt(m)] + [-lle(q, m) for q in R])
        Qt = lambda x, t=t: v('Qt', t, x)
        add([Qt(x) for x in E])
        for x in E:
            for x2 in E:
                if x < x2: add([-Qt(x), -Qt(x2)])
            add([-Qt(x), ubt(x)]); add([-Qt(x), PF(t, x)])
            for m in E: add([-Qt(x), -ubt(m), -PF(t, m), le(x, m)])
        add([-Qt(TOP)])
        t2, nm2 = NEXT[t]; (c2, e2, _) = EDGES[nm2]
        for x in E:
            if MODE in ('snq', 'snq1'):      # not (e2 <= F(t2, Q_t) v t2)
                for z in E: add([-Qt(x), -f(XI[t2], x, z), -LEJ(e2, z, t2)])
            else:                            # not (Q_t = J and F(t2, J) <= J)
                add([-Qt(x), -Jp(x), -PF(t2, x)])
elif MODE in ('low12', 'low23', 'low31', 'low_1', 'low_2', 'low_3'):   # PairHigh test: the named atoms are all LOW
    PAIR = {'low12': (T1, T2), 'low23': (T2, T3), 'low31': (T3, T1), 'low_1': (T1,), 'low_2': (T2,), 'low_3': (T3,)}[MODE]
    for t in PAIR:
        R = ABOVE[t]
        ubt = lambda m, t=t: v('ubt3', t, m)
        for m in E:
            [add([-ubt(m), lle(q, m)]) for q in R]; add([ubt(m)] + [-lle(q, m) for q in R])
        Qt = lambda x, t=t: v('Qt3', t, x)
        add([Qt(x) for x in E])
        for x in E:
            for x2 in E:
                if x < x2: add([-Qt(x), -Qt(x2)])
            add([-Qt(x), ubt(x)]); add([-Qt(x), PF(t, x)])
            for m in E: add([-Qt(x), -ubt(m), -PF(t, m), le(x, m)])
        add([-Qt(TOP)])
        for x in E: add([-Qt(x), -Jp(x)])
elif MODE == 'pce':   # PlaneCapE fails: no named edge atom t is capped (F(t,Q_t) v t v t1 v t2 v t3 below no point of height <= 3)
    for t in ATOMS:
        R = ABOVE[t]
        ubt = lambda m, t=t: v('ubt4', t, m)
        for m in E:
            [add([-ubt(m), lle(q, m)]) for q in R]; add([ubt(m)] + [-lle(q, m) for q in R])
        Qt = lambda x, t=t: v('Qt4', t, x)
        add([Qt(x) for x in E])
        for x in E:
            for x2 in E:
                if x < x2: add([-Qt(x), -Qt(x2)])
            add([-Qt(x), ubt(x)]); add([-Qt(x), PF(t, x)])
            for m in E: add([-Qt(x), -ubt(m), -PF(t, m), le(x, m)])
        for x in E:
            for z in E:
                for y in E:
                    add([-Qt(x), -f(XI[t], x, z), -le(z, y), -le(T1, y), -le(T2, y), -le(T3, y), G(y, 4)])
elif MODE == 'low2':   # normal form test: at least two edge atoms are LOW (Q_t != top and Q_t != J); UNSAT = at most one low atom
    lows = []
    for t in ATOMS:
        R = ABOVE[t]
        ubt = lambda m, t=t: v('ubt2', t, m)
        for m in E:
            [add([-ubt(m), lle(q, m)]) for q in R]; add([ubt(m)] + [-lle(q, m) for q in R])
        Qt = lambda x, t=t: v('Qt2', t, x)
        add([Qt(x) for x in E])
        for x in E:
            for x2 in E:
                if x < x2: add([-Qt(x), -Qt(x2)])
            add([-Qt(x), ubt(x)]); add([-Qt(x), PF(t, x)])
            for m in E: add([-Qt(x), -ubt(m), -PF(t, m), le(x, m)])
        lo = v('low', t); lows.append(lo)
        add([-lo, -Qt(TOP)])
        for x in E: add([-lo, -Qt(x), -Jp(x)])
    add([lows[0], lows[1]]); add([lows[0], lows[2]]); add([lows[1], lows[2]])
elif MODE == 'noq':        # NextOutQ fails: Q != top and j23 not<= F(t2,Q) v t2
    add([-Qp(TOP)])
    for x in E:
        for z in E: add([-Qp(x), -f(XI[T2], x, z), -LEJ(J23, z, T2)])
elif MODE == 'qj':          # QJ fails: Q != top and Q != J
    add([-Qp(TOP)])
    for x in E: add([-Qp(x), -Jp(x)])
elif MODE == 'j2p':         # J not F_t2-prefixed (with hgq's negation)
    add([-Qp(TOP)])
    for x in E:
        for z in E: add([-Qp(x), -f(XI[T1], x, z), LEJ(A, z, T1)])
        add([-Jp(x), -PF(T2, x)])
else:
    raise SystemExit('mode?')

assum = [S(g) for g in sorted(GROUPS) if g in sel]
t0 = time.time()
print(f"abs397 N={N} HMAX={HMAX} mode={MODE} groups={sorted(GROUPS)} vars={pool.top} clauses={len(cls)} solver={SOLVER}", flush=True)
with Solver(name=SOLVER, bootstrap_with=cls) as s:
    r = s.solve(assumptions=assum)
    dt = time.time() - t0
    if not r:
        core = s.get_core() or []
        names = [g for g in sel if sel[g] in core]
        print(f"RESULT UNSAT {dt:.1f}s core={sorted(names)}", flush=True)
        if CORE:   # deletion-based minimal core
            cur = sorted(names)
            for g in list(cur):
                trial = [S(x) for x in cur if x != g]
                if not s.solve(assumptions=trial):
                    cur = [x for x in cur if x != g]
            print(f"MINCORE {cur} ({time.time() - t0:.1f}s)", flush=True)
        sys.exit(0)
    mod = set(l for l in s.get_model() if l > 0)
    val = lambda l: l in mod
    lev = [[val(le(x, y)) for y in E] for x in E]
    F = [[next(z for z in E if val(f(i, y, z))) for y in E] for i in range(len(X))]
    lamv = {q: next(z for z in E if val(lam(q, z))) for q in ROWS}
    Jv = next(x for x in E if val(Jp(x))); Qv = next(x for x in E if val(Qp(x)))
    hv = [sum(1 for i in range(1, HMAX + 1) if val(G(x, i))) for x in E]
    print(f"RESULT SAT {dt:.1f}s lines={lamv} J={Jv} Q={Qv} heights={hv}", flush=True)
    out = dict(N=N, HMAX=HMAX, mode=MODE, groups=sorted(GROUPS), le=lev, X=X, F=F, lam=lamv, J=Jv, Q=Qv, h=hv)
    fn = EXTRA.get('dump', f"abs397_{MODE}_N{N}_H{HMAX}_{'-'.join(sorted(GROUPS))}.json")
    json.dump(out, open(fn, 'w'))
    print('dumped', fn)
