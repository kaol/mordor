#!/usr/bin/env python3
"""brief401 abs401.py: SAT search for SomeFull(2), QE(2), SomeHeadGapQ(2), TriangleRegion(2) on the 6-cycle triangle.

Adapted from brief397/probes/abs397.py (same variable layout for the lattice, F on X and true landings); new: the three
run joins J_t as exact join pointers, Q_t pointers, per-edge region HT groups for heads and carried edges, new modes,
and a FIXED-LATTICE mode (LAT=model.json) that pins the order to a given lattice and searches all F exactly.

Elements (fixed indices): 0 bot, 1 top, 2 t1, 3 t2, 4 t3, rows 5 j31, 6 a, 7 j12, 8 b, 9 j23, 10 c; the rest free.
Six-cycle j31 -> a -> j12 -> b -> j23 -> c -> j31 (min1 = no other S-edges); t1 <= j31, a, j12; t2 <= j12, b, j23;
t3 <= j23, c, j31; atoms of height 1, rows of height 2, t_i <= u = F(bot, top).  Lines = TRUE landings (group 'land':
first point of height <= 3 on (F q)^s top; the descent must reach height <= 3 within HMAX-3 steps).
F is one-hot on the first arguments X = {bot, t1, t2, t3, rows}; monotone in the second argument always, in the first on X
under group 'mono1' (then F(x,y) = join{F(x',y): x' in X, x' <= x} is a monotone map on L agreeing on X).
On the triangle c meet e = t exactly (heights), so 'change-free' and '<= 3 edge atoms' are automatic; S min1 = group min1.
J = join of the six lines; J_t = join of the three lines over t (rows above t are exactly the three listed: a fourth
would force two junctions to coincide).  Q_t = least F_t-prefixed point >= J_t.
Groups (assumption literals, core printed):  mono1, land, min1, Jne (J != top), u, rht_head1..3, rht_car1..3
  rht_<edge>: region HT at that edge: no B with h(B) >= 4, lam_x <= B <= hingeTop(t, lam_x, lam_y), F(t,B) <= t.
  edges: head1 (j31,a,t1) car1 (a,j12,t1) head2 (j12,b,t2) car2 (b,j23,t2) head3 (j23,c,t3) car3 (c,j31,t3).
Modes (negated conclusion; SAT = counterexample to "groups ==> conclusion"):
  hyp       : nothing (hypothesis-model column)
  sf        : J_t != J for t1, t2, t3            (SomeFull fails)
  sfe       : J_t1 != J                            (mutant of SomeFull: "every J_t = J" fails)
  qe        : F(t1, J_t1) not <= J_t1              (QE fails at t1; by the rotation symmetry WLOG t1)
  qe_any    : F(t, J_t) not <= J_t for some t      (same as qe up to rotation; for cross-checks)
  hgq_every : every t has Q_t != top and its head target a_t <= F(t, Q_t) v t   (SomeHeadGapQ fails)
  hgq1      : t1 has Q_t1 != top and a <= F(t1, Q_t1) v t1                        (mutant: HeadGapQ at t1 fails)
  qtop0     : Q_t != top for t1, t2, t3            (no atom has Q_t = top)
  jpt       : some T >= J, T != top, F(t,T) <= T for t1, t2, t3     (JointPrefixTop fails)
  rhp       : some T >= J, T != top, F(u,T) <= T, u = F(bot,top)     (RegionHubPrefixTop's conclusion T_u = top fails)
  group hu0 : HU_0 (F(bot,B) != bot at every B of height >= 4)
  groups htup / htline / htsrc: HT at t1,t2,t3 at every high B >= t / above a line of a row over t / above the source
        line of each of t's two S-edges (no region cut).  hu0 + htup = HU_1 when t1,t2,t3 are the only atoms.
usage: abs401.py N HMAX mode groups [core] [solver] [LAT=model.json] [dump=out.json] [timeout=s]
  with LAT the lattice of the model (keys sets, roles) is pinned; N must equal its size.
"""
import json
import sys
import time
from pysat.formula import IDPool
from pysat.solvers import Solver

N = int(sys.argv[1]); HMAX = int(sys.argv[2]); MODE = sys.argv[3]
GROUPS = set(g for g in sys.argv[4].split(',') if g) if len(sys.argv) > 4 else set()
CORE = len(sys.argv) > 5 and sys.argv[5] == 'core'
SOLVER = sys.argv[6] if len(sys.argv) > 6 and '=' not in sys.argv[6] else 'cadical153'
EXTRA = dict(a.split('=', 1) for a in sys.argv[5:] if '=' in a)

BOT, TOP, T1, T2, T3 = 0, 1, 2, 3, 4
J31, A, J12, B, J23, C = 5, 6, 7, 8, 9, 10
ROWS = [J31, A, J12, B, J23, C]
SUCC = {J31: A, A: J12, J12: B, B: J23, J23: C, C: J31}
ATOMS = [T1, T2, T3]
ABOVE = {T1: [J31, A, J12], T2: [J12, B, J23], T3: [J23, C, J31]}
X = [BOT, T1, T2, T3] + ROWS
XI = {x: i for i, x in enumerate(X)}
NAMED = 11
E = range(N)
M = HMAX - 3
EDGES = {'head1': (J31, A, T1), 'car1': (A, J12, T1), 'head2': (J12, B, T2), 'car2': (B, J23, T2),
         'head3': (J23, C, T3), 'car3': (C, J31, T3)}
HEAD = {T1: (J31, A), T2: (J12, B), T3: (J23, C)}

pool = IDPool()
v = lambda *a: pool.id(a)
cls = []
add = cls.append
sel = {}


def SEL(g):
    if g not in sel:
        sel[g] = v('SEL', g)
    return sel[g]


def gadd(g, c):
    if g in GROUPS:
        add(c + [-SEL(g)])


le = lambda x, y: v('le', x, y)
FIXED = 'LAT' in EXTRA
if FIXED:
    mdl = json.load(open(EXTRA['LAT']))
    sets = mdl['sets']; roles = mdl['roles']
    assert len(sets) == N, 'N must equal the lattice size'
    names = ['bot', 'top', 't1', 't2', 't3', 'j31', 'a', 'j12', 'b', 'j23', 'c']
    perm = [roles[nm] for nm in names] + [i for i in range(N) if i not in roles.values()]
    lev = [[(sets[perm[i]] & ~sets[perm[j]]) == 0 for j in E] for i in E]
    for x in E:
        for y in E:
            add([le(x, y)] if lev[x][y] else [-le(x, y)])
for x in E:
    add([le(x, x)]); add([le(BOT, x)]); add([le(x, TOP)])
    for y in E:
        if x != y:
            add([-le(x, y), -le(y, x)])
        for z in E:
            if len({x, y, z}) == 3:
                add([-le(x, y), -le(y, z), le(x, z)])


def jn(x, y, z):
    if x > y:
        x, y = y, x
    return v('jn', x, y, z)


for x in E:
    for y in E:
        if x < y:
            add([jn(x, y, z) for z in E])
            for z in E:
                for z2 in E:
                    if z < z2:
                        add([-jn(x, y, z), -jn(x, y, z2)])
                add([-jn(x, y, z), le(x, z)]); add([-jn(x, y, z), le(y, z)])
                for m in E:
                    add([-jn(x, y, z), -le(x, m), -le(y, m), le(z, m)])


def LEJ(e, z, t):
    """literal for e <= z v t"""
    key = ('LEJ', e, z, t)
    if key in pool.obj2id:
        return pool.id(key)
    lit = pool.id(key)
    if z == t:
        add([-lit, le(e, z)]); add([lit, -le(e, z)])
    else:
        for m in E:
            add([-jn(z, t, m), -lit, le(e, m)]); add([-jn(z, t, m), lit, -le(e, m)])
    return lit


# heights: G(x,i) <=> h(x) >= i (longest chain from bot)
G = lambda x, i: v('G', x, i)
for x in E:
    for i in range(2, HMAX + 1):
        add([-G(x, i), G(x, i - 1)])
    add([-G(x, 1)] if x == BOT else [G(x, 1)])
    for y in E:
        if x == y:
            continue
        for i in range(1, HMAX):
            add([-le(x, y), -G(x, i), G(y, i + 1)])
        add([-le(x, y), -G(x, HMAX)])
    for i in range(2, HMAX + 1):
        ws = []
        for y in E:
            if y == x:
                continue
            w = v('Gw', x, y, i); ws.append(w)
            add([-w, le(y, x)]); add([-w, G(y, i - 1)])
        add([-G(x, i)] + ws)


def hEq(x, i):
    return [G(x, i)] + ([-G(x, i + 1)] if i + 1 <= HMAX else [])


for t in ATOMS:
    for lit in hEq(t, 1):
        add([lit])
for r in ROWS:
    for lit in hEq(r, 2):
        add([lit])
if not FIXED:      # symmetry breaking among free elements: a height-sorted linear extension
    for x in range(NAMED, N):
        for y in range(x + 1, N):
            add([-le(y, x)])
            for i in range(1, HMAX + 1):
                add([-G(x, i), G(y, i)])
for t in ATOMS:
    for r in ABOVE[t]:
        add([le(t, r)])
# F on X
f = lambda i, y, z: v('f', i, y, z)
P = lambda i, y, w: v('P', i, y, w)
for i in range(len(X)):
    for y in E:
        add([f(i, y, z) for z in E])
        for z in E:
            for z2 in E:
                if z < z2:
                    add([-f(i, y, z), -f(i, y, z2)])
            for w in E:
                add([-f(i, y, z), -P(i, y, w), le(w, z)]); add([-f(i, y, z), P(i, y, w), -le(w, z)])
        for y2 in E:
            if y2 != y:
                for z in E:
                    add([-le(y, y2), -f(i, y, z), P(i, y2, z)])
for i in range(len(X)):
    for j in range(len(X)):
        if i != j:
            for y in E:
                for z in E:
                    gadd('mono1', [-le(X[i], X[j]), -f(i, y, z), P(j, y, z)])
for t in ATOMS:
    gadd('u', [P(XI[BOT], TOP, t)])
for Bb in E:        # HU_0: F(bot, B) != bot at every column of height >= 4
    gadd('hu0', [-G(Bb, 4), -f(XI[BOT], Bb, BOT)])
PF = lambda t, T: v('PF', t, T)          # F(t,T) <= T
for t in ATOMS:
    for T in E:
        for z in E:
            add([-f(XI[t], T, z), -PF(t, T), le(z, T)]); add([-f(XI[t], T, z), PF(t, T), -le(z, T)])
# lines (true landings)
lam = lambda q, z: v('lam', q, z)
for q in ROWS:
    add([lam(q, z) for z in E])
    for z in E:
        for z2 in E:
            if z < z2:
                add([-lam(q, z), -lam(q, z2)])
        add([-lam(q, z), le(q, z)])
        for lit in hEq(z, 3):
            add([-lam(q, z), lit])
    add([-lam(q, q)])
    iq = XI[q]
    dp = lambda s, z, q=q: v('dp', q, s, z)
    low = lambda s, q=q: v('low', q, s)
    for s in range(M + 1):
        add([dp(s, z) for z in E])
        for z in E:
            for z2 in E:
                if z < z2:
                    add([-dp(s, z), -dp(s, z2)])
            add([-dp(s, z), -low(s), -G(z, 4)]); add([-dp(s, z), low(s), G(z, 4)])
    add([dp(0, TOP)])
    for s in range(M):
        for y in E:
            for z in E:
                add([-dp(s, y), -f(iq, y, z), dp(s + 1, z)])
    gadd('land', [low(M)])
    for s in range(M + 1):
        for z in E:
            gadd('land', [-dp(s, z), -low(s)] + ([low(s - 1)] if s > 0 else []) + [lam(q, z)])
lle = lambda q, m: v('lle', q, m)        # lam_q <= m
for q in ROWS:
    for z in E:
        for m in E:
            add([-lam(q, z), -lle(q, m), le(z, m)]); add([-lam(q, z), lle(q, m), -le(z, m)])
for c in ROWS:
    e = SUCC[c]
    for z in E:
        add([-lam(c, z), le(e, z)]); add([-lam(c, z), -lam(e, z)])
    for e2 in ROWS:
        if e2 in (c, e):
            continue
        for z in E:
            gadd('min1', [-lam(c, z), -le(e2, z), lam(e2, z)])


def least_ub(name, rows):
    """pointer to the join of the lines of `rows` (exact): returns (ptr(x), ub(m))"""
    ub = lambda m: v('ub', name, m)
    for m in E:
        for q in rows:
            add([-ub(m), lle(q, m)])
        add([ub(m)] + [-lle(q, m) for q in rows])
    p = lambda x: v('ptr', name, x)
    add([p(x) for x in E])
    for x in E:
        for x2 in E:
            if x < x2:
                add([-p(x), -p(x2)])
        add([-p(x), ub(x)])
        for m in E:
            add([-p(x), -ub(m), le(x, m)])
    return p, ub


Jp, ubJ = least_ub('J', ROWS)
gadd('Jne', [-Jp(TOP)])
Jt = {}
ubt = {}
for t in ATOMS:
    Jt[t], ubt[t] = least_ub(('Jt', t), ABOVE[t])


def least_pref(name, t, ubfun):
    """pointer to the least F_t-prefixed point among {m : ubfun(m)}"""
    p = lambda x: v('lp', name, x)
    add([p(x) for x in E])
    for x in E:
        for x2 in E:
            if x < x2:
                add([-p(x), -p(x2)])
        add([-p(x), ubfun(x)]); add([-p(x), PF(t, x)])
        for m in E:
            add([-p(x), -ubfun(m), -PF(t, m), le(x, m)])
    return p


# stronger HT groups (no region cut): htup = HT-up at t1,t2,t3 (every high B >= t); htline = HT at t at every high B
# above the line of a row of S containing t (TraceLineJoinTop); htsrc = HT at t at every high B above the source line of
# each S-edge whose meet holds t (TraceHingeJoinTop)
for t in ATOMS:
    it = XI[t]
    for Bb in E:
        for z in E:
            gadd('htup', [-G(Bb, 4), -le(t, Bb), -f(it, Bb, z), -le(z, t)])
            for q in ABOVE[t]:
                gadd('htline', [-G(Bb, 4), -lle(q, Bb), -f(it, Bb, z), -le(z, t)])
    for nm in ('head', 'car'):
        c = EDGES[nm + str(ATOMS.index(t) + 1)][0]
        for Bb in E:
            for z in E:
                gadd('htsrc', [-G(Bb, 4), -lle(c, Bb), -f(it, Bb, z), -le(z, t)])
for nm, (c, e, t) in EDGES.items():
    it = XI[t]
    if ('rht_' + nm) not in GROUPS:
        continue
    ube = lambda m, c=c, e=e: v('ube', c, e, m)
    for m in E:
        add([-ube(m), lle(c, m)]); add([-ube(m), lle(e, m)]); add([ube(m), -lle(c, m), -lle(e, m)])
    Up = least_pref(('U', nm), t, ube)
    for Bb in E:
        for x in E:
            for z in E:
                gadd('rht_' + nm, [-G(Bb, 4), -lle(c, Bb), -Up(x), -le(Bb, x), -f(it, Bb, z), -le(z, t)])
# negated conclusions
Qt = {}


def getQ(t):
    if t not in Qt:
        Qt[t] = least_pref(('Q', t), t, ubt[t])
    return Qt[t]


if MODE == 'hyp':
    pass
elif MODE in ('sf', 'sfe'):
    for t in (ATOMS if MODE == 'sf' else [T1]):
        for x in E:
            add([-Jt[t](x), -Jp(x)])
elif MODE in ('qe', 'qe_any'):
    gs = []
    for t in ([T1] if MODE == 'qe' else ATOMS):
        g = v('qefail', t); gs.append(g)
        for x in E:
            add([-g, -Jt[t](x), -PF(t, x)])
    add(gs)
elif MODE in ('hgq_every', 'hgq1'):
    for t in (ATOMS if MODE == 'hgq_every' else [T1]):
        Q = getQ(t)
        add([-Q(TOP)])
        at = HEAD[t][1]
        for x in E:
            for z in E:
                add([-Q(x), -f(XI[t], x, z), LEJ(at, z, t)])
elif MODE in ('jpt', 'rhp'):     # a T >= J, T != top, F_t-prefixed for t1,t2,t3 (jpt) / F_u-prefixed (rhp)
    Tw = lambda x: v('Tw', x)
    add([Tw(x) for x in E if x != TOP])
    for x in E:
        add([-Tw(x), ubJ(x)])
        if MODE == 'jpt':
            for t in ATOMS:
                add([-Tw(x), PF(t, x)])
        else:       # F(u, x) = join{F(x', x) : x' in X, x' <= u} <= x,  u = F(bot, top)
            for i, xp in enumerate(X):
                for uu in E:
                    for z in E:
                        add([-Tw(x), -f(XI[BOT], TOP, uu), -le(xp, uu), -f(i, x, z), le(z, x)])
elif MODE == 'qtop0':
    for t in ATOMS:
        add([-getQ(t)(TOP)])
else:
    raise SystemExit('mode?')

assum = [SEL(g) for g in sorted(GROUPS) if g in sel]
unknown = [g for g in GROUPS if g not in sel]
t0 = time.time()
print(f"abs401 N={N} HMAX={HMAX} mode={MODE} groups={sorted(GROUPS)} fixed={EXTRA.get('LAT', '-')} vars={pool.top} "
      f"clauses={len(cls)} solver={SOLVER} unused-groups={unknown}", flush=True)
with Solver(name=SOLVER, bootstrap_with=cls) as s:
    r = s.solve(assumptions=assum)
    dt = time.time() - t0
    if not r:
        core = s.get_core() or []
        names = [g for g in sel if sel[g] in core]
        print(f"RESULT UNSAT {dt:.1f}s core={sorted(names)}", flush=True)
        if CORE:
            cur = sorted(names)
            for g in list(cur):
                trial = [SEL(x) for x in cur if x != g]
                if not s.solve(assumptions=trial):
                    cur = [x for x in cur if x != g]
            print(f"MINCORE {cur} ({time.time() - t0:.1f}s)", flush=True)
        sys.exit(0)
    mod = set(lit for lit in s.get_model() if lit > 0)
    val = lambda lit: lit in mod
    levm = [[val(le(x, y)) for y in E] for x in E]
    F = [[next(z for z in E if val(f(i, y, z))) for y in E] for i in range(len(X))]
    lamv = {q: next(z for z in E if val(lam(q, z))) for q in ROWS}
    Jv = next(x for x in E if val(Jp(x)))
    Jtv = {t: next(x for x in E if val(Jt[t](x))) for t in ATOMS}
    hv = [sum(1 for i in range(1, HMAX + 1) if val(G(x, i))) for x in E]
    print(f"RESULT SAT {dt:.1f}s lines={lamv} J={Jv} J_t={Jtv} heights={hv}", flush=True)
    out = dict(N=N, HMAX=HMAX, mode=MODE, groups=sorted(GROUPS), le=levm, X=X, F=F, lam=lamv, J=Jv, Q=Jv, h=hv)
    fn = EXTRA.get('dump', f"abs401_{MODE}_N{N}_H{HMAX}_{'-'.join(sorted(GROUPS))}.json")
    json.dump(out, open(fn, 'w'))
    print('dumped', fn)
