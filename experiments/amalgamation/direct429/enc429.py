#!/usr/bin/env python3
"""§34.3z⁴²⁹ enc429.py = brief410 enc410.py + HU1 / stages R_0..R_3 (upward-forced, sound both ways for the world) /
TIGHT (R_3 tight) and an independent brute-force replay (no lat410). Original docstring:
brief410 enc410.py: an independent SAT encoding (third lineage: written from the brief's statements, shares no code
with the ej (order) or cc (one-hot) testers). Fixed lattice from a JSON 'sets' file, k = 2.

Encoding in words.
  F one-hot: f(x,y,v) <=> F(x,y) = v, exactly one v per (x,y); Fle(x,y,z) <=> F(x,y) <= z (defined both ways).
  Monotone: for every cover x < x' and every y, F(x,y) <= F(x',y); for every cover y < y' and x, F(x,y) <= F(x,y').
  Descents: for each height-2 q, reach(q,w) <=> w = top, or w = F(q,w0) for a reached w0 of height >= 4 (exact both ways;
  the descent is strictly decreasing until it lands or stalls). Land(q,l) <=> reach(q,l) and h(l) <= 3: the line lam_q.
  Row(q) <=> some Land(q,l) with q < l. Edge E(c,e) <=> Row(c), Row(e), e != c, e <= lam_c, lam_e != lam_c.
  S: s(q) => Row(q); every s(c) has an s(e) with E(c,e); S nonempty. J one-hot: an upper bound of every lam_c (c in S)
  and, for each lower cover w of J, some lam_c (c in S) not below w.
World flags (comma list):
  HU0      no high B (h >= 4) has F(bot,B) = bot.
  HO       hinge outputs as stated in §34.3z⁴⁰⁹: for every edge p -> c inside S with lam_c !<= lam_p, every atom
           t <= p ^ c and every T >= lam_p v lam_c with F(t,T) <= T: c <= F(t,T) v t.
  HOcore   HO only at the items p -> c whose source p has an S-predecessor (no outputs on edges out of source rows).
  HOtop    mutant: the same outputs only at T = top.
  EHT      HT at every edge-meet atom (t <= p ^ c for an edge p -> c inside S), every high B >= t: F(t,B) !<= t.
  THT      HT at every trace atom (atom below a row of S).
  OAF      no one-atom closed sub-cycle: for every atom s the rows of S above s admit a peeling rank (each row, at its
           rank, lacks an S-successor or an S-predecessor among the rows above s of rank >= its own); equivalently the
           greatest subset of S n up(s) in which every row has a successor and a predecessor is empty.
  CLOSED   every row of S has an S-predecessor.
  NCA      (mutant world) no atom lies below every row of S: weaker than OAF (OAF => NCA when S is closed); refuted
           relative: s409_zoj/zox/zos (gen28), s409_zot (down48) have NCA, a one-atom triangle, and J !<= b(J).
  CHG      some edge inside S is a change edge (p ^ c = bot).
  JNT      J != top.
  JOUT     outputs at T = J (whether or not J is F_t-prefixed): for every edge p -> c inside S with lam_c !<= lam_p and
           every atom t <= p ^ c: c <= F(t,J) v t.  (HO and hingeTop(t,lam_p,lam_c) <= J give it by monotonicity.)
  PJ       F(bot,J) <= J.
  A3       some row of S has at least three atoms below it (non-distributive room for rows_le_of_jout_closed).
  SRC      some row of S has no S-predecessor (a source row).
  LOW      (hypothesis form of AllLow+) every hinge top of every S-edge, at s = bot and at each meet atom, lies below J.
Conclusion columns (SAT refutes):
  NBJ      some x (exactly one selected) with F(x,J) <= x and J !<= x: SAT refutes "world => J <= b(J)".
  NLOW     some edge p -> c inside S (lam_c !<= lam_p) and some s in {bot} u {atoms <= p ^ c} whose hinge top
           hingeTop(s, lam_p, lam_c) (least F_s-prefixed point above lam_p v lam_c) is NOT below J: SAT refutes AllLow+(2).
  NLOWA    the same with s ranging over the meet atoms only (AllLow);  NLOWB  s = bot only (BotLow, implied by PJ).
  NJOUT    some edge p -> c inside S (lam_c !<= lam_p) and atom t <= p ^ c with c !<= F(t,J) v t: SAT refutes
           "world => JOut".
  NPJ      F(bot,J) !<= J: SAT refutes "world => PJ".
  NONE     no conclusion: SAT = the world has a model (vacuity check).
Usage: enc410.py LATTICE.json FLAGS COLUMN [OUT.json] [timeout_s]
Prints the quantifier and SAT meaning, the size, and on SAT replays the model with lat410.Model (brute force from the
statements) and writes it as {'sets','F','k','S','x'}.
"""
import json, sys, time, itertools
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
from lat410 import Model

def bf_world(sets, F, S):
    """§34.3z⁴²⁹ independent brute force (any finite lattice): lines by descent, row graph, S a cycle set, HU_0, HU_1,
    stages by exact a (gfp) and b (lfp) iteration, R_2 / R_3 tight."""
    n = len(sets); le = [[(sets[i] | sets[j]) == sets[j] for j in range(n)] for i in range(n)]
    h = [0] * n
    for i in sorted(range(n), key=lambda i: bin(sets[i]).count('1')):
        h[i] = max([h[j] + 1 for j in range(n) if j != i and le[j][i]], default=0)
    bot = next(i for i in range(n) if all(le[i][j] for j in range(n))); top = next(i for i in range(n) if all(le[j][i] for j in range(n)))
    def lam(q):
        w = top; seen = set()
        while h[w] > 3:
            if w in seen: return None
            seen.add(w); w2 = F[q][w]
            if w2 == w: return None
            w = w2
        return w
    rows = [q for q in range(n) if h[q] == 2 and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    cyc = bool(S) and all(c in rows and any(e in S for e in E[c]) for c in S)
    def a(x):
        w = top
        while True:
            w2 = F[x][w]
            if w2 == w: return w
            w = w2
    def b(y):
        w = bot
        while True:
            w2 = F[w][y]
            if w2 == w: return w
            w = w2
    R = [{x for x in range(n) if le[x][bot]}]
    for jj in range(3):
        base = R[-1] | {a(x) for x in R[-1]} | {w for w in range(n) if b(w) in R[-1]}
        R.append({x for x in range(n) if any(le[x][y] for y in base)})
    hu = lambda j: all(not le[F[s0][B]][s0] for s0 in range(n) if h[s0] <= j for B in range(n) if h[B] >= 4 and le[s0][B])
    return dict(cycle_set=cyc, S=S, rows=len(rows), HU0=hu(0), HU1=hu(1), R2tight=all(h[z] <= 2 for z in R[2]),
                R3tight=all(h[z] <= 3 for z in R[3]), maxhR3=max(h[z] for z in R[3]), H=h[top])

def main():
    lat, flags, colname = sys.argv[1], set(sys.argv[2].split(',')) - {''}, sys.argv[3]
    out = sys.argv[4] if len(sys.argv) > 4 else None
    m = json.load(open(lat)); m = m[0] if isinstance(m, list) else m
    L = Model({'sets': m['sets'], 'F': [[0]], 'S': []}) if False else None
    sets = m['sets']; n = len(sets)
    le = [[(sets[i] | sets[j]) == sets[j] for j in range(n)] for i in range(n)]
    h = [0] * n
    for i in sorted(range(n), key=lambda i: bin(sets[i]).count('1')):
        h[i] = max([h[j] + 1 for j in range(n) if j != i and le[j][i]], default=0)
    bot = next(i for i in range(n) if all(le[i][j] for j in range(n)))
    top = next(i for i in range(n) if all(le[j][i] for j in range(n)))
    lt = lambda a, b: le[a][b] and a != b
    cov_up = [[j for j in range(n) if lt(i, j) and not any(lt(i, k) and lt(k, j) for k in range(n))] for i in range(n)]
    cov_dn = [[i for i in range(n) if j in cov_up[i]] for j in range(n)]
    def join(x, y):
        ub = [z for z in range(n) if le[x][z] and le[y][z]]
        return next(z for z in ub if all(le[z][w] for w in ub))
    def meet(x, y):
        lb = [z for z in range(n) if le[z][x] and le[z][y]]
        return next(z for z in lb if all(le[w][z] for w in lb))
    JN = [[join(x, y) for y in range(n)] for x in range(n)]
    MT = [[meet(x, y) for y in range(n)] for x in range(n)]
    atoms = [t for t in range(n) if h[t] == 1]
    cand = [q for q in range(n) if h[q] == 2]
    high = [B for B in range(n) if h[B] >= 4]
    print(f'# enc410 {lat} n={n} H={h[top]} flags={sorted(flags)} column={colname}', flush=True)
    print('# quantifier: exists F (monotone), S (cycle set), and the column witness; SAT ' +
          {'NBJ': 'refutes "world => J <= b(J)" (a prefixed x of column J with J !<= x)', 'NONE': '= the world has a model',
           'NLOW': 'refutes AllLow+ (some hinge top at bot or a meet atom of an S-edge is not below J)',
           'NLOWA': 'refutes AllLow (some meet-atom hinge top of an S-edge is not below J)',
           'NJOUT': 'refutes JOut (some hinge item has c !<= F(t,J) v t)',
           'NPJ': 'refutes PJ (F(bot,J) !<= J)',
           'NLOWB': 'refutes BotLow (some bot hinge top of an S-edge is not below J)'}[colname], flush=True)
    print('# §429: with flags HU1,TIGHT and column NONE, SAT = a cycle set S of rows in the C1 world (HU_1 and R_3 tight): '
          'a counterexample to C1 (world) on this lattice', flush=True)
    pool = IDPool(); V = lambda *a: pool.id(a)
    cl = []
    add = cl.append
    def iff_or(g, lits):
        add([-g] + list(lits))
        for l in lits: add([g, -l])
    def iff_and(g, lits):
        add([g] + [-l for l in lits])
        for l in lits: add([-g, l])
    f = lambda x, y, v: V('f', x, y, v)
    Fle = lambda x, y, z: V('Fle', x, y, z)
    for x in range(n):
        for y in range(n):
            lits = [f(x, y, v) for v in range(n)]
            add(lits)
            for a, b in itertools.combinations(lits, 2): add([-a, -b])
            for z in range(n): iff_or(Fle(x, y, z), [f(x, y, v) for v in range(n) if le[v][z]])
    for x in range(n):
        for x2 in cov_up[x]:
            for y in range(n):
                for v in range(n): add([-f(x2, y, v), Fle(x, y, v)])
    for y in range(n):
        for y2 in cov_up[y]:
            for x in range(n):
                for v in range(n): add([-f(x, y2, v), Fle(x, y, v)])
    # descents and landings
    reach = lambda q, w: V('reach', q, w)
    Land = lambda q, l: V('land', q, l)
    Row = lambda q: V('row', q)
    for q in cand:
        add([reach(q, top)])
        for w in range(n):
            if w == top: continue
            srcs = []
            for w0 in range(n):
                if h[w0] >= 4 and w0 != w and le[w][w0]:
                    g = V('rs', q, w0, w); iff_and(g, [reach(q, w0), f(q, w0, w)]); srcs.append(g)
            iff_or(reach(q, w), srcs)
        for l in range(n):
            if h[l] <= 3: iff_and(Land(q, l), [reach(q, l)])
            else: pass
        iff_or(Row(q), [Land(q, l) for l in range(n) if h[l] <= 3 and lt(q, l)])
    def LandL(q, l): return Land(q, l) if h[l] <= 3 else None
    E = lambda c, e: V('E', c, e)
    for c in cand:
        for e in cand:
            if c == e: continue
            gs = []
            for l in range(n):
                if h[l] <= 3 and le[e][l]:
                    g = V('Eg', c, e, l); iff_and(g, [Land(c, l), -Land(e, l)]); gs.append(g)
            a = V('Ea', c, e); iff_or(a, gs)
            iff_and(E(c, e), [Row(c), Row(e), a])
    s = lambda q: V('s', q)
    for q in cand:
        add([-s(q), Row(q)])
        add([-s(q)] + [V('succ', q, e) for e in cand if e != q])
        for e in cand:
            if e != q: iff_and(V('succ', q, e), [s(e), E(q, e)])
    add([s(q) for q in cand])
    j = lambda z: V('j', z)
    add([j(z) for z in range(n)])
    for a, b in itertools.combinations(range(n), 2): add([-j(a), -j(b)])
    for z in range(n):
        for c in cand:
            for l in range(n):
                if h[l] <= 3 and not le[l][z]: add([-j(z), -s(c), -Land(c, l)])
        for w in cov_dn[z]:
            wit = []
            for c in cand:
                for l in range(n):
                    if h[l] <= 3 and not le[l][w]:
                        g = V('jw', z, w, c, l); iff_and(g, [s(c), Land(c, l)]); wit.append(g)
            add([-j(z)] + wit)
    LT = lambda q, T: V('LT', q, T)
    for q in cand:
        for T in range(n): iff_or(LT(q, T), [Land(q, l) for l in range(n) if h[l] <= 3 and le[l][T]])
    NL = lambda p, c: V('NL', p, c)
    for p in cand:
        for c in cand:
            if p == c: continue
            gs = []
            for l0 in range(n):
                for l1 in range(n):
                    if h[l0] <= 3 and h[l1] <= 3 and not le[l1][l0]:
                        g = V('nlg', p, c, l0, l1); iff_and(g, [Land(p, l0), Land(c, l1)]); gs.append(g)
            iff_or(NL(p, c), gs)
    pre = lambda x, B: Fle(x, B, x)
    if 'HU0' in flags:
        for B in high: add([-f(bot, B, bot)])
    if 'HU1' in flags:        # every s with h(s) <= 1 and every high B >= s: F(s,B) !<= s
        for s0 in range(n):
            if h[s0] <= 1:
                for B in high:
                    if le[s0][B]: add([-Fle(s0, B, s0)])
    if 'TIGHT' in flags or 'T2' in flags:
        # stages r(j,x): R_0 = {bot}; R_{j+1} >= R_j, down-closed, contains every u post-fixed in a row x in R_j
        # (u <= F(x,u): gives down-set of a(R_j)) and every w with F(x,w) <= x for some x in R_j (b^{-1}(R_j)).
        # Upward-forced only: a real model with exact stages satisfies every clause (UNSAT sound); inflated stages only
        # strengthen the tightness constraint (SAT models satisfy the real world; replayed anyway).
        r = lambda jj, x: V('r', jj, x)
        Pst = lambda x, u: V('Pst', x, u)
        for x in range(n):
            for u in range(n): iff_or(Pst(x, u), [f(x, u, v) for v in range(n) if le[u][v]])
        for x in range(n): add([r(0, x)] if x == bot else [-r(0, x)])
        NJ = 3 if 'TIGHT' in flags else 2
        for jj in range(NJ):
            for x in range(n):
                add([-r(jj, x), r(jj + 1, x)])
                for x2 in cov_dn[x]: add([-r(jj + 1, x), r(jj + 1, x2)])
                for u in range(n):
                    add([-r(jj, x), -Pst(x, u), r(jj + 1, u)])
                    add([-r(jj, x), -Fle(x, u, x), r(jj + 1, u)])
        for z in range(n):
            if h[z] > NJ: add([-r(NJ, z)])
    if 'HOcore' in flags:  # HO only at items p -> c whose source p has an S-predecessor (none out of source rows)
        for p in cand:
            hp = V('haspred', p)
            gs = []
            for d in cand:
                if d != p:
                    g = V('hpg', d, p); iff_and(g, [s(d), E(d, p)]); gs.append(g)
            iff_or(hp, gs)
            for c in cand:
                if p == c: continue
                for t in atoms:
                    if not (le[t][p] and le[t][c]): continue
                    for T in range(n):
                        outs = [f(t, T, v) for v in range(n) if le[c][JN[v][t]]]
                        add([-hp, -s(p), -s(c), -E(p, c), -NL(p, c), -LT(p, T), -LT(c, T), -Fle(t, T, T)] + outs)
    if 'HO' in flags or 'HOtop' in flags:
        for p in cand:
            for c in cand:
                if p == c: continue
                for t in atoms:
                    if not (le[t][p] and le[t][c]): continue
                    for T in range(n):
                        if 'HOtop' in flags and 'HO' not in flags and T != top: continue
                        outs = [f(t, T, v) for v in range(n) if le[c][JN[v][t]]]
                        add([-s(p), -s(c), -E(p, c), -NL(p, c), -LT(p, T), -LT(c, T), -Fle(t, T, T)] + outs)
    if 'EHT' in flags:
        for p in cand:
            for c in cand:
                if p == c: continue
                for t in atoms:
                    if le[t][p] and le[t][c]:
                        for B in high:
                            if le[t][B]: add([-s(p), -s(c), -E(p, c), -pre(t, B)])
    if 'THT' in flags:
        for c in cand:
            for t in atoms:
                if le[t][c]:
                    for B in high:
                        if le[t][B]: add([-s(c), -pre(t, B)])
    if 'CLOSED' in flags:
        for c in cand: add([-s(c)] + [V('pred', p, c) for p in cand if p != c])
        for c in cand:
            for p in cand:
                if p != c: iff_and(V('pred', p, c), [s(p), E(p, c)])
    if 'CHG' in flags:
        gs = []
        for p in cand:
            for c in cand:
                if p != c and MT[p][c] == bot:
                    g = V('chg', p, c); iff_and(g, [s(p), s(c), E(p, c)]); gs.append(g)
        add(gs)
    if 'JNT' in flags: add([-j(top)])
    if 'NCA' in flags:   # calibrated mutant world: no atom lies below every row of S (S not over one atom)
        for a in atoms: add([s(q) for q in cand if not le[a][q]])
    if 'OAF' in flags:
        for a in atoms:
            up = [q for q in cand if le[a][q]]
            mm = len(up)
            if mm == 0: continue
            r = lambda q, i: V('rk', a, q, i)
            for q in up:
                lits = [r(q, i) for i in range(mm)]
                add([-s(q)] + lits)
                for x1, x2 in itertools.combinations(lits, 2): add([-x1, -x2])
                A = V('oafA', a, q); Bp = V('oafB', a, q)
                add([-s(q), A, Bp])
                for e in up:
                    if e == q: continue
                    for i in range(mm):
                        for i2 in range(i, mm):
                            add([-A, -r(q, i), -s(e), -E(q, e), -r(e, i2)])
                            add([-Bp, -r(q, i), -s(e), -E(e, q), -r(e, i2)])
    TleJ = lambda T: V('TleJ', T)
    for T in range(n): iff_or(TleJ(T), [j(z) for z in range(n) if le[T][z]])
    def tops(p, c, which):
        ss = ([bot] if which in ('both', 'bot') else []) + ([t for t in atoms if le[t][p] and le[t][c]] if which in ('both', 'atoms') else [])
        return ss
    if 'LOW' in flags:   # hypothesis form of AllLow+: every hinge top (s = bot or a meet atom) of every S-edge lies below J
        for p in cand:
            for c in cand:
                if p == c: continue
                for s0 in tops(p, c, 'both'):
                    ws = []
                    for T in range(n):
                        g = V('lowT', p, c, s0, T); iff_and(g, [LT(p, T), LT(c, T), Fle(s0, T, T), TleJ(T)]); ws.append(g)
                    add([-s(p), -s(c), -E(p, c), -NL(p, c)] + ws)
    if colname in ('NLOW', 'NLOWA', 'NLOWB'):
        which = {'NLOW': 'both', 'NLOWA': 'atoms', 'NLOWB': 'bot'}[colname]
        sels = []
        for p in cand:
            for c in cand:
                if p == c: continue
                for s0 in tops(p, c, which):
                    g = V('nlow', p, c, s0); sels.append(g)
                    add([-g, s(p)]); add([-g, s(c)]); add([-g, E(p, c)]); add([-g, NL(p, c)])
                    for T in range(n): add([-g, -LT(p, T), -LT(c, T), -TleJ(T), -Fle(s0, T, T)])
        add(sels)
    if 'JOUT' in flags:  # outputs at T = J itself (no prefixedness asked): c <= F(t,J) v t at every hinge item
        for p in cand:
            for c in cand:
                if p == c: continue
                for t in atoms:
                    if not (le[t][p] and le[t][c]): continue
                    for z in range(n):
                        if not le[c][z]: continue
                        add([-s(p), -s(c), -E(p, c), -NL(p, c), -j(z)] + [f(t, z, v) for v in range(n) if le[c][JN[v][t]]])
    if colname == 'NJOUT':
        sels = []
        for p in cand:
            for c in cand:
                if p == c: continue
                for t in atoms:
                    if not (le[t][p] and le[t][c]): continue
                    g = V('njo', p, c, t); sels.append(g)
                    add([-g, s(p)]); add([-g, s(c)]); add([-g, E(p, c)]); add([-g, NL(p, c)])
                    for z in range(n):
                        for v in range(n):
                            if le[c][JN[v][t]]: add([-g, -j(z), -f(t, z, v)])
        add(sels)
    if colname == 'NPJ':   # F(bot,J) !<= J
        for z in range(n): add([-j(z), -Fle(bot, z, z)])
    if 'PJ' in flags:
        for z in range(n): add([-j(z), Fle(bot, z, z)])
    if 'A3' in flags:      # some row of S has at least three atoms below it
        add([s(q) for q in cand if sum(1 for t in atoms if le[t][q]) >= 3])
    if 'SRC' in flags:     # some row of S has no S-predecessor (a source row)
        gs = []
        for c in cand:
            g = V('src', c); gs.append(g); add([-g, s(c)])
            for p in cand:
                if p != c: add([-g, -s(p), -E(p, c)])
        add(gs)
    X = lambda x: V('X', x)
    if colname == 'NBJ':
        add([X(x) for x in range(n)])
        for a, b in itertools.combinations(range(n), 2): add([-X(a), -X(b)])
        for x in range(n):
            for z in range(n):
                add([-X(x), -j(z), Fle(x, z, x)])
                if le[z][x]: add([-X(x), -j(z)])
    print(f'# vars={pool.top} clauses={len(cl)}', flush=True)
    t0 = time.time()
    sol = Cadical153(bootstrap_with=cl)
    ok = sol.solve()
    dt = time.time() - t0
    if not ok:
        print(f'RESULT UNSAT ({colname}, flags {sorted(flags)}) {dt:.1f}s', flush=True); return
    mdl = set(l for l in sol.get_model() if l > 0)
    F = [[next(v for v in range(n) if f(x, y, v) in mdl) for y in range(n)] for x in range(n)]
    S = [q for q in cand if s(q) in mdl]
    if colname == 'NONE':
        w = bf_world(sets, F, S)
        print(f'RESULT SAT (NONE, flags {sorted(flags)}) {dt:.1f}s S={S} bf429={w}', flush=True)
        ok_w = w['cycle_set'] and (('HU1' not in flags) or w['HU1']) and (('HU0' not in flags) or w['HU0']) \
            and (('TIGHT' not in flags) or w['R3tight']) and (('T2' not in flags) or w['R2tight'])
        print('REPLAY', 'OK' if ok_w else 'MISMATCH', flush=True)
        if out: json.dump(dict(sets=sets, F=F, k=2, S=S, source=f'direct429 enc429 {lat} {sorted(flags)} NONE'), open(out, 'w'))
        return
    xs = [x for x in range(n) if X(x) in mdl]
    rec = dict(sets=sets, F=F, k=2, S=S, x=xs, source=f'brief410 enc410 {lat} {sorted(flags)} {colname}')
    # replay by brute force
    M = Model(rec)
    J = M.J()
    rep = dict(S_ok=M.S_ok(), J=J, hJ=M.h[J], top=M.top, HU0=M.HU0(), HO=M.HO_all(), HOU=M.HO_U(),
               bJ=M.b(J), BJ=M.BJ(), x=xs, x_prefixed=[M.le[M.F[x][J]][x] and not M.le[J][x] for x in xs])
    edge_atoms = sorted({t for (p, c) in M.edges() for t in M.atoms() if M.le[t][p] and M.le[t][c]})
    trace = sorted({t for t in M.atoms() if any(M.le[t][c] for c in S)})
    rep['EHT'] = all(M.HT(t) for t in edge_atoms); rep['THT'] = all(M.HT(t) for t in trace)
    from oa410 import closed_one_atom
    rep['OAF'] = not closed_one_atom(M, S)
    rep['JOUT'] = all(M.le[c][M.join(M.F[t][J], t)] for (p, c, t, U) in M.hinge_items())
    rep['LOWA'] = all(M.le[U][J] for (p, c, t, U) in M.hinge_items())
    rep['change_edges'] = [(p, c) for (p, c) in M.edges() if M.meet(p, c) == M.bot]
    rep['edges'] = M.edges(); rep['lines'] = {c: M.lam(c) for c in S}
    print(f'RESULT SAT ({colname}, flags {sorted(flags)}) {dt:.1f}s S={S} replay={rep}', flush=True)
    ok_rep = rep['S_ok'] and (('HU0' not in flags) or rep['HU0']) and (('HO' not in flags) or rep['HO']) \
        and (('EHT' not in flags) or rep['EHT']) and (('THT' not in flags) or rep['THT']) and \
        (colname != 'NBJ' or (not rep['BJ'] and all(rep['x_prefixed']))) and \
        (('OAF' not in flags) or rep['OAF']) and (('JOUT' not in flags) or rep['JOUT']) and \
        (colname != 'NJOUT' or not rep['JOUT']) and (colname != 'NLOWA' or not rep['LOWA'])
    print('REPLAY', 'OK' if ok_rep else 'MISMATCH', flush=True)
    if out: json.dump(rec, open(out, 'w'))

if __name__ == '__main__':
    main()
