"""§34.3z³⁷⁴ tg5.py = tg4.py + FB (no triple; HT-up at t ONLY at high columns above a FLAT cycle line, F(t, λ) <= t; SAT refutes FlatLineGap) and FR (mutant: only above a NON-flat cycle line)."""
"""§34.3z³⁷³ verdict: tg4.py = tg3.py + columns for brief run 47's PeakSink, written from the brief's definitions
(not from ej373). Over a chordless depth-2 m-cycle (t one-hot, the exact meet) with LH (no high y above some cycle line
with F(t,y) <= t), triples allowed:
  T  = least F(t,-)-prefixed element above all lines (one-hot TP, leastness by clauses), U_i likewise above λ_i, λ_{i+1};
  D  = F(t,T) v t; a D-row is z_i <= D;
  Ω+_i = {w : λ_i <= w <= U_i, h w >= k+2, F(t,w) <= λ_i}, Ω-_i the same with U_{i-1};
  PEAK(l): z_l, z_{l+1} not D-rows and no w in Ω-_l ∪ Ω+_l with F(t,w) <= em_l;
  SINK(j): z_j not a D-row, em_{j-1} = em_j, and some w in Ω-_j with F(t,w) <= em_j.
  KHm  hypothesis only (an LH cycle exists)
  KSm  #PEAK >= #SINK + 2                       SAT refutes PeakSink(k)
  KMm  mutant: #PEAK >= #SINK + 1               SAT refutes "PEAK <= SINK"
Replay: own brute force (least prefixed points by iteration from the join of the generators), asserting the column.
"""
"""§34.3z³⁷² direct: tg3.py = tg2.py + JG (no triple; HT at t ONLY at joins lam(z_i) v lam(z_{i+1}) of consecutive cycle lines, h >= k+2) and JH (same, joins of height exactly k+2); LB (no triple; HT at t only at high columns above some cycle line). SAT refutes JoinGap / JoinGap2; mutant TN (no HT).
§34.3z³⁷¹ direct: tg2.py = verdict370/tg.py + columns for FlatTriple's sub-statements (same cycle encoding:
induced chordless m-cycle of height-k exit-up rows, t one-hot at height k-2 = the exact meet).
  AF  HT-up at t, and some cycle line λ_c NOT flat over t (F(t, λ_c) ≰ t)   SAT refutes AllFlat(k)
  AN  mutant of AF: the same with no HT at t
  TE  HT-up at t, and no triple (em_i != em_{i+1} for every i)             SAT refutes TripleExists(k)
  TN  mutant of TE: the same with no HT at t
  FE  HT-up at t, and a free edge (em_i = t for some i)                     SAT refutes NoFree(k)
  FN  mutant of FE: the same with no HT at t
  PT  HT-up at t, a triple x = em_i = em_{i+1}, and F(x, d_b) ≰ x for b = z_{i+1} and d_b its last descent point of
      height >= k+2 (the one before λ_b)                                    SAT refutes PenultTriple(k)
  PM  mutant of PT: the same at ANY edge meet x = em_i (b = z_{i+1}) instead of a triple
  JJ  HT-up at t, and a run of length >= 2 ending at row z_{i+2} (em_i = em_{i+1} = x != em_{i+2}) with
      F(x, λ_{z_{i+1}} ⊔ λ_{z_{i+2}}) ≰ x                                   SAT refutes EndJoin(k)
  JM  mutant of JJ: the same at the end of a run of length 1 (em_i != em_{i+1} = x != em_{i+2})
"""
"""§34.3z³⁷⁰ verdict: tg.py = direct369/cc7.py + columns for brief run 46's TripleGap, written from the statement.
Column XXm (m = cycle length): positions P(i,q), i < m, one height-k row each, all distinct; z_i -> z_{i+1} an exit-up
edge (cc5's E: e <= λ_c, λ_e != λ_c, both rows q < λ_q); no other edge among the z_i (chordless = induced); a selected
t (one-hot) of height k-2 below every z_i, and no element of height k-1 below every z_i (so ⨅Z = t, depth 2).
Edge meets em_i = z_i ⊓ z_{i+1}; a triple is x = em_i = em_{i+1}. HT-up at x: no y >= x, h y >= k+2, F(x,y) <= x.
  TG  HT-up at t and at every triple            SAT refutes TripleGap(k) (length m)
  EG  HT-up at t and at every edge meet         SAT refutes EdgeGap(k)
  M3  HT-up at t and at every NON-triple edge meet (mutant; depth 2 is forced by the encoding)
  M1  HT-up at t only (mutant)
  M0  no HT at all (existence check)
World 'none' (no other HT). Replay: brute-force enumeration of chordless m-cycles of exit-up edges with these properties.
"""
"""§34.3z³⁶⁹: cc7.py = cc5.py + world flag RUj (only with column CYd): HT at every s above the selected atom with
h s <= j, at every high column B >= s (h B >= k+2). Tests the LevelTransfer reduction: a cycle above atom t is excluded
by HT on [t, ⊤] alone. SAT = some atom t has a cycle of height-k exit rows above it AND HT holds at s in [t,⊤], h s <= j."""
"""§34.3z³⁶⁷: cc5.py = cc4.py + columns CYd (a cycle whose rows all lie above one atom, i.e. meet ≠ ⊥: SAT refutes
MaxDepth), CYb (a cycle S with no height-k bridge r ≤ λ_q for q ∈ S: SAT refutes CycleBridge) and CYm (mutant of CYb:
only height-(k+1) bridges forbidden). Bridge: F(⊥,r) = ⊥ and F(r,⊤) = ⊤.
§34.3z³⁶⁶: cc4.py = cc3.py + world flags THj / TLj (no r in R_j with h r >= k / h r <= k-1 and F(r,⊤) = ⊤);
BJ0: no r of height k with F(⊥,r) = ⊥ and F(r,⊤) = ⊤ (a height-k bridge; no stage).
§34.3z³⁶⁴: cc3.py = cc2.py + world flag TKj (HT on the STAGE R_j) and selector `only i,j,...`.
Stages encoded independently of ex5/ex7: pre(x,y) = OR_{w<=x} f(x,y,w) (one-hot); N(y,u) <= exists x<=u pre(x,y)
(b y <= u); Q(x,u) <= exists y>=u, u... post(x,y)=U(x,y,y) (u <= a x); R_{i+1} forced by R_i, a(R_i), b^-1(R_i)
(one-directional implications: a real model satisfies them exactly, so UNSAT is sound; SAT is replayed with exact
stages).
§34.3z³⁵⁶ (direct round): cc2.py, a SECOND, self-contained encoding of CycCover (independent of direct355/ex4.py).
Encoding: F one-hot f(x, y, w) with a down-set shadow U(x, y, v) <=> v <= F(x, y); monotonicity on covers of x and of y
via U. Descent of row x from top: one-hot d(x, i, v), d(x, i+1) = F(x, d(x, i)). First landing LAND(x, z): z = d(x, i),
h z <= k+1, and d(x, i-1) has height > k+1. Rows: height-k q with a first landing z > q. Edge c -> e: both rows,
e <= lambda_c, lambda_e != lambda_c. World (flags): HTj = for every x with h x <= j and y with h y >= k+2,
F(x, y) not <= x; 'none' = no world.
Columns (SAT = a model in which ...):
  CC   the rows carry a cycle (nonempty S, every point with a successor in S) AND for every s of height k-1 the edge
       relation on the rows above s is ACYCLIC, certified by a strict order B(s, a, b) (irreflexive, transitive,
       containing every edge above s)                                     SAT refutes CycCover
  CY   mutant: the rows carry a cycle (acyclicity certificate dropped)
  CCt  CC with the cycle required inside a single simple cycle through positions? no: CC + every point of S also has
       a predecessor in S (as in TightCycle.noClosedCycleK)
Every SAT model is replayed by brute force (monotonicity, descents, landings, edges, cycles, acyclicity above every s).
usage: python3 cc2.py k COLS WORLD CORPUS... [part i n]"""
import sys, json, time, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from pysat.solvers import Cadical153
from tight_probe import lattices
argv = sys.argv[1:]; k = int(argv[0]); COLS = argv[1].split(','); WORLD = argv[2]; rest = argv[3:]
part = None
if 'part' in rest:
    j = rest.index('part'); part = (int(rest[j + 1]), int(rest[j + 2])); rest = rest[:j] + rest[j + 3:]
ONLY = None
if 'only' in rest:
    j = rest.index('only'); ONLY = set(int(t) for t in rest[j + 1].split(',')); rest = rest[:j] + rest[j + 2:]
print('k', k, 'cols', COLS, 'world', WORLD, 'corpus', rest, 'part', part, '| SAT of CC refutes CycCover; CY = a cycle exists', flush=True)

def solve(L, col):
    n = L.n; le = L.le; h = L.rank; top = L.top; H = L.height
    ids = {}; S = Cadical153(); add = S.add_clause
    def v(*key):
        if key not in ids: ids[key] = len(ids) + 1
        return ids[key]
    def iff_or(o, ls): add([-o] + ls); [add([o, -l]) for l in ls]
    def iff_and(o, ls): add([o] + [-l for l in ls]); [add([-o, l]) for l in ls]
    f = lambda x, y, w: v('f', x, y, w); U = lambda x, y, w: v('U', x, y, w)
    for x in range(n):
        for y in range(n):
            add([f(x, y, w) for w in range(n)])
            for w in range(n):
                for w2 in range(w + 1, n): add([-f(x, y, w), -f(x, y, w2)])
            for u in range(n): iff_or(U(x, y, u), [f(x, y, w) for w in range(n) if le[u][w]])
    up = L.covers_up
    for x in range(n):
        for y in range(n):
            for u in range(n):
                for x2 in up[x]: add([-U(x, y, u), U(x2, y, u)])
                for y2 in up[y]: add([-U(x, y, u), U(x, y2, u)])
    WF = WORLD.split('+')
    if any(w[:2] in ('TK', 'TO', 'TH', 'TL') for w in WF):
        j = max(int(w[2:]) for w in WF if w[:2] in ('TK', 'TO', 'TH', 'TL'))
        pre = lambda x, y: v('pre', x, y)
        for x in range(n):
            for y in range(n): iff_or(pre(x, y), [f(x, y, w) for w in range(n) if le[w][x]])
        N = lambda y, u: v('N', y, u); Q = lambda x, u: v('Q', x, u)
        for y in range(n):
            for u in range(n):
                for x in range(n):
                    if le[x][u]: add([-pre(x, y), N(y, u)])
        for x in range(n):
            for u in range(n):
                for y in range(n):
                    if le[u][y]: add([-U(x, y, y), Q(x, u)])
        R = lambda i, w: v('R', i, w)
        add([R(0, 0)])
        for i in range(j):
            for w in range(n):
                add([-R(i, w), R(i + 1, w)])
                for w2 in L.covers_dn[w]: add([-R(i + 1, w), R(i + 1, w2)])
                for x in range(n): add([-R(i, x), -Q(x, w), R(i + 1, w)])
                for y in range(n):
                    if le[w][y]:
                        for u in range(n): add([-R(i, u), -N(y, u), R(i + 1, w)])
        for w0 in WF:
            jj = int(w0[2:])
            if w0[:2] == 'TO': add([-R(jj, top)])
            if w0[:2] in ('TH', 'TL'):
                for r in range(n):
                    if (h[r] >= k) == (w0[:2] == 'TH'): add([-R(jj, r), -f(r, top, top)])
            if w0[:2] == 'TK':
                for x in range(n):
                    for y in range(n):
                        if h[y] >= k + 2: add([-R(jj, x), -pre(x, y)])
    for w0 in WF:
        if w0[:2] == 'BJ':
            for r in range(n):
                if h[r] == k: add([-f(0, r, 0), -f(r, top, top)])
        if w0[:2] == 'HU':
            jj = int(w0[2:])
            for x in range(n):
                if h[x] > jj: continue
                for y in range(n):
                    if h[y] >= k + 2 and le[x][y]:
                        for w in range(n):
                            if le[w][x]: add([-f(x, y, w)])
    if WF[0][:2] in ('TK', 'TO', 'HU', 'TH', 'TL', 'BJ', 'RU'): pass
    elif WORLD.startswith('HT'):
        j = int(WORLD[2:])
        for x in range(n):
            if h[x] > j: continue
            for y in range(n):
                if h[y] >= k + 2:
                    for w in range(n):
                        if le[w][x]: add([-f(x, y, w)])
    else: assert WORLD == 'none'
    NI = H + 2; d = lambda x, i, u: v('d', x, i, u)
    rowsk = [q for q in range(n) if h[q] == k]
    lows = [z for z in range(n) if h[z] <= k + 1]
    def LAND(x, z): return v('LAND', x, z)
    for x in rowsk:
        add([d(x, 0, top)]); [add([-d(x, 0, u)]) for u in range(n) if u != top]
        for i in range(NI):
            for u in range(n):
                for w in range(n): add([-d(x, i, u), -f(x, u, w), d(x, i + 1, w)])
            for u in range(n):
                for w in range(u + 1, n): add([-d(x, i + 1, u), -d(x, i + 1, w)])
        for z in lows:
            ts = []
            for i in range(1, NI + 1):
                t = v('LT', x, z, i); ts.append(t)
                iff_and(t, [d(x, i, z)] + [-d(x, i - 1, u) for u in lows])
            iff_or(LAND(x, z), ts)
    X = {}
    for q in rowsk:
        X[q] = v('X', q); iff_or(X[q], [LAND(q, z) for z in lows if le[q][z] and z != q])
    def E(c, e):
        key = ('E', c, e)
        if key in ids: return ids[key]
        o = v(*key); ts = []
        for z in lows:
            if le[e][z]:
                t = v('Ez', c, e, z); iff_and(t, [LAND(c, z), -LAND(e, z)]); ts.append(t)
        oz = v('Eo', c, e); iff_or(oz, ts); iff_and(o, [X[c], X[e], oz]); return o
    Sm = lambda q: v('S', q)
    if col[:2] not in ('TG', 'EG', 'M3', 'M1', 'M0', 'AF', 'AN', 'TE', 'TN', 'FE', 'FN', 'PT', 'PM', 'JJ', 'JM', 'JG', 'JH', 'LB'): add([Sm(q) for q in rowsk])
    for q in rowsk:
        if col[:2] in ('TG', 'EG', 'M3', 'M1', 'M0', 'AF', 'AN', 'TE', 'TN', 'FE', 'FN', 'PT', 'PM', 'JJ', 'JM', 'JG', 'JH', 'LB'): break
        add([-Sm(q)] + [v('So', q, e) for e in rowsk if e != q])
        for e in rowsk:
            if e != q: iff_and(v('So', q, e), [Sm(e), E(q, e)])
        if col == 'CCt':
            add([-Sm(q)] + [v('Si', q, p) for p in rowsk if p != q])
            for p in rowsk:
                if p != q: iff_and(v('Si', q, p), [Sm(p), E(p, q)])
    if col == 'CYd':
        atoms = [a0 for a0 in range(n) if h[a0] == 1]
        add([v('At', a0) for a0 in atoms])
        for w0 in WORLD.split('+'):
            if w0[:2] != 'RU': continue
            jj = int(w0[2:])
            for a0 in atoms:
                for x in range(n):
                    if not le[a0][x] or h[x] > jj: continue
                    for y in range(n):
                        if h[y] >= k + 2 and le[x][y]:
                            for w in range(n):
                                if le[w][x]: add([-v('At', a0), -f(x, y, w)])
        for a0 in atoms:
            for q in rowsk:
                if not le[a0][q]: add([-v('At', a0), -Sm(q)])
    if col in ('CYb', 'CYm'):
        hb = k if col == 'CYb' else k + 1
        for q in rowsk:
            for z in lows:
                if not le[q][z] or z == q: continue
                for r in range(n):
                    if h[r] == hb and le[r][z]: add([-Sm(q), -LAND(q, z), -f(0, r, 0), -f(r, top, top)])
    if col in ('CC', 'CCt'):
        for s0 in range(n):
            if h[s0] != k - 1: continue
            A = [q for q in rowsk if le[s0][q]]
            B = lambda a, b: v('B', s0, a, b)
            for a in A:
                add([-B(a, a)])
                for b in A:
                    if a != b: add([-E(a, b), B(a, b)])
                    for c in A: add([-B(a, b), -B(b, c), B(a, c)])
    if col[:2] in ('TG', 'EG', 'M3', 'M1', 'M0', 'AF', 'AN', 'TE', 'TN', 'FE', 'FN', 'PT', 'PM', 'JJ', 'JM', 'JG', 'JH', 'LB', 'KH', 'KS', 'KM', 'FB', 'FR', 'P3', 'P2'):
        m = int(col[2:]); P = lambda i, q: v('P', i, q)
        for i in range(m):
            add([P(i, q) for q in rowsk])
            for a in range(len(rowsk)):
                for b in range(a + 1, len(rowsk)): add([-P(i, rowsk[a]), -P(i, rowsk[b])])
        for q in rowsk:
            for i in range(m):
                for j in range(i + 1, m): add([-P(i, q), -P(j, q)])
        for i in range(m):
            for j in range(m):
                if i == j: continue
                for q in rowsk:
                    for r in rowsk:
                        if q == r: continue
                        if j == (i + 1) % m: add([-P(i, q), -P(j, r), E(q, r)])
                        else: add([-P(i, q), -P(j, r), -E(q, r)])
        tset = [t for t in range(n) if h[t] == k - 2]
        T = lambda t: v('T', t); add([T(t) for t in tset])
        for t in tset:
            for i in range(m):
                for q in rowsk:
                    if not le[t][q]: add([-T(t), -P(i, q)])
        for x in range(n):
            if h[x] != k - 1: continue
            add([v('nUp', i, x) for i in range(m)])
            for i in range(m):
                iff_or(v('Up', i, x), [P(i, q) for q in rowsk if le[x][q]]); add([v('nUp', i, x), v('Up', i, x)]); add([-v('nUp', i, x), -v('Up', i, x)])
        EM = lambda i, x: v('EM', i, x)
        for i in range(m):
            j = (i + 1) % m
            for x in range(n):
                iff_or(EM(i, x), [v('EMqr', i, q, r) for q in rowsk for r in rowsk if q != r and L.meet[q][r] == x])
            for q in rowsk:
                for r in rowsk:
                    if q != r: iff_and(v('EMqr', i, q, r), [P(i, q), P(j, r)])
        def noHT(x, lit):
            for y in range(n):
                if h[y] >= k + 2 and le[x][y]:
                    for w in range(n):
                        if le[w][x]: add([-lit, -f(x, y, w)])
        for t in tset:
            if col[:2] not in ('M0', 'AN', 'TN', 'FN', 'JG', 'JH', 'LB', 'KH', 'KS', 'KM', 'FB', 'FR', 'P3', 'P2'): noHT(t, T(t))
        if col[:2] in ('FB', 'FR'):
            lz = [z for z in range(n) if h[z] == k + 1]
            for i in range(m):
                for z in lz:
                    iff_or(v('LP', i, z), [v('LPq', i, q, z) for q in rowsk])
                    for q in rowsk: iff_and(v('LPq', i, q, z), [P(i, q), LAND(q, z)])
            for t in tset:
                for z in lz:
                    if le[t][z]: iff_or(v('FLt', t, z), [f(t, z, w) for w in range(n) if le[w][t]])
                for y in range(n):
                    if h[y] < k + 2 or not le[t][y]: continue
                    gs = []
                    for i in range(m):
                        for z in lz:
                            if le[z][y] and le[t][z]:
                                g = v('FBg', t, i, z, y); iff_and(g, [v('LP', i, z), v('FLt', t, z) if col[:2] == 'FB' else -v('FLt', t, z)]); gs.append(g)
                    a = v('FBa', t, y); iff_or(a, gs)
                    for w in range(n):
                        if le[w][t]: add([-T(t), -a, -f(t, y, w)])
        if col[:2] in ('JG', 'JH', 'LB'):
            lz = [z for z in range(n) if h[z] == k + 1]
            for i in range(m):
                for z in lz:
                    iff_or(v('LP', i, z), [v('LPq', i, q, z) for q in rowsk])
                    for q in rowsk: iff_and(v('LPq', i, q, z), [P(i, q), LAND(q, z)])
            for y in (range(n) if col[:2] == 'LB' else []):
                if h[y] < k + 2: continue
                iff_or(v('Ab', y), [v('LP', i, z) for i in range(m) for z in lz if le[z][y]])
                for t in tset:
                    if le[t][y]:
                        for w in range(n):
                            if le[w][t]: add([-T(t), -v('Ab', y), -f(t, y, w)])
            for i in (range(m) if col[:2] != 'LB' else []):
                for z1 in lz:
                    for z2 in lz:
                        y = L.join[z1][z2]
                        if z1 == z2 or h[y] < k + 2 or (col[:2] == 'JH' and h[y] != k + 2): continue
                        for t in tset:
                            if not le[t][y]: continue
                            for w in range(n):
                                if le[w][t]: add([-T(t), -v('LP', i, z1), -v('LP', (i + 1) % m, z2), -f(t, y, w)])
        if col[:2] in ('KH', 'KS', 'KM', 'P3', 'P2'):
            lz = [z for z in range(n) if h[z] == k + 1]
            nx = lambda i: (i + 1) % m; pv = lambda i: (i - 1) % m
            def amo(ls):
                for a in range(len(ls)):
                    for b in range(a + 1, len(ls)): add([-ls[a], -ls[b]])
            for i in range(m):
                for z in lz:
                    iff_or(v('LP', i, z), [v('LPq', i, q, z) for q in rowsk])
                    for q in rowsk: iff_and(v('LPq', i, q, z), [P(i, q), LAND(q, z)])
                for y in range(n): iff_or(v('AL', i, y), [v('LP', i, z) for z in lz if le[z][y]])
                for x in range(n): iff_or(v('LGe', i, x), [v('LP', i, z) for z in lz if le[x][z]])
            for y in range(n):
                if h[y] < k + 2: continue
                iff_or(v('Ab', y), [v('AL', i, y) for i in range(m)])
                for t in tset:
                    for w in range(n):
                        if le[w][t]: add([-T(t), -v('Ab', y), -f(t, y, w)])
            G = lambda y, w: v('G', y, w)
            for y in range(n):
                for w in range(n):
                    for t in tset: add([-T(t), -f(t, y, w), G(y, w)]); add([-T(t), f(t, y, w), -G(y, w)])
                iff_or(v('pre', y), [G(y, w) for w in range(n) if le[w][y]])
            def least(tag, gens):
                for y in range(n): iff_and(v(tag + 'A', y), [v('AL', i, y) for i in gens])
                add([v(tag, y) for y in range(n)]); amo([v(tag, y) for y in range(n)])
                for y in range(n):
                    add([-v(tag, y), v(tag + 'A', y)]); add([-v(tag, y), v('pre', y)])
                    for E in range(n):
                        if not le[y][E]: add([-v(tag, y), -v(tag + 'A', E), -v('pre', E)])
            least('TP', range(m))
            for i in range(m):
                least('UP%d' % i, [i, nx(i)])
                for w in range(n): iff_or(v('Ule', i, w), [v('UP%d' % i, y) for y in range(n) if le[w][y]])
            for y in range(n):
                for w in range(n): add([-v('TP', y), -G(y, w), v('GT', w)]); add([-v('TP', y), G(y, w), -v('GT', w)])
            for w in range(n):
                for t in tset: add([-v('GT', w), -T(t), v('DD', L.join[w][t])])
            amo([v('DD', d0) for d0 in range(n)])
            for x in range(n): iff_or(v('Dle', x), [v('DD', d0) for d0 in range(n) if le[x][d0]])
            for i in range(m):
                for q in rowsk: iff_and(v('DRq', i, q), [P(i, q), v('Dle', q)])
                iff_or(v('Drow', i), [v('DRq', i, q) for q in rowsk])
                for x in range(n): iff_or(v('EMge', i, x), [EM(i, x2) for x2 in range(n) if le[x][x2]])
                for w in range(n):
                    if h[w] < k + 2: continue
                    for x in range(n):
                        iff_and(v('PLv', i, w, x), [G(w, x), v('LGe', i, x)])
                        iff_and(v('PEv', i, w, x), [G(w, x), v('EMge', i, x)])
                    iff_or(v('PL', i, w), [v('PLv', i, w, x) for x in range(n)])
                    iff_or(v('PE', i, w), [v('PEv', i, w, x) for x in range(n)])
                    iff_and(v('Om+', i, w), [v('AL', i, w), v('Ule', i, w), v('PL', i, w)])
                    iff_and(v('Om-', i, w), [v('AL', i, w), v('Ule', pv(i), w), v('PL', i, w)])
                    iff_and(v('Hp', i, w), [v('Om+', i, w), v('PE', i, w)])
                    iff_and(v('Hm', i, w), [v('Om-', i, w), v('PE', i, w)])
            hw = [w for w in range(n) if h[w] >= k + 2]
            for i in range(m):
                iff_or(v('hit', i), [v('Hp', i, w) for w in hw] + [v('Hm', i, w) for w in hw])
                iff_and(v('PEAK', i), [-v('Drow', i), -v('Drow', nx(i)), -v('hit', i)])
                for x in range(n): iff_and(v('Trj', i, x), [EM(pv(i), x), EM(i, x)])
                iff_or(v('tri', i), [v('Trj', i, x) for x in range(n)])
                iff_or(v('sh', i), [v('Hm', i, w) for w in hw])
                iff_and(v('SINK', i), [-v('Drow', i), v('tri', i), v('sh', i)])
            def counter(tag, xs):
                c = lambda i, j: v(tag, i, j)
                for i in range(len(xs) + 1):
                    add([c(i, 0)])
                    for j in range(1, m + 3):
                        if i == 0: add([-c(0, j)]); continue
                        a = v(tag + 'a', i, j); iff_and(a, [xs[i - 1], c(i - 1, j - 1)])
                        iff_or(c(i, j), [c(i - 1, j), a])
                return lambda j: c(len(xs), j)
            if col[:2] in ('P3', 'P2'):
                pk = counter('cP', [v('PEAK', i) for i in range(m)]); add([pk(3 if col[:2] == 'P3' else 2)])
            if col[:2] in ('KS', 'KM'):
                pk = counter('cP', [v('PEAK', i) for i in range(m)]); sk = counter('cS', [v('SINK', i) for i in range(m)])
                d0 = 2 if col[:2] == 'KS' else 1
                for s0 in range(m + 1):
                    if s0 + d0 <= m + 2: add([-sk(s0), sk(s0 + 1), pk(s0 + d0)])
                    else: add([-sk(s0), sk(s0 + 1)])
        if col[:2] in ('AF', 'AN'):
            gs = []
            for i in range(m):
                for z in range(n):
                    if h[z] > k + 1: continue
                    g = v('G', i, z); gs.append(g)
                    for q in rowsk: add([-g, -P(i, q), LAND(q, z)])
                    for t in tset:
                        for w in range(n):
                            if le[w][t]: add([-g, -T(t), -f(t, z, w)])
            add(gs)
        if col[:2] in ('PT', 'PM', 'JJ', 'JM'):
            def PEN(q, y):
                key = ('PEN', q, y)
                if key not in ids:
                    ts = []
                    for ii in range(1, NI + 1):
                        for z in lows:
                            g = v('PTz', q, y, ii, z); iff_and(g, [d(q, ii - 1, y), v('LT', q, z, ii)]); ts.append(g)
                    iff_or(v(*key), ts)
                return ids[key]
            ws = []
            for i in range(m):
                for x in range(n):
                    if h[x] != k - 1: continue
                    cond = v('Tr', i, x) if col[:2] == 'PT' else EM(i, x)
                    for b in rowsk:
                        if not le[x][b]: continue
                        for y in range(n):
                            if h[y] < k + 2: continue
                            g = v('W', i, x, b, y); ws.append(g)
                            add([-g, cond]); add([-g, P((i + 1) % m, b)]); add([-g, PEN(b, y)])
                            for w in range(n):
                                if le[w][x]: add([-g, -f(x, y, w)])
            add(ws)
        if col[:2] in ('JJ', 'JM'):
            LP = lambda i, z: v('LP', i, z)
            for i in range(m):
                for z in lows:
                    for q in rowsk: add([-P(i, q), -LAND(q, z), LP(i, z)]); add([-LP(i, z), -P(i, q), LAND(q, z)])
            ws = []
            for i in range(m):
                i1, i2 = (i + 1) % m, (i + 2) % m
                for x in range(n):
                    if h[x] != k - 1: continue
                    for z1 in lows:
                        for z2 in lows:
                            if h[z1] != k + 1 or h[z2] != k + 1 or z1 == z2: continue
                            y = L.join[z1][z2]
                            g = v('JW', i, x, z1, z2); ws.append(g)
                            add([-g, EM(i1, x)]); add([-g, -EM(i2, x)]); add([-g, (EM(i, x) if col[:2] == 'JJ' else -EM(i, x))])
                            add([-g, LP(i1, z1)]); add([-g, LP(i2, z2)])
                            for w in range(n):
                                if le[w][x]: add([-g, -f(x, y, w)])
            add(ws)
        if col[:2] in ('FE', 'FN'):
            fs = []
            for i in range(m):
                for t in tset:
                    g = v('FEi', i, t); iff_and(g, [EM(i, t), T(t)]); fs.append(g)
            add(fs)
        for i in range(m):
            for x in range(n):
                if col[:2] == 'EG': noHT(x, EM(i, x))
                tr = v('Tr', i, x); iff_and(tr, [EM(i, x), EM((i + 1) % m, x)])
                if col[:2] == 'TG': noHT(x, tr)
                if col[:2] in ('TE', 'TN', 'JG', 'JH', 'LB', 'FB', 'FR'): add([-tr])
                if col[:2] == 'M3':
                    nt = v('NT', i, x); iff_and(nt, [EM(i, x), -EM((i + 1) % m, x), -EM((i - 1) % m, x)]); noHT(x, nt)
    if not S.solve(): return None
    m = set(l for l in S.get_model() if l > 0)
    F = [[next(w for w in range(n) if ids[('f', x, y, w)] in m) for y in range(n)] for x in range(n)]
    return F

def replay(L, F, col):
    n = L.n; le = L.le; h = L.rank; top = L.top
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n): assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'monotone'
    WF = WORLD.split('+')
    if any(w[:2] in ('TK', 'TO', 'TH', 'TL') for w in WF):
        j = max(int(w[2:]) for w in WF if w[:2] in ('TK', 'TO', 'TH', 'TL'))
        def a(x):
            u = top
            while F[x][u] != u: u = F[x][u]
            return u
        def b(y):
            u = 0
            while F[u][y] != u: u = F[u][y]
            return u
        A = [a(x) for x in range(n)]; Bb = [b(y) for y in range(n)]
        Rs = [{0}]
        for _ in range(j):
            D = Rs[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if Bb[y] in D}
            Rs.append({w for w in range(n) if any(le[w][g] for g in gen)})
        for w0 in WF:
            jj = int(w0[2:])
            if w0[:2] == 'TK': assert all(not le[F[x][y]][x] for x in Rs[jj] for y in range(n) if h[y] >= k + 2), 'TK'
            if w0[:2] == 'TO': assert top not in Rs[jj], 'TO'
            if w0[:2] in ('TH', 'TL'): assert not any(F[r][top] == top for r in Rs[jj] if (h[r] >= k) == (w0[:2] == 'TH')), w0
    for w0 in WF:
        if w0[:2] == 'BJ': assert not any(h[r] == k and F[0][r] == 0 and F[r][top] == top for r in range(n)), 'BJ'
        if w0[:2] == 'HU':
            assert all(not le[F[x][y]][x] for x in range(n) if h[x] <= int(w0[2:]) for y in range(n) if h[y] >= k + 2 and le[x][y]), 'HU'
    if WORLD.startswith('HT'):
        j = int(WORLD[2:])
        assert all(not le[F[x][y]][x] for x in range(n) if h[x] <= j for y in range(n) if h[y] >= k + 2), 'HT'
    def lam(x):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[x][u]
        return None
    Xs = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in Xs if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in Xs}
    def core(V):
        V = set(V)
        while True:
            T = {c for c in V if any(e in V for e in E[c])}
            if T == V: return V
            V = T
    if col[:2] in ('TG', 'EG', 'M3', 'M1', 'M0', 'AF', 'AN', 'TE', 'TN', 'FE', 'FN', 'PT', 'PM', 'JJ', 'JM', 'JG', 'JH', 'LB', 'KH', 'KS', 'KM', 'FB', 'FR', 'P3', 'P2'):
        m = int(col[2:]); Es = {(c, e) for c in Xs for e in E[c]}
        ht = lambda x: not any(le[x][y] and h[y] >= k + 2 and le[F[x][y]][x] for y in range(n))
        found = []
        def dfs(path):
            if found: return
            if len(path) == m:
                if (path[-1], path[0]) not in Es: return
                Z = path
                if any((Z[i], Z[j]) in Es for i in range(m) for j in range(m) if i != j and j != (i + 1) % m): return
                t = Z[0]
                for q in Z: t = L.meet[t][q]
                if h[t] != k - 2: return
                em = [L.meet[Z[i]][Z[(i + 1) % m]] for i in range(m)]
                tri = {em[i] for i in range(m) if em[i] == em[(i + 1) % m]}
                nontri = {em[i] for i in range(m) if em[i] != em[(i + 1) % m] and em[i] != em[(i - 1) % m]}
                need = (set() if col[:2] in ('M0', 'AN', 'TN', 'FN', 'JG', 'JH', 'LB', 'KH', 'KS', 'KM', 'FB', 'FR', 'P3', 'P2') else {t}) | ({'TG': tri, 'EG': set(em), 'M3': nontri}.get(col[:2], set()))
                def pen(b):
                    u = top; prev = None
                    while h[u] > k + 1: prev = u; u = F[b][u]
                    return prev
                def jjw(long_run):
                    for i in range(m):
                        x = em[(i + 1) % m]
                        if em[(i + 2) % m] == x or (em[i] == x) != long_run: continue
                        y = L.join[lam(Z[(i + 1) % m])][lam(Z[(i + 2) % m])]
                        if not le[F[x][y]][x]: return True
                    return False
                def ptw(any_edge):
                    for i in range(m):
                        x = em[i]
                        if not any_edge and x != em[(i + 1) % m]: continue
                        y = pen(Z[(i + 1) % m])
                        if y is not None and not le[F[x][y]][x]: return True
                    return False
                def kcount():
                    lm = [lam(c) for c in Z]
                    if any(le[F[t][y]][t] for y in range(n) if h[y] >= k + 2 and any(le[l0][y] for l0 in lm)): return None
                    def lpp(gs):
                        g0 = 0
                        for g in gs: g0 = L.join[g0][g]
                        x = g0
                        while True:
                            x2 = L.join[g0][F[t][x]]
                            if x2 == x: return x
                            x = x2
                    Tt = lpp(lm); assert le[F[t][Tt]][Tt]
                    assert all(Tt == y or not le[F[t][y]][y] or not all(le[l0][y] for l0 in lm) or le[Tt][y] for y in range(n))
                    Dd = L.join[F[t][Tt]][t]
                    Uu = [lpp([lm[i], lm[(i + 1) % m]]) for i in range(m)]
                    drow = [le[Z[i]][Dd] for i in range(m)]
                    def om(i, Ui):
                        return [w for w in range(n) if h[w] >= k + 2 and le[lm[i]][w] and le[w][Ui] and le[F[t][w]][lm[i]]]
                    omp = [om(i, Uu[i]) for i in range(m)]; omm = [om(i, Uu[(i - 1) % m]) for i in range(m)]
                    peak = [not drow[i] and not drow[(i + 1) % m] and not any(le[F[t][w]][em[i]] for w in omp[i] + omm[i]) for i in range(m)]
                    sink = [not drow[j] and em[(j - 1) % m] == em[j] and any(le[F[t][w]][em[j]] for w in omm[j]) for j in range(m)]
                    return sum(peak), sum(sink), drow
                extra = {'AF': lambda: any(not le[F[t][lam(c)]][t] for c in Z), 'TE': lambda: not tri, 'FE': lambda: t in em,
                         'PT': lambda: ptw(False), 'PM': lambda: ptw(True),
                         'JJ': lambda: jjw(True), 'JM': lambda: jjw(False),
                         'FB': lambda: not tri and all(not le[F[t][y]][t] for y in range(n) if h[y] >= k + 2 and any(le[lam(c)][y] and le[F[t][lam(c)]][t] for c in Z)), 'FR': lambda: not tri and all(not le[F[t][y]][t] for y in range(n) if h[y] >= k + 2 and any(le[lam(c)][y] and not le[F[t][lam(c)]][t] for c in Z)),
                         'P3': lambda: (lambda r: r is not None and r[0] >= 3)(kcount()), 'P2': lambda: (lambda r: r is not None and r[0] >= 2)(kcount()),
                         'KH': lambda: kcount() is not None, 'KS': lambda: (lambda r: r is not None and r[0] >= r[1] + 2)(kcount()), 'KM': lambda: (lambda r: r is not None and r[0] >= r[1] + 1)(kcount()),
                         'LB': lambda: not tri and all(not le[F[t][y]][t] for y in range(n) if h[y] >= k + 2 and any(le[lam(c)][y] for c in Z)),
                         'JG': lambda: not tri and all(not le[F[t][L.join[lam(Z[i])][lam(Z[(i + 1) % m])]]][t] for i in range(m) if h[L.join[lam(Z[i])][lam(Z[(i + 1) % m])]] >= k + 2 and (col[:2] == 'JG' or h[L.join[lam(Z[i])][lam(Z[(i + 1) % m])]] == k + 2))}
                ex = extra.get({'AF': 'AF', 'AN': 'AF', 'TE': 'TE', 'TN': 'TE', 'FE': 'FE', 'FN': 'FE', 'PT': 'PT', 'PM': 'PM', 'JJ': 'JJ', 'JM': 'JM', 'JG': 'JG', 'JH': 'JG', 'LB': 'LB', 'KH': 'KH', 'KS': 'KS', 'KM': 'KM', 'FB': 'FB', 'FR': 'FR', 'P3': 'P3', 'P2': 'P2'}.get(col[:2]), lambda: True)
                if all(ht(x) for x in need) and ex(): found.append((Z, t, em, kcount() if col[:2] in ('KH', 'KS', 'KM', 'P3', 'P2') else None))
                return
            for e in E[path[-1]]:
                if e not in path and (len(path) > 0 and e > path[0]): dfs(path + [e])
        for z0 in Xs: dfs([z0])
        assert found, 'replay: no qualifying chordless cycle'
        print('   replay', found[0], flush=True)
        return Xs, E
    assert core(Xs), 'cycle'
    RUj = [int(w0[2:]) for w0 in WORLD.split('+') if w0[:2] == 'RU']
    def ru_ok(a0): return all(not le[F[x][y]][x] for jj in RUj for x in range(n) if le[a0][x] and h[x] <= jj for y in range(n) if h[y] >= k + 2 and le[x][y])
    if col == 'CYd': assert any(core([q for q in Xs if le[a0][q]]) and ru_ok(a0) for a0 in range(n) if h[a0] == 1), 'cycle above an atom (with RU above it)'
    if col in ('CYb', 'CYm'):
        hb = k if col == 'CYb' else k + 1
        br = [r for r in range(n) if h[r] == hb and F[0][r] == 0 and F[r][top] == top]
        assert core([q for q in Xs if not any(le[r][lam(q)] for r in br)]), 'cycle with no bridge below its landings'
    if col in ('CC', 'CCt'):
        for s0 in range(n):
            if h[s0] == k - 1: assert not core([q for q in Xs if le[s0][q]]), ('acyclic above', s0)
    return Xs, E

T = collections.Counter(); models = []
for idx, L in enumerate(lattices(rest)):
    if part and idx % part[1] != part[0]: continue
    if ONLY is not None and idx not in ONLY: continue
    if L.height <= k + 1: continue
    line = []; t0 = time.time()
    for col in COLS:
        F = solve(L, col)
        if F is None: T[col, 'unsat'] += 1; line.append(f'{col}:unsat'); continue
        Xs, E = replay(L, F, col); T[col, 'SAT'] += 1; line.append(f'{col}:SAT(rows={Xs})')
        models.append(dict(col=col, idx=idx, sets=L.S, F=F, k=k))
    print(f'  #{idx} n={L.n} H={L.height} ' + ' '.join(line) + f' {time.time() - t0:.0f}s', flush=True)
print('TOTAL', dict(T), flush=True)
if models: json.dump(models, open('tg_' + '_'.join(COLS) + ('_o' + '-'.join(map(str, sorted(ONLY))) if ONLY else '') + f'_{k}_{WORLD}_' + '_'.join(rest[:5]) + (f'_p{part[0]}' if part else '') + '.json', 'w'))
