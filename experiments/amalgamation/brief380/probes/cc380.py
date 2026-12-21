"""brief380 cc380.py = direct379/cc19.py + columns BP2 / BP1 / HF / HF1 (brief run 50).
BP2: SAT = a SIMPLE cycle (rank certificate rooted at one row, as direct376/cc12 CYQ) with two CONSECUTIVE edges
  root -> e -> g, each bare (no bridge r, F(⊥,r)=⊥ ∧ F(r,⊤)=⊤, below the join of its two lines); rank(g) < rank(e)
  makes root -> e -> g -> (strictly decreasing ranks) -> root simple. SAT refutes BareIsolation(2).
BP1 (mutant = every-edge EdgeJoinBridge, refuted by banked models): a simple cycle with one bare edge.
TJ (added after R5 refuted BareIsolation(2)): SAT = a simple cycle (same rank certificate) with an edge root -> e whose
join λ_root ⊔ λ_e has height >= k+3 and no bridge below it. SAT refutes TallJoinBridge(2). Its calibrated mutant is BP1
(threshold k+2: every join has height >= k+2, so BP1 = the same statement shifted by one; refuted by search on #14 in
R5 and by banked models on #18).
HF: SAT = some element x < ⊤ with h x >= k+2 and F(x,⊤) ≠ ⊤ (refutes HighFull(k) with the cycle column CY or any col).
HF1 (mutant): the same with h x >= k+1.
These columns carry the cycle themselves (S successor-closed nonempty, as every column).
§34.3z³⁷⁹ cc19.py = cc17.py + columns EJF / EJFl (EdgeJoinFull(k), any k).
EJF: SAT = some successor-closed S of height-k rows q < λ_q in which no edge c -> e (both in S) has a full row
(F(r,⊤) = ⊤) of R_{k-1} below λ_c ⊔ λ_e. SAT refutes EdgeJoinFull(k). At k = 2 with a ⊥ = ⊥ (forced by HU_1 and a
cycle) R_1 = Φ_⊥, so EJF = EJB. EJFl (mutant): no row of S has a full row of R_{k-1} below its own line.
Stage variables R(i,w) are forced to contain the true stage (sound for these negative constraints).
Replay: stages recomputed from a, b; greatest successor-closed set under the bad edges / bad rows is nonempty.
cc17.py = cc13.py + column EJB (EdgeJoinBridge(2)).
EJB: SAT = some successor-closed set S of height-k rows q < λ_q in which NO edge c -> e (both in S) has a bridge
(r with F(⊥,r) = ⊥, F(r,⊤) = ⊤) below λ_c ⊔ λ_e. Forbid-for-all over S's edges, so any cycle inside S refutes
EdgeJoinBridge(2): "every cycle under HU_1 has an edge whose two lines' join lies above a bridge".
Encoding: Bz(z) is implied by every bridge r ≤ z; each S-edge with landings z1, z2 forbids Bz(z1 ⊔ z2).
EJL (mutant, single line): SAT = some successor-closed S with no bridge below λ_c for every c ∈ S.
Replay: the greatest successor-closed subset of the rows under the edges whose join has no bridge below is nonempty.
cc13.py = cc8.py + world flags BTN (b ⊤ ≠ ⊤: some x ≠ ⊤ with F(x,⊤) ≤ x)
and BCN (some coatom w with b w ≠ ⊤: some x ≠ ⊤ with F(x,w) ≤ x). With column CY: SAT of HU1+BTN refutes DualAB(2)
(a cycle under HU_1 forces b ⊤ = ⊤); HU1+BCN is its calibrated mutant. Second encoding of brief377/probes/ej377.py.
§34.3z³⁷⁵ (verdict on brief run 48): cc8.py = cc6.py + world flag BRm: no bridge of height >= m (no r with
h r >= m, F(⊥,r) = ⊥ and F(r,⊤) = ⊤). Used with TOj (⊤ ∉ R_j), TKj, HUj, BJ0 as the second encoding of the brief's
TopBandK(2) / StageC1⁺(2) / Bridge(2) runs (brief375/probes/ej375.py is the first). Column CY: SAT = the height-k rows
(q < λ_q, any stage) carry a cycle under the world flags.
§34.3z³⁶⁸: cc6.py = verdict367/cc5.py + world flag AB0 (a(⊥) ≠ ⊥: some y ≠ ⊥ with y ≤ F(⊥,y)).
§34.3z³⁶⁷: cc5.py = cc4.py + columns CYd (a cycle whose rows all lie above one atom, i.e. meet ≠ ⊥: SAT refutes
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
SEM = dict(BP2='SAT = a simple cycle with two consecutive bare edges (no bridge below either join): refutes BareIsolation(2)',
           BP1='SAT = a simple cycle with one bare edge: refutes every-edge EdgeJoinBridge (mutant)',
           TJ='SAT = a simple cycle with an edge whose join has height >= k+3 and no bridge below it: refutes TallJoinBridge(2)',
           HF='SAT = a cycle exists and some x < top with h x >= k+2 is not full: refutes HighFull(k)',
           HF1='SAT = a cycle exists and some x < top with h x >= k+1 is not full: refutes the shifted mutant',
           EJF='SAT = succ-closed S, no edge join above a full row of R_{k-1}: refutes EdgeJoinFull(k)',
           EJFl='SAT = succ-closed S, no line above a full row of R_{k-1}: refutes the single-line form (mutant)',
           EJB='SAT = succ-closed S, no edge join above a bridge: refutes EdgeJoinBridge(2)', CY='SAT = a cycle exists')
print('k', k, 'cols', COLS, 'world', WORLD, 'corpus', rest, 'part', part, 'only', ONLY, flush=True)
for c0 in COLS: print('  column', c0, ':', SEM.get(c0, '(see docstring)'), flush=True)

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
    if any(w[:2] in ('TK', 'TO', 'TH', 'TL') for w in WF) or col in ('EJF', 'EJFl'):
        j = max([int(w[2:]) for w in WF if w[:2] in ('TK', 'TO', 'TH', 'TL')] + ([k - 1] if col in ('EJF', 'EJFl') else []))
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
            if w0[:2] not in ('TO', 'TH', 'TL', 'TK'): continue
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
        if w0[:2] == 'AB': add([U(0, y, y) for y in range(1, n)])
        if w0[:3] in ('BTN', 'BCN'):
            cols = [top] if w0 == 'BTN' else [w for w in range(n) if w != top and all(not le[w][u] or u == w or u == top for u in range(n))]
            sel = []
            for w in cols:
                for x in range(n):
                    if x == top: continue
                    g = v('BTsel', w, x); sel.append(g)
                    add([-g] + [f(x, w, z) for z in range(n) if le[z][x]])
            add(sel)
        if w0[:2] == 'BR':
            for r in range(n):
                if h[r] >= int(w0[2:]): add([-f(0, r, 0), -f(r, top, top)])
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
    if WF[0][:2] in ('TK', 'TO', 'HU', 'TH', 'TL', 'BJ', 'AB', 'BR', 'BT', 'BC'): pass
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
    add([Sm(q) for q in rowsk])
    for q in rowsk:
        add([-Sm(q)] + [v('So', q, e) for e in rowsk if e != q])
        for e in rowsk:
            if e != q: iff_and(v('So', q, e), [Sm(e), E(q, e)])
        if col == 'CCt':
            add([-Sm(q)] + [v('Si', q, p) for p in rowsk if p != q])
            for p in rowsk:
                if p != q: iff_and(v('Si', q, p), [Sm(p), E(p, q)])
    if col in ('EJF', 'EJFl'):
        for r in range(n):
            for z in range(n):
                if le[r][z]: add([-R(k - 1, r), -f(r, top, top), v('Bz', z)])
        if col == 'EJFl':
            for c in rowsk:
                for z1 in lows:
                    if le[c][z1] and z1 != c: add([-Sm(c), -LAND(c, z1), -v('Bz', z1)])
        else:
            for c in rowsk:
                for e in rowsk:
                    if c == e: continue
                    ce = E(c, e)
                    for z1 in lows:
                        if not le[c][z1] or z1 == c or not le[e][z1]: continue
                        for z2 in lows:
                            if le[e][z2] and z2 != e:
                                add([-Sm(c), -Sm(e), -ce, -LAND(c, z1), -LAND(e, z2), -v('Bz', L.join[z1][z2])])
    if col == 'EJL':
        for r in range(n):
            for z in range(n):
                if le[r][z]: add([-f(0, r, 0), -f(r, top, top), v('Bz', z)])
        for c in rowsk:
            for z1 in lows:
                if le[c][z1] and z1 != c: add([-Sm(c), -LAND(c, z1), -v('Bz', z1)])
    if col == 'EJB':
        for r in range(n):
            for z in range(n):
                if le[r][z]: add([-f(0, r, 0), -f(r, top, top), v('Bz', z)])
        for c in rowsk:
            for e in rowsk:
                if c == e: continue
                ce = E(c, e)
                for z1 in lows:
                    if not le[c][z1] or z1 == c: continue
                    for z2 in lows:
                        if not le[e][z2] or z2 == e or not le[e][z1]: continue
                        add([-Sm(c), -Sm(e), -ce, -LAND(c, z1), -LAND(e, z2), -v('Bz', L.join[z1][z2])])
    if col == 'CYd':
        atoms = [a0 for a0 in range(n) if h[a0] == 1]
        add([v('At', a0) for a0 in atoms])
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
    # ---- brief380 columns ----------------------------------------------------------------------------------------
    if col in ('BP2', 'BP1', 'TJ'):
        # bridges below z: Bz(z) <= (F(⊥,r) = ⊥ ∧ F(r,⊤) = ⊤ ∧ r ≤ z)   (k = 2; under a⊥ = ⊥ these are the full rows of R_1)
        for r in range(n):
            for z in range(n):
                if le[r][z]: add([-f(0, r, 0), -f(r, top, top), v('Bz', z)])
        Rr = len(rowsk); Qs = lambda q: v('Qs', q); G = lambda x, j: v('G', x, j)
        add([Qs(q) for q in rowsk])
        for i1 in range(len(rowsk)):
            for i2 in range(i1 + 1, len(rowsk)): add([-Qs(rowsk[i1]), -Qs(rowsk[i2])])   # exactly one root
        for x in rowsk:
            for j in range(1, Rr): add([-G(x, j + 1), G(x, j)])
        def Lt(x, y):   # rank(y) < rank(x)
            key = ('Lt', x, y)
            if key in ids: return ids[key]
            o = v(*key); gs = []
            for j in range(1, Rr + 1):
                g = v('Ltj', x, y, j); iff_and(g, [G(x, j), -G(y, j)]); gs.append(g)
            iff_or(o, gs); return o
        for q in rowsk:
            add([-Qs(q), Sm(q)]); add([-Qs(q), G(q, Rr)])
        for x in rowsk:   # every x in S has an S-edge into the root or to a row of smaller rank: S reaches the root
            ts = []
            for y in rowsk:
                if y == x: continue
                ok = v('QorLt', x, y); iff_or(ok, [Qs(y), Lt(x, y)])
                t = v('Tq', x, y); iff_and(t, [Sm(y), E(x, y), ok]); ts.append(t)
            add([-Sm(x)] + ts)
        def bare(c, e, guard):   # guard -> no bridge below λ_c ⊔ λ_e
            for z1 in lows:
                if not le[c][z1] or z1 == c or not le[e][z1]: continue
                for z2 in lows:
                    if le[e][z2] and z2 != e: add(guard + [-LAND(c, z1), -LAND(e, z2), -v('Bz', L.join[z1][z2])])
        Es = lambda e: v('Es', e); Fs = lambda g: v('Fs', g)
        add([Es(e) for e in rowsk])
        for c in rowsk:
            for e in rowsk:
                if c == e: continue
                add([-Qs(c), -Es(e), E(c, e)]); bare(c, e, [-Qs(c), -Es(e)])
                if col == 'TJ':   # the root edge's join is tall: forbid landing pairs whose join has height < k+3
                    for z1 in lows:
                        if not le[c][z1] or z1 == c: continue
                        for z2 in lows:
                            if le[e][z2] and z2 != e and h[L.join[z1][z2]] < k + 3:
                                add([-Qs(c), -Es(e), -LAND(c, z1), -LAND(e, z2)])
        for e in rowsk: add([-Es(e), Sm(e)]); add([-Es(e), -Qs(e)])
        if col == 'BP2':   # a second bare edge e -> g, g with rank below e: root -> e -> g -> (decreasing) -> root is simple
            add([Fs(g) for g in rowsk])
            for e in rowsk:
                for g in rowsk:
                    if e == g: add([-Es(e), -Fs(g)]); continue
                    add([-Es(e), -Fs(g), E(e, g)]); add([-Es(e), -Fs(g), Lt(e, g)]); bare(e, g, [-Es(e), -Fs(g)])
            for g in rowsk: add([-Fs(g), Sm(g)]); add([-Fs(g), -Qs(g)])
    if col in ('HF', 'HF1'):   # some element of height >= k+2 (HF) / >= k+1 (HF1, mutant) is not full
        add([-f(x, top, top) for x in range(n) if h[x] >= (k + 2 if col == 'HF' else k + 1) and x != top] or [])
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
        if w0[:2] == 'AB': assert any(le[y][F[0][y]] for y in range(1, n)), 'AB'
        if w0[:3] in ('BTN', 'BCN'):
            def bb(y):
                u = 0
                while F[u][y] != u: u = F[u][y]
                return u
            co = [w for w in range(n) if w != top and all(not le[w][u] or u == w or u == top for u in range(n))]
            assert (bb(top) != top) if w0 == 'BTN' else any(bb(w) != top for w in co), w0
        if w0[:2] == 'BR': assert not any(h[r] >= int(w0[2:]) and F[0][r] == 0 and F[r][top] == top for r in range(n)), 'BR'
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
    assert core(Xs), 'cycle'
    if col in ('EJF', 'EJFl'):
        def aa(x):
            u = top
            while F[x][u] != u: u = F[x][u]
            return u
        def bb(y):
            u = 0
            while F[u][y] != u: u = F[u][y]
            return u
        Rs = [{w for w in range(n) if le[w][0]}]
        for _ in range(k - 1):
            D = Rs[-1]; g = D | {aa(x) for x in D} | {y for y in range(n) if bb(y) in D}
            Rs.append({w for w in range(n) if any(le[w][z] for z in g)})
        fr = [r for r in Rs[k - 1] if F[r][top] == top]
        if col == 'EJFl':
            V = set(q for q in Xs if not any(le[r][lam(q)] for r in fr))
            ok = lambda c, e: True
        else:
            V = set(Xs); ok = lambda c, e: not any(le[r][L.join[lam(c)][lam(e)]] for r in fr)
        while True:
            T = {c for c in V if any(e in V and ok(c, e) for e in E[c])}
            if T == V: break
            V = T
        assert V, col
    if col == 'EJL':
        br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
        V = set(q for q in Xs if not any(le[r][lam(q)] for r in br))
        while True:
            T = {c for c in V if any(e in V for e in E[c])}
            if T == V: break
            V = T
        assert V, 'EJL'
    if col == 'EJB':
        br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
        bad = {c: [e for e in E[c] if not any(le[r][L.join[lam(c)][lam(e)]] for r in br)] for c in Xs}
        V = set(Xs)
        while True:
            T = {c for c in V if any(e in V for e in bad[c])}
            if T == V: break
            V = T
        assert V, 'EJB: no cycle avoiding join-bridges'
    if col in ('BP2', 'BP1', 'TJ'):   # brute force: a simple cycle with two consecutive bare edges (BP2) / one bare edge (BP1)
        brs = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
        bare = lambda c, e: not any(le[r][L.join[lam(c)][lam(e)]] for r in brs)
        found = []
        def dfs(s0, path, seen):
            if found: return
            for e in E[path[-1]]:
                if e == s0:
                    cy = list(path); m0 = len(cy); bs = [bare(cy[i], cy[(i + 1) % m0]) for i in range(m0)]
                    tj = [bs[i] and h[L.join[lam(cy[i])][lam(cy[(i + 1) % m0])]] >= k + 3 for i in range(m0)]
                    if (col == 'BP1' and any(bs)) or (col == 'TJ' and any(tj)) or (col == 'BP2' and any(bs[i] and bs[(i + 1) % m0] for i in range(m0))):
                        found.append((cy, bs)); return
                elif e > s0 and e not in seen:
                    seen.add(e); path.append(e); dfs(s0, path, seen); path.pop(); seen.discard(e)
        for s0 in Xs: dfs(s0, [s0], {s0})
        assert found, col
        print('    replay', col, 'cycle', found[0][0], 'bare', [int(b) for b in found[0][1]], flush=True)
    if col in ('HF', 'HF1'):
        bad = [x for x in range(n) if x != top and h[x] >= (k + 2 if col == 'HF' else k + 1) and F[x][top] != top]
        assert bad, col
        print('    replay', col, 'non-full high elements', bad, 'heights', [h[x] for x in bad], flush=True)
    if col == 'CYd': assert any(core([q for q in Xs if le[a0][q]]) for a0 in range(n) if h[a0] == 1), 'cycle above an atom'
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
if models: json.dump(models, open('cc380_' + '_'.join(COLS) + f'_{k}_{WORLD}_' + '_'.join(rest[:5]) + (f'_p{part[0]}' if part else '') + '.json', 'w'))
