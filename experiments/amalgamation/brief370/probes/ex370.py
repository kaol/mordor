"""brief370: build ex370.py from direct369/ex49.py by asserted exact patches (each anchor must occur exactly once).
New columns (use with flag `noworld`: no world clauses at all; every HT clause below is guarded by the column selector):
  base t: one-hot over the elements of height k-2 (gap 2: t = ⊥ at k = 2, an atom at k = 3); every row of S lies above t.
  S: nonempty successor-closed set of height-k rows q < λ_q (exit-up edges c → e: e ≤ λ_c, λ_e ≠ λ_c), as in NCCr.
  HT-up at x over band b: no column y >= x with h y >= b and F(x, y) <= x.   High band b = k + 2.
  TG  SAT = such S above some t with HT-up (high band) at t AND at every TRIPLE x of S
          (x = c ⊓ e = e ⊓ f for edges c → e → f inside S, f ≠ c, x >= t).          SAT refutes TripleGap(k)
  EG  SAT = same with HT-up at t and at EVERY edge meet c ⊓ e (c → e inside S, >= t). SAT refutes EdgeGap(k)
          (= EdgeMCc in HU form at depth 2 above t)
  M1  SAT = same with HT-up at t only (calibrated mutant: RU1 of §34.3z³⁶⁹, banked s369_ru1_mutant_k3_h6)
  M1x SAT = M1 and the meet of S is exactly t (no upper cover of t below every row of S): mutant aimed at depth 2
  M2  SAT = same with HT-up at the edge meets of S only, none at t (mutant: relative of s360_edgeonly_k2_h6)
  M3  SAT = same with HT-up at t and at every edge meet of S that is NOT a triple of S (calibrated mutant: TG with its
          triple clause moved to the complementary edge meets; s359 fails HT only at its triple 5)
  WB3 SAT = a cycle S of height-k rows (no base) with HU_{k-1} (high band at every x of height <= k-1) AND HT-up
          at ⊥ over the band h y >= 3 (gap-3 base band h ⊥ + 3; at k = 3 the band starts at k).   SAT refutes WideBot(3)
  WB4 SAT = same with the ⊥ band h y >= 4 only (mutant: one extra column height instead of two)
Every SAT model is replayed by brute force inside the tester (S successor-closed, base, every HT clause) and stored.
"""
"""§34.3z³⁶⁹: ex49.py = brief367 ex367.py + flag RUj (with column NCCd): HT at every x above the selected atom t with
h x <= j, at every high column y >= x. SAT of NCCd = a cycle above atom t with HT on [t, ⊤] at heights <= j.
"""
"""brief367: ex367.py = ex47.py + columns NCCd, CBy, CBm (see patch367.py); prints the parsed flags.
§34.3z³⁶⁶: ex47.py = ex46 + flags LFj (no landing z = λ_q of a height-k row q < z with z ∈ R_j and F(z,⊤) = ⊤)
and LG0 (no such landing with F(z,⊤) = ⊤ at all, any stage);
BH0: no r of height >= k with F(⊥,r) = ⊥ and F(r,⊤) = ⊤ (any stage); BK0 / BJ0: same, only r of height k+1 / k; BL0: BJ0 only for r below some landing λ_q (q < λ_q, h q = k).
§34.3z³⁶⁵: ex46.py = ex45.py + world flags TAj (no r ∈ R_j with F(r,⊤) = ⊤, i.e. ⊤ ∉ a(R_j)) and TBj (b ⊤ ∉ R_j); TLj / THj: TA only at r of height <= k-1 / >= k.
§34.3z³⁶⁴: ex45.py = brief362/probes/ex44.py + world flag TOj (⊤ ∉ R_j), combinable with HUj/TKj.
BRIEF RUN 44 (ex44.py = verdict357/ex5.py + the flags and columns below; anchors asserted when patching).
World flags (with no other world flag, the world is ONLY these clauses; no W(k), no DiagFree):
  HUj   HT-UP at every x with h x <= j: F(x, y) not <= x for every y >= x with h y >= k+2 (htUp_of_tk's conclusion)
  NBj   b-fixed proviso: every nonzero u with h u <= j and b u = u lies in R_{h u}
New columns (cycles among ANY height-k rows q < lambda_q, the NCCr relation):
  NCCrH  SAT = a cycle exists AND no x in R_{k-1} with h x >= k has a lower cell F(x,y) <= x at h y >= k+2
         With HU_{k-1},NB_{k-1}: SAT refutes HighStage(k)
  NCCrA  SAT = a cycle exists AND no x <= a(r), r in R_{k-2}, has a lower cell at a column of height >= k+2
         With HU_{k-1},NB_{k-1}: SAT refutes ASide(k)
  NCCr   (mutant / hypothesis models) SAT = a cycle exists (refutes UpBandC1: HU_{k-1} alone excludes cycles)
§34.3z³⁵⁷ (verdict on brief run 42): ex5.py = ex4.py + columns MCcM / MChM (M = cycle length 3..8), worker
encoding of the brief's lead, independent of its sc2.py (order-encoded F; fixed-length one-hot positions P(i, q),
each position exactly one row, each row at most one position; meet via Below(t) = every cycle row is >= t,
IsMeet(t) = Below(t) and no upper cover of t is Below).
  MCcM  SAT = a CHORDLESS simple cycle c_0 -> ... -> c_{M-1} -> c_0 of height-k rows q < lambda_q (Xr, any height-k
        row), no edge c_i -> c_j for j != i+1 mod M, and HT at the meet t: F(t, y) not <= t for every h y >= k+2.
        Use with flag noworld.                                SAT refutes chordless MeetCycle (MCc)
  MChM  mutant: chords allowed (the brief's refuted MC)
  MCnM  hypothesis models: a chordless simple cycle of length M (no HT at the meet)
§34.3z³⁵⁵ (direct round): ex4.py = ex3.py + columns SKr (SAT = X ≠ ∅ and no sink of X RISES, q < a q), SKf (SAT =
X ≠ ∅ and no sink is FED: good and not rising, i.e. F(q, λ) = q = b λ). SinkCell anatomy.
§34.3z³⁵⁴ (direct round): ex2.py + ablation flags onlyTK, onlyAH, TKj (j = 0..k), AHj: the world replaced by ONE
family of tightness consequences: TK_j: for x ∈ R_j and h y ≥ k+2, F(x, y) ≰ x (no lower cell at a high column);
AH_j: for x ∈ R_j, h(a x) ≤ k+1.  onlyTK = TK_k, onlyAH = AH_k.
§34.3z³⁵³ (verdict on brief run 41): ORDER-encoding second encoding of the exit-up digraph candidates, written
from brief.md's statements (not from the brief's one-hot pc8.py). Base encoding copied from brief348/probes/rg6.py
(P order-ideal F, Q = ↓a, N = ↑b, stages R, descents D/E). New objects, on-time q (h q = k, q ≠ ⊤):
  LD(q,z)  first landing: E(q,i,z), h z ≤ k+1, and E(q,i-1,·) has height > k+1
  X(q)     R(k,q) ∧ ∃ z: LD(q,z) ∧ q < z ∧ ¬R(k,z)                      (exit-up row)
  ED(c,e)  X(c) ∧ X(e) ∧ c ≠ e ∧ ∃ z ≥ e: LD(c,z) ∧ ¬LD(e,z)           (edge: e ≤ λ_c, λ_e ≠ λ_c)
  GD(q)    Q(q,q) ∨ ∃ i E(q,i,q)                                        (IsGood)
Columns (SAT = a W(k) ∧ DiagFree(k) model in which ...):
  vac   the world alone
  NCC   some nonempty S ⊆ X in which every member has an out-edge into S   (= a directed cycle)   SAT refutes C1
  NCCm  mutant: NCC with edges e ≤ λ_c only (landings may coincide)
  NCCa  mutant: NCC over Xa = on-time q with q < λ_q (exit from R_k dropped), edges as NCC
  NCCc  NCCr plus: for EVERY s of height k-1 the edge relation on Xr ∩ ↑s is ACYCLIC (rank function); i.e. a cycle
        exists but no cycle has a common lower element of height k-1 (CycCover fails)
  NCCn  NCCr plus: NO element s of height k-1 lies below every point of S (cycles outside TightCycle.noCycleK_cover)
  NCCr  mutant: NCC over Xr = ANY height-k q ≠ ⊤ with q < λ_q (R_k membership and exit dropped)
  NCCt  mutant: NCC with tightness of R_{k+1} relaxed to h ≤ k+2 (stT not assumed)
  SK    no sink of X is good (X = ∅ included)                                                   SAT refutes C2
  SKm   mutant: some sink of X is not good  (refutes EverySinkGood)
  SKs   mutant: no SOURCE of X (no in-edge) is good  (class-restricted existential with another class)
Every SAT model is replayed by brute force (Kleene a, b; stages by definition; X, edges, cycles, sinks recomputed).
  python3 ex2.py k COLS CORPUS... [part i n]"""
import sys, itertools, json, collections, time
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation'); sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/verdict357')
from pysat.solvers import Cadical153
from tight_probe import lattices
argv = sys.argv[1:]; k = int(argv[0]); COLS = argv[1].split(','); rest = argv[2:]
NOW = 'noworld' in rest; ABL = set(a for a in rest if a in ('noNT', 'noTop', 'onlyZT', 'tight1', 'tightk') or a[:2] in ('TK', 'AH', 'HT', 'HU', 'HX', 'NB', 'TO', 'TA', 'TB', 'TL', 'TH', 'LF', 'LG', 'BH', 'BK', 'BJ', 'BL', 'RU')); rest = [a for a in rest if a not in ('noworld', 'noNT', 'noTop', 'onlyZT', 'tight1', 'tightk') and a[:2] not in ('TK', 'AH', 'HT', 'HU', 'HX', 'NB', 'TO', 'TA', 'TB', 'TL', 'TH', 'LF', 'LG', 'BH', 'BK', 'BJ', 'BL', 'RU')]; NODF = 'nodf' in rest; BR = [a for a in rest if a in ('r1T', 'r1n')]; rest = [a for a in rest if a not in ('nodf', 'r1T', 'r1n')]
part = None
if 'part' in rest:
    j = rest.index('part'); part = (int(rest[j + 1]), int(rest[j + 2])); rest = rest[:j] + rest[j + 3:]
print('k', k, 'cols', COLS, 'corpus', rest, 'nodf' if NODF else '', BR, 'part', part, 'WORLD FLAGS PARSED', sorted(ABL), 'noworld' if NOW else '', flush=True)
SEM = {'NCCr': 'SAT = a cycle (succ-closed S) of height-k rows q < lam_q exists', 'NCCd': 'SAT = such a cycle lies above an atom (meet != bot): MaxDepth fails', 'CBy': 'SAT = such a cycle with no height-k bridge below any of its own landings: CycleBridge fails', 'CBm': 'SAT = such a cycle with no height-(k+1) bridge below its landings (mutant)'}
SEM.update({'TG': 'SAT = succ-closed S above a gap-2 base t with HT-up at t and at every triple of S: TripleGap fails', 'EG': 'SAT = same with HT-up at t and every edge meet of S: EdgeGap fails', 'M1': 'SAT = same with HT-up at t only (mutant)', 'M2': 'SAT = same with HT-up at the edge meets only (mutant)', 'M1x': 'SAT = M1 with meet(S) = t exactly (mutant at depth 2)', 'WB3': 'SAT = a cycle with HU_{k-1} and HT-up at bot over h y >= 3: WideBot(3) fails', 'WB4': 'SAT = a cycle with HU_{k-1} and HT-up at bot over h y >= 4 (mutant)', 'M3': 'SAT = same with HT-up at t and at every NON-triple edge meet of S (calibrated mutant of TG)'})
NEWCOLS = ('TG', 'EG', 'M1', 'M1x', 'M2', 'WB3', 'WB4', 'M3')
for c_ in COLS: print('  column', c_, '|', SEM.get(c_, 'see docstring'), flush=True)

def replay(L, F):
    n = L.n; le = L.le; h = L.rank; top = L.top
    for x in range(n):
        for y in range(n):
            for x2 in range(n):
                if le[x][x2]: assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]]
    def a(x):
        v = top
        while F[x][v] != v: v = F[x][v]
        return v
    def b(y):
        v = 0
        while F[v][y] != v: v = F[v][y]
        return v
    A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
    R = [{0}]
    for _ in range(k + 1):
        D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
        R.append({w for w in range(n) if any(le[w][g] for g in gen)})
    def desc(g):
        out = [top]
        for _ in range(L.height + 1): out.append(F[g][out[-1]])
        return out
    good = lambda g: le[g][A[g]] or g in desc(g)
    return A, B, R, desc, good

def run(L):
    n = L.n; le = L.le; h = L.rank; top = L.top; H = L.height; jn = L.join
    if H <= k + 1: return None
    pool = {}; S = Cadical153(); add = S.add_clause
    def v(*key):
        if key not in pool: pool[key] = len(pool) + 1
        return pool[key]
    def iff_or(t, lits):
        add([-t] + lits)
        for l in lits: add([t, -l])
    def iff_and(t, lits):
        for l in lits: add([-t, l])
        add([t] + [-l for l in lits])
    P = lambda x, y, u: v('P', x, y, u)
    for x in range(n):
        for y in range(n):
            add([P(x, y, 0)])
            for u in range(n):
                for w in L.covers_dn[u]: add([-P(x, y, u), P(x, y, w)])
            for u, w in itertools.combinations(range(n), 2):
                if not le[u][w] and not le[w][u]: add([-P(x, y, u), -P(x, y, w), P(x, y, jn[u][w])])
            for x2 in L.covers_up[x]:
                for u in range(n): add([-P(x, y, u), P(x2, y, u)])
            for y2 in L.covers_up[y]:
                for u in range(n): add([-P(x, y, u), P(x, y2, u)])
    post = lambda x, y: P(x, y, y)
    Q = lambda x, u: v('Q', x, u)
    for x in range(n):
        for u in range(n): iff_or(Q(x, u), [post(x, y) for y in range(n) if le[u][y]])
    pre = lambda x, y: v('pre', x, y)
    for x in range(n):
        for y in range(n): iff_and(pre(x, y), [-P(x, y, u) for u in range(n) if not le[u][x]])
    N = lambda y, u: v('N', y, u)
    for y in range(n):
        for u in range(n): iff_or(N(y, u), [pre(x, y) for x in range(n) if le[x][u]])
    R = lambda i, w: v('R', i, w)
    for w in range(n): add([R(0, w)] if w == 0 else [-R(0, w)])
    for i in range(k + 1):
        for y in range(n):
            lits = []
            for u in range(n):
                t = v('bR', i, y, u); iff_and(t, [R(i, u), N(y, u)]); lits.append(t)
            iff_or(v('bin', i, y), lits)
        for w in range(n):
            lits = [R(i, w)]
            for x in range(n):
                t = v('aR', i, x, w); iff_and(t, [R(i, x), Q(x, w)]); lits.append(t)
            lits += [v('bin', i, y) for y in range(n) if le[w][y]]
            iff_or(R(i + 1, w), lits)
    def desc(g):
        if ('desc', g) in pool: return
        pool[('desc', g)] = 0
        for i in range(H + 1):
            for u in range(n):
                if i == 0: add([v('D', g, 0, u)])
                iff_and(v('E', g, i, u), [v('D', g, i, u)] + [-v('D', g, i, w) for w in L.covers_up[u]])
            for u in range(n):
                lits = []
                for val in range(n):
                    t = v('DP', g, i, val, u); iff_and(t, [v('E', g, i, val), P(g, val, u)]); lits.append(t)
                iff_or(v('D', g, i + 1, u), lits)
    stT = v('stT')
    def world():
        for a in [a for a in ABL if a[:2] == 'HU']:   # HT-up at every x with h x <= j, columns y >= x
            j = int(a[2:])
            for x in range(n):
                if h[x] > j: continue
                for y in range(n):
                    if h[y] >= k + 2 and le[x][y]: add([-pre(x, y)])
        for a in [a for a in ABL if a[:2] == 'HX']:   # HT-up at every x with h x in the listed digits
            hs = set(int(ch) for ch in a[2:])
            for x in range(n):
                if h[x] not in hs: continue
                for y in range(n):
                    if h[y] >= k + 2 and le[x][y]: add([-pre(x, y)])
        for a in [a for a in ABL if a[:2] == 'NB']:   # b u = u, u != bot, h u <= j  =>  u in R_{h u}
            j = int(a[2:])
            for u in range(1, n):
                if h[u] <= j: add([-N(u, u)] + [N(u, w) for w in L.covers_dn[u]] + [R(h[u], u)])
        if ABL and all(a[:2] in ('HU', 'HX', 'NB', 'RU') for a in ABL): return
        if 'onlyZT' in ABL:            # only: F(⊥, y) ≠ ⊥ for h y ≥ k+2 (tbK at ⊥)
            for y in range(n):
                if h[y] >= k + 2: add([P(0, y, u) for u in range(n) if u != 0])
            return
        for a in [a for a in ABL if a[:2] == 'HT']:   # HTj: TK at EVERY x with h x <= j (no stages)
            j = int(a[2:])
            for x in range(n):
                if h[x] > j: continue
                for y in range(n):
                    if h[y] >= k + 2: add([-pre(x, y)])
        if any(a[:2] == 'HT' for a in ABL): return
        fam = [a for a in ABL if a[:2] in ('TK', 'AH', 'TO', 'TA', 'TB', 'TL', 'TH', 'LF', 'LG', 'BH', 'BK', 'BJ', 'BL')]
        if fam:
            for a in fam:
                j = int(a[2:])
                if a[:2] == 'TO': add([-R(j, top)]); continue
                if a[:2] == 'BL':
                    for r in range(n):
                        if h[r] != k: continue
                        for q in range(n):
                            if h[q] != k or q == top: continue
                            for z in range(n):
                                if h[z] <= k + 1 and le[q][z] and z != q and le[r][z]: add([-pre(0, r), -P(r, top, top), -v('LD', q, z)])
                    continue
                if a[:2] in ('BH', 'BK', 'BJ'):
                    for r in range(n):
                        if (h[r] >= k if a[:2] == 'BH' else h[r] == (k + 1 if a[:2] == 'BK' else k)): add([-pre(0, r), -P(r, top, top)])
                    continue
                if a[:2] in ('LF', 'LG'):
                    for q in range(n):
                        if h[q] != k or q == top: continue
                        for z in range(n):
                            if h[z] <= k + 1 and le[q][z] and z != q:
                                add(([-R(j, z)] if a[:2] == 'LF' else []) + [-v('LD', q, z), -P(z, top, top)])
                    continue
                if a[:2] in ('TA', 'TL', 'TH'):
                    for r in range(n):
                        if a[:2] == 'TL' and h[r] > k - 1: continue
                        if a[:2] == 'TH' and h[r] <= k - 1: continue
                        add([-R(j, r), -P(r, top, top)])
                    continue
                if a[:2] == 'TB':
                    for u in range(n): add([-R(j, u), -N(top, u)])
                    continue
                for x in range(n):
                    for y in range(n):
                        if a[:2] == 'TK' and h[y] >= k + 2: add([-R(j, x), -pre(x, y)])
                        if a[:2] == 'AH' and h[y] >= k + 2: add([-R(j, x), -Q(x, y)])
            return
        if 'tight1' in ABL or 'tightk' in ABL:   # only: R_j tight (h ≤ j), j = 1 or k
            j = 1 if 'tight1' in ABL else k
            for z in range(n):
                if h[z] > j: add([-R(j, z)])
            return
        if 'noTop' not in ABL: add([-R(k + 1, top)])
        for z in range(n):
            if h[z] > k + 2: add([-R(k + 1, z)])
            elif h[z] == k + 2: add([-stT, -R(k + 1, z)])
        if 'noNT' not in ABL: add([R(k, z) for z in range(n) if h[z] > k])
        if 'r1T' in BR:
            for z in range(n):
                if h[z] > 1: add([-R(1, z)])
        if 'r1n' in BR: add([R(1, z) for z in range(n) if h[z] > 1])
        if not NODF:
            for i in range(1, k):
                for r in range(n):
                    if h[r] >= i: add([-R(i, r), -P(r, r, r)])

    on = [q for q in range(n) if h[q] == k and q != top]
    lowz = [z for z in range(n) if h[z] <= k + 1]
    for q in on:
        desc(q)
        for i in range(H + 1): iff_or(v('low', q, i), [v('E', q, i, z) for z in lowz])
        for z in lowz:
            lits = []
            for i in range(1, H + 1):
                t = v('LDi', q, z, i); iff_and(t, [v('E', q, i, z), -v('low', q, i - 1)]); lits.append(t)
            iff_or(v('LD', q, z), lits)
        lits = []
        for z in lowz:
            if le[q][z] and z != q:
                t = v('Xz', q, z); iff_and(t, [v('LD', q, z), -R(k, z)]); lits.append(t)
        xo = v('Xo', q); iff_or(xo, lits); iff_and(v('X', q), [R(k, q), xo])
        la = v('Xao', q); iff_or(la, [v('LD', q, z) for z in lowz if le[q][z] and z != q]); iff_and(v('Xa', q), [R(k, q), la]); iff_and(v('Xr', q), [la])
        iff_or(v('GD', q), [Q(q, q)] + [v('E', q, i, q) for i in range(H + 1)])
    def ED(c, e, mut):
        key = ('ED', c, e, mut)
        if key not in pool:
            lits = []
            for z in lowz:
                if le[e][z]:
                    t = v('EDz', c, e, z, mut); iff_and(t, [v('LD', c, z)] + ([] if mut is True else [-v('LD', e, z)])); lits.append(t)
            o = v('EDo', c, e, mut); iff_or(o, lits); xv = {'a': 'Xa', 'r': 'Xr'}.get(mut, 'X'); iff_and(v(*key), [v(xv, c), v(xv, e), o])
        return v(*key)
    sels = {}
    if not NOW: world()
    for col in COLS:
        s = v('sel', col); sels[col] = s
        if col == 'vac': continue
        if col in NEWCOLS:
            Sm = lambda q, col=col: v('S', col, q)
            def nopre_up(x, guard, b0=k + 2):
                for y in range(n):
                    if h[y] >= b0 and le[x][y]: add(guard + [-pre(x, y)])
            if col in ('WB3', 'WB4'):
                for x in range(n):
                    if h[x] <= k - 1: nopre_up(x, [-s])
                nopre_up(0, [-s], 3 if col == 'WB3' else 4)
            else:
                cands = [t for t in range(n) if h[t] == k - 2]
                add([-s] + [v('At', col, t) for t in cands])
                for t in cands:
                    At = v('At', col, t)
                    for q in on:
                        if not le[t][q]: add([-s, -At, -Sm(q)])
                    if col in ('TG', 'EG', 'M1', 'M1x', 'M3'): nopre_up(t, [-s, -At])
                    if col == 'M1x':
                        for u in L.covers_up[t]: add([-s, -At] + [Sm(q) for q in on if not le[u][q]])
                    if col in ('EG', 'M2'):
                        for c in on:
                            for e in on:
                                if c == e or not le[t][L.meet[c][e]]: continue
                                nopre_up(L.meet[c][e], [-s, -At, -Sm(c), -Sm(e), -ED(c, e, 'r')])
                    if col == 'M3':
                        trv = {}
                        for c in on:
                            for e in on:
                                if c == e: continue
                                x = L.meet[c][e]
                                if not le[t][x]: continue
                                for f in on:
                                    if f in (c, e) or L.meet[e][f] != x: continue
                                    w = v('M3w', t, c, e, f); iff_and(w, [Sm(c), Sm(e), Sm(f), ED(c, e, 'r'), ED(e, f, 'r')])
                                    trv.setdefault(x, []).append(w)
                        for x, ws in trv.items():
                            add([-v('M3tr', t, x)] + ws)
                            for w in ws: add([-w, v('M3tr', t, x)])
                        for c in on:
                            for e in on:
                                if c == e or not le[t][L.meet[c][e]]: continue
                                x = L.meet[c][e]
                                g = [-s, -At, -Sm(c), -Sm(e), -ED(c, e, 'r')] + ([v('M3tr', t, x)] if x in trv else [])
                                nopre_up(x, g)
                    if col == 'TG':
                        for c in on:
                            for e in on:
                                if c == e: continue
                                x = L.meet[c][e]
                                if not le[t][x]: continue
                                for f in on:
                                    if f in (c, e) or L.meet[e][f] != x: continue
                                    nopre_up(x, [-s, -At, -Sm(c), -Sm(e), -Sm(f), -ED(c, e, 'r'), -ED(e, f, 'r')])
            add([-s] + [Sm(q) for q in on])
            for c in on:
                add([-Sm(c), v('Xr', c)])
                ts = []
                for e in on:
                    if e == c: continue
                    tt = v('Sout', col, c, e); iff_and(tt, [Sm(e), ED(c, e, 'r')]); ts.append(tt)
                add([-Sm(c)] + ts)
            continue
        assert col[:3] in ('MCc', 'MCh', 'MCn') or col in ('NCC', 'NCCm', 'NCCa', 'NCCr', 'NCCrH', 'NCCrA', 'NCCn', 'NCCc', 'NCCt', 'NCCd', 'CBy', 'CBm', 'SK', 'SKm', 'SKs', 'SKr', 'SKf'), ('unknown column', col)
        if col[:3] in ('MCc', 'MCh', 'MCn'):
            M = int(col[3:]); chordless = col[:3] in ('MCc', 'MCn')
            Pq = lambda i, q: v('MP', col, i, q)
            if M > len(on): add([-s]); continue
            for i in range(M):
                add([-s] + [Pq(i, q) for q in on])
                for a1 in range(len(on)):
                    for a2 in range(a1 + 1, len(on)): add([-Pq(i, on[a1]), -Pq(i, on[a2])])
            for q in on:
                for i in range(M):
                    for j in range(i + 1, M): add([-Pq(i, q), -Pq(j, q)])
            for i in range(M):
                for q in on:
                    for e in on:
                        if e == q: continue
                        add([-s, -Pq(i, q), -Pq((i + 1) % M, e), ED(q, e, 'r')])
                        if chordless:
                            for j in range(M):
                                if j in (i, (i + 1) % M): continue
                                add([-s, -Pq(i, q), -Pq(j, e), -ED(q, e, 'r')])
            Ch = {}
            for q in on:
                Ch[q] = v('MCh_', col, q); iff_or(Ch[q], [Pq(i, q) for i in range(M)])
            Bl = {}
            for t in range(n):
                Bl[t] = v('MBl', col, t); iff_and(Bl[t], [-Ch[q] for q in on if not le[t][q]])
            for t in range(n):
                im = v('MIM', col, t); iff_and(im, [Bl[t]] + [-Bl[u] for u in L.covers_up[t]])
                for y in range(n):
                    if h[y] >= k + 2 and col[:3] != 'MCn': add([-s, -im, -pre(t, y)])
            continue
        if col in ('NCC', 'NCCm', 'NCCa', 'NCCr', 'NCCrH', 'NCCrA', 'NCCn', 'NCCc', 'NCCt', 'NCCd', 'CBy', 'CBm'):
            mut = {'NCC': False, 'NCCm': True, 'NCCa': 'a', 'NCCr': 'r', 'NCCrH': 'r', 'NCCrA': 'r', 'NCCn': 'r', 'NCCc': 'r', 'NCCt': False, 'NCCd': 'r', 'CBy': 'r', 'CBm': 'r'}[col]; Sm = lambda q: v('S', col, q)
            if col == 'NCCd':
                atoms = [t for t in range(n) if h[t] == 1]
                add([-s] + [v('At', col, t) for t in atoms])
                for t in atoms:
                    for q in on:
                        if not le[t][q]: add([-s, -v('At', col, t), -Sm(q)])
                    for a in [a for a in ABL if a[:2] == 'RU']:
                        for x in range(n):
                            if not le[t][x] or h[x] > int(a[2:]): continue
                            for y in range(n):
                                if h[y] >= k + 2 and le[x][y]: add([-s, -v('At', col, t), -pre(x, y)])
            if col in ('CBy', 'CBm'):
                hb = k if col == 'CBy' else k + 1
                for c in on:
                    for z in lowz:
                        if not (le[c][z] and z != c): continue
                        for r in range(n):
                            if h[r] == hb and le[r][z]: add([-s, -Sm(c), -v('LD', c, z), -pre(0, r), -P(r, top, top)])
            if col == 'NCCrH':
                for x in range(n):
                    if h[x] < k: continue
                    for y in range(n):
                        if h[y] >= k + 2: add([-s, -R(k - 1, x), -pre(x, y)])
            if col == 'NCCrA':
                for r0 in range(n):
                    for x in range(n):
                        for y in range(n):
                            if h[y] >= k + 2: add([-s, -R(k - 2, r0), -Q(r0, x), -pre(x, y)])
            add([-s] + [Sm(q) for q in on])
            if col == 'NCCc':
                Rr = len(on)
                for s0 in range(n):
                    if h[s0] != k - 1: continue
                    up = [q for q in on if le[s0][q]]
                    for q in up:
                        add([-s, -v('RK', s0, q, Rr)])
                    for c in up:
                        for e in up:
                            if c == e: continue
                            for j in range(Rr):
                                add([-s, -ED(c, e, 'r'), -v('RK', s0, e, j), v('RK', s0, c, j + 1)])
                            add([-s, -ED(c, e, 'r'), v('RK', s0, c, 1)])
            if col == 'NCCn':
                for s0 in range(n):
                    if h[s0] == k - 1: add([-s] + [Sm(q) for q in on if not le[s0][q]])
            for c in on:
                add([-Sm(c), v({'a': 'Xa', 'r': 'Xr'}.get(mut, 'X'), c)])
                ts = []
                for e in on:
                    if e == c: continue
                    t = v('Sout', col, c, e); iff_and(t, [Sm(e), ED(c, e, mut)]); ts.append(t)
                add([-Sm(c)] + ts)
        elif col in ('SK', 'SKm', 'SKs'):
            for c in on:
                outs = [ED(c, e, False) for e in on if e != c]
                ins = [ED(e, c, False) for e in on if e != c]
                if col == 'SK': add([-s, -v('X', c), -v('GD', c)] + outs)
                if col == 'SKs': add([-s, -v('X', c), -v('GD', c)] + ins)
                if col == 'SKm':
                    t = v('SKmw', c); iff_and(t, [v('X', c), -v('GD', c)] + [-o for o in outs])
            if col == 'SKm': add([-s] + [v('SKmw', c) for c in on])
        elif col in ('SKr', 'SKf'):
            add([-s] + [v('X', c) for c in on])
            for c in on:
                outs = [ED(c, e, False) for e in on if e != c]
                rise = v('RISE', c); iff_or(rise, [Q(c, u) for u in range(n) if le[c][u] and u != c])
                if col == 'SKr': add([-s, -v('X', c), -rise] + outs)
                else: add([-s, -v('X', c), -v('GD', c), rise] + outs)
    out = []
    for col in COLS:
        ok = S.solve(assumptions=[sels[col]] + ([] if col == 'NCCt' else [stT]) + [-sels[d] for d in COLS if d != col])
        if not ok: out.append((col, 'unsat', None)); continue
        val = set(l for l in S.get_model() if l > 0)
        F = [[max((u for u in range(n) if v('P', x, y, u) in val), key=lambda u: h[u]) for y in range(n)] for x in range(n)]
        for x in range(n):
            for y in range(n): assert all(le[u][F[x][y]] == (v('P', x, y, u) in val) for u in range(n))
        A, B, Rs, dsc, good = replay(L, F)
        assert NOW or ABL or (top not in Rs[k + 1] and all(h[z] <= k + (2 if col == 'NCCt' else 1) for z in Rs[k + 1]) and any(h[z] > k for z in Rs[k])), 'world'
        assert NOW or ABL or not any(h[r] >= i and le[r][F[r][r]] for i in range(1, k) for r in Rs[i]), 'DF'
        def lam(q): return next((z for z in dsc(q) if h[z] <= k + 1), top)
        Xs = [q for q in on if q in Rs[k] and le[q][lam(q)] and lam(q) != q and lam(q) not in Rs[k]]
        def edge(c, e, mut=False): return c != e and le[e][lam(c)] and (mut or lam(e) != lam(c))
        sinks = [c for c in Xs if not any(edge(c, e) for e in Xs)]
        sources = [c for c in Xs if not any(edge(e, c) for e in Xs)]
        Xa = [q for q in on if q in Rs[k] and le[q][lam(q)] and lam(q) != q]
        def cyc(mut, base=None):
            Sx = set(Xs if base is None else base)
            while True:
                T = {c for c in Sx if any(edge(c, e, mut) for e in Sx)}
                if T == Sx: return sorted(Sx)
                Sx = T
        if col in ('NCC', 'NCCm'): assert cyc(col == 'NCCm'), 'cycle replay'
        if col == 'NCCa': assert cyc(False, Xa), 'cycle replay a'
        if col in ('NCCr', 'NCCrH', 'NCCrA'): assert cyc(False, [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]), 'cycle replay r'
        if col in NEWCOLS:
            Ssol = [q for q in on if v('S', col, q) in val]; assert Ssol, 'S empty'
            rowsr = [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]
            assert all(q in rowsr and any(edge(q, e) for e in Ssol) for q in Ssol), 'S succ-closed replay'
            htu = lambda x, b0: not any(h[y] >= b0 and le[x][y] and le[F[x][y]][x] for y in range(n))
            if col in ('WB3', 'WB4'):
                assert all(htu(x, k + 2) for x in range(n) if h[x] <= k - 1), 'HU replay'
                assert htu(0, 3 if col == 'WB3' else 4), 'base band replay'
                base = None
            else:
                Ed = [(c, e) for c in Ssol for e in Ssol if edge(c, e)]
                trip = {L.meet[c][e] for (c, e) in Ed for (e2, f) in Ed if e2 == e and f != c and L.meet[e][f] == L.meet[c][e]}
                base = []
                for t in range(n):
                    if h[t] != k - 2 or not all(le[t][q] for q in Ssol): continue
                    c1 = htu(t, k + 2) if col in ('TG', 'EG', 'M1', 'M1x', 'M3') else True
                    if col == 'M1x': c1 = c1 and not any(all(le[u][q] for q in Ssol) for u in L.covers_up[t])
                    c2 = all(htu(L.meet[c][e], k + 2) for c, e in Ed if le[t][L.meet[c][e]]) if col in ('EG', 'M2') else True
                    c3 = all(htu(x, k + 2) for x in trip if le[t][x]) if col == 'TG' else True
                    if col == 'M3': c2 = all(htu(L.meet[c][e], k + 2) for c, e in Ed if le[t][L.meet[c][e]] and L.meet[c][e] not in trip)
                    if c1 and c2 and c3: base.append(t)
                assert base, 'base/HT replay'
            mt = Ssol[0]
            for q in Ssol: mt = L.meet[mt][q]
            out.append((col, 'SAT', dict(F=F, cycle=sorted(Ssol), lam=[lam(q) for q in sorted(Ssol)], meet=mt, hmeet=h[mt], base=base)))
            continue
        if col in ('NCCd', 'CBy', 'CBm'):
            Ssol = [q for q in on if v('S', col, q) in val]; assert Ssol, 'S empty'
            rowsr = [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]
            assert all(q in rowsr and any(edge(q, e) for e in Ssol) for q in Ssol), 'S succ-closed replay'
            if col == 'NCCd':
                mt = Ssol[0]
                for q in Ssol: mt = L.meet[mt][q]
                assert mt != 0, 'meet replay'
                for a in [a for a in ABL if a[:2] == 'RU']:
                    ts = [t for t in range(n) if h[t] == 1 and all(le[t][q] for q in Ssol) and not any(le[t][x] and h[x] <= int(a[2:]) and le[x][y] and le[F[x][y]][x] for x in range(n) for y in range(n) if h[y] >= k + 2)]
                    assert ts, 'RU replay'
            else:
                hb = k if col == 'CBy' else k + 1
                assert not any(h[r] == hb and F[0][r] == 0 and F[r][top] == top and le[r][lam(c)] for c in Ssol for r in range(n)), 'bridge-on-line replay'
            out.append((col, 'SAT', dict(F=F, cycle=sorted(Ssol), lam=[lam(q) for q in sorted(Ssol)], meet=None, hmeet=None, X=Xs, sinks=sinks, good=[])))
            continue
        hi = [y for y in range(n) if h[y] >= k + 2]; viol = lambda x: any(le[F[x][y]][x] for y in hi)
        for a0 in ABL:
            if a0[:2] == 'HU': assert not any(le[x][y] and le[F[x][y]][x] for x in range(n) if h[x] <= int(a0[2:]) for y in hi), 'HU replay'
            if a0[:2] == 'HX': assert not any(le[x][y] and le[F[x][y]][x] for x in range(n) if h[x] in set(int(ch) for ch in a0[2:]) for y in hi), 'HX replay'
            if a0[:2] == 'NB': assert all(u in Rs[h[u]] for u in range(1, n) if h[u] <= int(a0[2:]) and B[u] == u), 'NB replay'
            if a0[:2] == 'TO': assert top not in Rs[int(a0[2:])], 'TO replay'
            if a0[:2] == 'TA': assert not any(F[r][top] == top for r in Rs[int(a0[2:])]), 'TA replay'
            if a0[:2] == 'TL': assert not any(F[r][top] == top for r in Rs[int(a0[2:])] if h[r] <= k - 1), 'TL replay'
            if a0[:2] == 'TH': assert not any(F[r][top] == top for r in Rs[int(a0[2:])] if h[r] > k - 1), 'TH replay'
            if a0[:2] == 'BL': assert not any(h[r] == k and F[0][r] == 0 and F[r][top] == top and le[r][lam(q)] for r in range(n) for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q), 'BL replay'
            if a0[:2] in ('BH', 'BK', 'BJ'): assert not any((h[r] >= k if a0[:2] == 'BH' else h[r] == (k + 1 if a0[:2] == 'BK' else k)) and F[0][r] == 0 and F[r][top] == top for r in range(n)), a0 + ' replay'
            if a0[:2] in ('LF', 'LG'): assert not any(F[lam(q)][top] == top and (a0[:2] == 'LG' or lam(q) in Rs[int(a0[2:])]) for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q), a0 + ' replay'
            if a0[:2] == 'TB': assert B[top] not in Rs[int(a0[2:])], 'TB replay'
            if a0[:2] == 'TK': assert not any(viol(x) for x in Rs[int(a0[2:])]), 'TK replay'
        if col == 'NCCrH': assert not any(viol(x) for x in Rs[k - 1] if h[x] >= k), 'NCCrH replay'
        if col == 'NCCrA': assert not any(viol(x) for r0 in Rs[k - 2] for x in range(n) if le[x][A[r0]]), 'NCCrA replay'
        if col == 'NCCt': assert cyc(False), 'cycle replay t'
        if col[:3] in ('MCc', 'MCh', 'MCn'):
            M = int(col[3:])
            cy = [next(q for q in on if v('MP', col, i, q) in val) for i in range(M)]
            assert len(set(cy)) == M
            for i in range(M):
                c0 = cy[i]; e0 = cy[(i + 1) % M]
                assert lam(c0) != top and le[c0][lam(c0)] and lam(c0) != c0, 'row'
                assert edge(c0, e0), 'cycle edge'
                if col[:3] in ('MCc', 'MCn'):
                    for j in range(M):
                        if j not in (i, (i + 1) % M): assert not edge(c0, cy[j]), 'chord'
            mt = cy[0]
            for q in cy: mt = L.meet[mt][q]
            assert col[:3] == 'MCn' or all(not le[F[mt][y]][mt] for y in range(n) if h[y] >= k + 2), 'HT at meet'
            out.append((col, 'SAT', dict(F=F, cycle=cy, lam=[lam(q) for q in cy], meet=mt, hmeet=h[mt])))
            continue
        if col == 'NCCc':
            Cy = cyc(False, [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]); assert Cy, 'cycle replay c'
            for s0 in range(n):
                if h[s0] == k - 1: assert not cyc(False, [q for q in Cy if le[s0][q]]), 'acyclic-above replay'
        if col == 'NCCn':
            Cy = cyc(False, [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]); assert Cy, 'cycle replay n'
            assert not [s0 for s0 in range(n) if h[s0] == k - 1 and all(le[s0][q] for q in Cy)], 'cover replay n'
        if col == 'SK': assert not any(good(c) for c in sinks)
        if col == 'SKm': assert any(not good(c) for c in sinks)
        if col == 'SKs': assert not any(good(c) for c in sources)
        if col == 'SKr': assert Xs and not any(le[c][A[c]] and A[c] != c for c in sinks)
        if col == 'SKf': assert Xs and not any(good(c) and not (le[c][A[c]] and A[c] != c) for c in sinks)
        out.append((col, 'SAT', dict(F=F, X=Xs, sinks=sinks, good=[q for q in on if q in Rs[k] and good(q)], lam={q: lam(q) for q in Xs})))
    S.delete()
    return out

T = collections.Counter(); models = []
for idx, L in enumerate(lattices(rest)):
    if part and idx % part[1] != part[0]: continue
    t0 = time.time(); r = run(L)
    if r is None: continue
    w = max(sum(1 for z in range(L.n) if L.rank[z] == lv) for lv in range(L.height + 1))
    line = []
    for col, st, m in r:
        T[col, st] += 1
        if m and 'cycle' in m: line.append(f"{col}:{st}(cycle={m['cycle']} lam={m['lam']} meet={m['meet']} h={m['hmeet']} base={m.get('base')})")
        else: line.append(f'{col}:{st}' + (f"(X={m['X']} sinks={m['sinks']} good={m['good']})" if m and col != 'vac' else ''))
        if m: models.append(dict(col=col, idx=idx, sets=L.S, F=m['F'], k=k))
    print(f'  #{idx} n={L.n} H={L.height} w={w} ' + ' '.join(line) + f' {time.time() - t0:.0f}s', flush=True)
print('TOTAL', dict(T), flush=True)
if models: json.dump(models, open('../runs/ex370_' + '_'.join(COLS) + '_' + '_'.join([str(k)] + [a.replace('/', '').replace('.json', '')[-24:] for a in rest[:5]] + ([f'p{part[0]}'] if part else [])) + '.json', 'w'))
