"""§34.3z⁴⁰⁹ cc409.py = direct408/cc408g.py + BOg, BOu, BOt: BJn with NO HT at trace atoms (HU_0 kept), replaced by the
hingeK_U outputs at the edge-meet atoms: for every edge p -> c in S with lam_c !<= lam_p, atom t <= p ^ c, and T with
lam_p v lam_c <= T and F(t,T) <= T: c <= F(t,T) v t.  BOu: only for T <= x v J (x the selected BJ witness).
BOt (mutant): only at T = top.  SAT = x with F(x,J) <= x and J !<= x."""
"""§34.3z⁴⁰⁸ cc408g.py = cc408h.py + BJG: BJn with HT only at edge-meet atoms (t <= c ^ e, c -> e an edge inside S)."""
"""§34.3z⁴⁰⁸ cc408h.py = verdict407/cc407f.py + BJH, FCH: BJn / FCn with HT only at hub atoms (trace atoms below >= 2 rows of S)."""
"""§34.3z⁴⁰⁷ cc407f.py = brief407 cc407.py + columns (one-hot; column-J chain one-hot per index, g(x,w) ⟸ F(x,J) = w):
  FCn  SAT = S, J ≠ ⊤, HT at every trace atom, some chain point x (x_0 = ⊥, x_{i+1} = F(x_i,J)) with J ≰ x, F(⊥,x) ≠ ⊥.
       SAT refutes FlatCross(2).
  FCp  mutant: FCn with HT only at the atoms t ≤ p."""
"""brief407 cc407.py = direct406/cc406.py + columns JPX, JPX0, JPXp, BJn, BJp, WS, WSN, RJTh (see NEW7 docstring)."""
"""§34.3z⁴⁰⁶ cc406.py = brief405/probes/cc405.py + JBt: JB (no flat y with J ≤ F(y,J)) plus HT at every atom below a row
of S (every high B ≥ t). Run under HU0+ST2: SAT refutes TraceJBridge (HU_0 + trace HT ⟹ JBridge)."""
"""brief405 cc405.py = direct404/cc8k.py + columns written for brief run 60 (from the statements):
  exact stage indicators (both directions, no world flag needed): R1e(y) <=> F(bot,y) = bot or y <= a(bot);
  R2e(x) <=> R1e(x) or (exists y: R1e(y) and x <= a(y)) or (exists z: R1e(z) and F(z,x) <= z)   [mem_succ_iff;
  x <= a(y) <=> exists w >= x with w <= F(y,w); b(x) in R_1 <=> some z in R_1 has F(z,x) <= z]
  XA2  SAT = cycle set S (J = join of its lines, pinned) and x with x in R_2, J !<= x, F(x,J) not in R_2,
       J !<= F(x,J): refutes CrossStep_2 (col_J maps R_2 into R_2 u up(J)), the lead of brief run 60
  XA1  same with R_1 (mutant; CrossStep_1)
  XAT  same with column top in place of J in the step (x' = F(x,top)): the nearest refuted relative (at x = bot it is
       UStage2 "u in R_2 or J <= u", refuted by s404_ustage2_hu1_k2_U8R4)
  LXT  SAT = (a cycle set S exists) and a nonempty set T of rows (any rows, q < lam_q) with B = join of their
       landings (pinned) and x in R_2, B !<= x, F(x,B) not in R_2, B !<= F(x,B): refutes LineCrossStep_2
       (CrossStep at every join of landings; T = S is XA2)
  JTU  room: SAT = cycle set with J = top and u = F(bot,top) not flat   ("u flat at J = top" refuted; mutant of U2T)
  JTB  room: JTU and b(u) not flat (no flat z with F(z,u) <= z)
  RJ2  room: SAT = cycle set S and some x with x not in R_2 and J !<= x (a point that could be a failing chain point
       of ChainCross_2 / a failing image of CrossStep_2); unsat = both statements are vacuously true on the lattice
  RJT  room: SAT = cycle set with J = top and top not in R_2 (room for UStage2-at-top and for both statements at J = top)
  JB   SAT = cycle set S such that no flat y (F(bot,y) = bot) has J <= F(y,J): refutes JBridge(2) (the relative bridge;
       JBridge => J <= a(y), y in R_1 => J in R_2, mem_two_of_flatLine_gfp)
  JBT  same with column top: no flat y with F(y,top) = top (mutant: BridgeAny(2), refuted s401_stagec1p_bifixed_k2_gen28)
  JTN  mutant of TopJoin(2): SAT = cycle set with J = top and top not in R_1 (u != bot); TopJoin(2) itself is RJT
  JN   vacuity: SAT = cycle set with J != top (the hypothesis world of JFlat!=top)
  RT2  room: SAT = cycle set and top not in R_2 (the hypothesis of TopBandK(2); unsat = R_2 = L in every model)
  XC2/XC1/U2T/JFn/JT/JF as in cc8k (inherited, unchanged).
Every SAT model is replayed by brute force (exact stages) before it is reported.
"""
"""§34.3z⁴⁰⁴ cc8k.py = cc8j.py + column U2T (SAT = J = ⊤ and u ∉ R_2: refutes UStage2⊤, UStage2 at J = ⊤), JT (vacuity: SAT = a cycle set with J = ⊤) and columns AUMn (as AUM with u not flat; env AUMH3=1 restricts y to height 3) and AUM (SAT = some maximal flat y has u ≰ a(y): refutes "every maximal flat point is an a-route
  witness") and column AUT: as AU (u below a(y) for no y ∈ R_1) while HT holds at every atom below a row
  of S, at every high B (run under HU_0: SAT refutes "trace HT ⟹ AStage2")
cc8j.py = cc8i.py + columns
  UB  SAT = u = F(⊥,⊤) is not flat and no flat y is full (F(y,⊤) = ⊤): refutes FlatOrBridge(2)
  BR  SAT = no flat y is full (mutant: Bridge(2))
cc8i.py = cc8h.py + columns (all need ST2; a(·) via the one-directional Q):
  AU  SAT = u = F(⊥,⊤) lies below a(y) for no y ∈ R_1 (refutes "UStage2 by the a-route")
  LU  SAT = S such that no line λ_c (c ∈ S) is flat with u ≤ a(λ_c)
  LJ  SAT = S such that no line λ_c (c ∈ S) is flat with J ≤ a(λ_c)  (J = ⋁ λ_c; LJ ⟹ J ∈ R_2)
  LJA SAT = S with some line λ_c not flat or J ≰ a(λ_c)  (mutant: the ∀-line form)
cc8h.py = cc8g.py + columns U1 (SAT = u ∉ R_1: mutant of UStage2) and JPT (SAT = S with J ≰ F(F(⊥,J), J) while HT holds at every atom t lying
below some row of S, at every high B ≥ t: refutes JoinPost0_tr, brief run 59 P3; run under HU0).
cc8g.py = cc8f.py + columns XC2 (SAT = S whose column-J chain x_0 = ⊥, x_{i+1} = F(x_i, J) has a point
x_i ∉ R_2 with J ≰ x_i: refutes ChainCross_2), CC1 (same with R_1: mutant), U2 (SAT = u = F(⊥,⊤) ∉ R_2: refutes
UStage2), JFn (SAT = S with J ≠ ⊤ and F(⊥, F(⊥,J)) ≠ ⊥: refutes JFlat≠⊤). Chain pointers X(i,·) are exactly one-hot:
X(0) = {⊥}, forward clauses X(i,x) ∧ J=z ∧ F(x,z)=w ⟹ X(i+1,w), at most one per i. All need ST2.
§34.3z⁴⁰² cc8f.py = cc8e.py + columns JF (SAT = S whose landing join J has F(⊥, F(⊥,J)) ≠ ⊥: one-hot f(⊥,J,p) ∧
f(⊥,p,⊥) forbidden) and JS2 (SAT = S with J ∉ R_2; stage variable R(2,·) forced one-directionally, needs ST2).
Base: cc8e.py = cc8d.py + column JP0: SAT = S whose landing join J = ⋁_{c∈S} λ_c (one-hot point: an upper bound of
every landing of S, no lower cover of it is one) has J ≰ F(F(⊥,J), J) (one-hot f(⊥,J,p), shadow U(p,J,J) forbidden).
SAT refutes JoinPost0(2). Base: cc8d.py = cc8c.py + column LH: SAT = S with a member c whose landing λ_c is NOT below a(u), u = F(⊥,⊤)
(clauses: chosen c in S; LAND(c, z) ∧ w <= F(⊥,⊤) ∧ z <= a(w) forbidden). SAT refutes LineHub(2).
Base: cc8c.py = brief401/probes/cc8b.py + columns (worker, written from the statements):
  JA2  SAT = a nonempty successor-closed set S of height-k rows in which NO internal edge join λ_c ⊔ λ_e lies in
       ↓(R_1 ∪ a(R_1)): join ∉ R_1 and join ≰ a(x) for every x ∈ R_1.          SAT refutes ARoute(2)
  JH   SAT = S in which no internal edge join lies below a(u), u = F(⊥,⊤).     SAT refutes HubRoute(2)
  Encoding: Q(x, j) is forced by any post-fixed y >= j of row x (a(x) is one), R(1, ·) is forced by R_0, a, b⁻¹; both
  one-directional, so a real model satisfies the clauses and UNSAT is sound; SAT is replayed with exact a, stages.
  JH uses the shadow U(⊥, ⊤, w) (w <= F(⊥,⊤)) and monotonicity of a: join <= a(w) for some w <= u iff join <= a(u).
  Needs a stage flag (ST2 suffices for both columns).
"""
"""brief401 cc8b.py = verdict375/cc8.py + world flags BY0 (b top = top: no x != top with F(x,top) <= x) and AZ0 (a bot = bot:
no y != bot with y <= F(bot,y)), the bi-fixed residue of frontier §3 (cutMaps_all_of_diagFree_bTop, a_bot_of_diagFree).
Both are written as unit clauses on the one-hot F and re-asserted by brute force in the replay.
World flag RTj: R_j tight (every w in R_j has h w <= j); with TO/TK it uses the same one-directional stage variables
(sound for UNSAT; SAT replayed with exact stages). W(2) minus its third clause = RT3 (h top >= 4 gives top not in R_3).
World flag EHj: R_j of height <= k+1 (the first entry clause of tight_succ_iff at j = k); AHj: h(a x) <= k+1 for
x in R_j (Q(x,u) is forced by u <= y <= F(x,y), so forbidding it is sound). tight_succ_iff: RT3 <=> EH2 + AH2 + TK2.
World flag STj: build the stage variables up to R_j, no constraint (used by the JE columns).
Columns JEj (j = 1, 2, 3; needs a stage flag with index >= j, e.g. ST3): SAT = a nonempty successor-closed set S of
height-k rows (q < lam_q, any stage) such that EVERY edge c -> e inside S has lam_c v lam_e NOT in R_j. SAT refutes
EdgeJoinStage_j(k): "every nonempty successor-closed S has an edge inside S whose line join lies in R_j". The replay
recomputes the exact stages and checks every internal edge of the returned S.
Column HY (hypothesis-model column): the world flags alone, no cycle required (SAT = the world has a model on the lattice)."""
"""§34.3z³⁷⁵ (verdict on brief run 48): cc8.py = cc6.py + world flag BRm: no bridge of height >= m (no r with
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
import sys, os, json, json, time, collections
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
print('k', k, 'cols', COLS, 'world', WORLD, 'corpus', rest, 'part', part, '| every column: SAT = a counterexample/room model exists on the lattice (see docstring); XA2 SAT refutes CrossStep_2, LXT SAT refutes LineCrossStep_2, XC2 SAT refutes ChainCross_2, U2T SAT refutes UStage2-at-top, JFn SAT refutes JFlat!=top; JT/JTU/JTB/CY are room/vacuity columns', flush=True)

NEW7 = ('JPX', 'JPX0', 'JPXp', 'BJn', 'BJp', 'WS', 'WSN', 'RJTh', 'WSC', 'PPn', 'PPp', 'JFX', 'JPPn', 'FCn', 'FCp', 'BJH', 'FCH', 'BJG', 'BOg', 'BOu', 'BOt')
"""brief407 columns (all SAT = a counterexample/room model on the lattice; run with world HU0 (+ST2 for RJTh)):
  JPX   HT at every trace atom of S (atoms below a row of S, every high B >= t) and some t in {bot} u trace atoms has
        F(t,J) !<= J.  SAT refutes JointPrefix(2): HU_0 + trace HT => J is F_t-prefixed for t = bot and every trace atom.
  JPX0  same with t = bot only (SAT refutes PJ(2): HU_0 + trace HT => F(bot,J) <= J).
  JPXp  mutant (nearest refuted relative, JFP's hypothesis): HT only at the atoms t <= p = F(bot,J) (any atom), and
        F(bot,J) !<= J. Banked relative: s406_jfp_hu0_k2_U8R4 (p = 1 !<= J).
  BJn   trace HT and some x with J !<= x and F(x,J) <= x.  SAT refutes BJ(2): HU_0 + trace HT => J <= b(J).
  BJp   mutant: BJn with HT only at the atoms t <= p (any atom). Banked relative: s406_jbridge_hu0_k2_U8R4 has b(J) !>= J.
  WS    sampler: trace HT and J != top (no conclusion); env SEED adds random assumptions (SAMPLES ONLY).
  WSN   sampler: trace HT, any J.
  WSC   room (change-edge dimension): trace HT, J != top, and S has an internal edge c -> e with c meet e = bot.
  PPn   trace HT and F(p,J) !<= J (p = F(bot,J)).  SAT refutes PPre(2): HU_0 + trace HT => F(p,J) <= J.
  PPp   mutant (nearest refuted relative, JFP's hypothesis): HT only at the atoms t <= p, and F(p,J) !<= J.
        Banked relative: s406_jfp_hu0_k2_U8R4 (p = 1 !<= J, so F(p,J) !<= J).
  JFX   trace HT and F(p,J) != J.  SAT refutes JFix(2): HU_0 + trace HT => F(p,J) = J (= JoinPost0 and PPre).
  JPPn  trace HT and some t in {bot} u {trace atoms t <= p} has F(t,J) !<= J.  SAT refutes JointPrefix_p(2):
        HU_0 + trace HT => F(bot,J) <= J and F(t,J) <= J for every trace atom t <= p = F(bot,J).
        (PPre and JFix are refuted by the bank: s403_ustage1_hu1_k2_gen28, s404_maxflat_hu1_k2_gen28,
        s405_crossstep2_hu1_k2_U8R4; JointPrefix (all trace atoms) by run 2 on gl_U8_R4_s3.) Mutant: JPXp.
  RJTh  room (question 4): J = top and top not in R_2 (exact two-way R_2 certificate as in cc405 RJT), NO trace HT;
        run under HU0+ST2. SAT = TopJoin's J = top half has room under HU_0 alone.
"""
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
    if any(w[:2] in ('TK', 'TO', 'TH', 'TL', 'RT', 'EH', 'AH', 'ST') for w in WF):
        j = max(int(w[2:]) for w in WF if w[:2] in ('TK', 'TO', 'TH', 'TL', 'RT', 'EH', 'AH', 'ST'))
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
            if w0[:2] == 'RT':
                for w in range(n):
                    if h[w] > jj: add([-R(jj, w)])
            if w0[:2] == 'EH':
                for w in range(n):
                    if h[w] > k + 1: add([-R(jj, w)])
            if w0[:2] == 'AH':
                for x in range(n):
                    for u0 in range(n):
                        if h[u0] >= k + 2: add([-R(jj, x), -Q(x, u0)])
            if w0[:2] in ('TH', 'TL'):
                for r in range(n):
                    if (h[r] >= k) == (w0[:2] == 'TH'): add([-R(jj, r), -f(r, top, top)])
            if w0[:2] == 'TK':
                for x in range(n):
                    for y in range(n):
                        if h[y] >= k + 2: add([-R(jj, x), -pre(x, y)])
    for w0 in WF:
        if w0[:2] == 'AB': add([U(0, y, y) for y in range(1, n)])
        if w0[:2] == 'BY':
            for x in range(n):
                if x != top:
                    for w in range(n):
                        if le[w][x]: add([-f(x, top, w)])
        if w0[:2] == 'AZ':
            for y in range(1, n):
                for w in range(n):
                    if le[y][w]: add([-f(0, y, w)])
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
    if WF[0][:2] in ('TK', 'TO', 'HU', 'TH', 'TL', 'BJ', 'AB', 'BR', 'BY', 'AZ', 'RT', 'EH', 'AH', 'ST'): pass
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
    if col != 'HY': add([Sm(q) for q in rowsk])
    for q in rowsk:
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
    if col in ('JP0', 'JF', 'JS2', 'XC2', 'XC1', 'JFn', 'JPT', 'LJ', 'LJA', 'U2T', 'JT', 'XA2', 'XA1', 'XAT', 'JTU', 'JTB', 'RJ2', 'RJT', 'RT2', 'JN', 'JB', 'JBt', 'JBT', 'JTN') + NEW7:
        Jv = lambda z: v('JPj', z)
        add([Jv(z) for z in range(n)])
        for z in range(n):
            for z2 in range(z + 1, n): add([-Jv(z), -Jv(z2)])
        for c in rowsk:
            for z1 in lows:
                if not le[c][z1] or z1 == c: continue
                for z in range(n):
                    if not le[z1][z]: add([-Jv(z), -Sm(c), -LAND(c, z1)])
        for z in range(n):
            for w in L.covers_dn[z]:
                wit = []
                for c in rowsk:
                    for z1 in lows:
                        if le[c][z1] and z1 != c and not le[z1][w]:
                            t = v('JPw', z, w, c, z1); wit.append(t); add([-t, Sm(c)]); add([-t, LAND(c, z1)])
                add([-Jv(z)] + wit)
            if col in ('JP0', 'JPT'):
                for pp in range(n): add([-Jv(z), -f(0, z, pp), -U(pp, z, z)])
            if col == 'JF':
                for pp in range(n): add([-Jv(z), -f(0, z, pp), -f(0, pp, 0)])
            if col == 'JS2': add([-Jv(z), -v('R', 2, z)])
            if col == 'JFn':
                for pp in range(n): add([-Jv(z), -f(0, z, pp), -f(0, pp, 0)])
        if col == 'JFn': add([-Jv(top)])
        if col == 'JT': add([Jv(top)])
        if col == 'JN': add([-Jv(top)])
        if col == 'JTN': add([Jv(top)]); add([-f(0, top, 0)])
        if col == 'JBt':
            for t in range(n):
                if h[t] != 1: continue
                for c in rowsk:
                    if le[t][c]:
                        for B in range(n):
                            if h[B] >= k + 2 and le[t][B]:
                                for w in range(n):
                                    if le[w][t]: add([-Sm(c), -f(t, B, w)])
        if col in ('JPX', 'JPX0', 'BJn', 'WS', 'WSN', 'WSC', 'PPn', 'JFX', 'JPPn', 'FCn'):
            for t in range(n):
                if h[t] != 1: continue
                for c in rowsk:
                    if le[t][c]:
                        for B in range(n):
                            if h[B] >= k + 2 and le[t][B]:
                                for w in range(n):
                                    if le[w][t]: add([-Sm(c), -f(t, B, w)])
        if col == 'BJG':
            for t in range(n):
                if h[t] != 1: continue
                rt = [c for c in rowsk if le[t][c]]
                for c in rt:
                    for e in rt:
                        if e == c: continue
                        for B in range(n):
                            if h[B] >= k + 2 and le[t][B]:
                                for w in range(n):
                                    if le[w][t]: add([-Sm(c), -Sm(e), -E(c, e), -f(t, B, w)])
        if col in ('BOg', 'BOu', 'BOt'):
            LE = lambda c, T: v('BOle', c, T)
            for c in rowsk:
                for T in range(n): iff_or(LE(c, T), [LAND(c, z) for z in lows if le[z][T]])
            for p_ in rowsk:
                for c in rowsk:
                    if c == p_: continue
                    lits = []
                    for z0 in lows:
                        for z1 in lows:
                            if not le[z1][z0]:
                                g = v('BOnlz', p_, c, z0, z1); iff_and(g, [LAND(p_, z0), LAND(c, z1)]); lits.append(g)
                    iff_or(v('BOnl', p_, c), lits)
            if col == 'BOu':
                for T in range(n):
                    ul = []
                    for x in range(n):
                        for z in range(n):
                            if le[T][L.join[x][z]]:
                                g = v('BOug', T, x, z); iff_and(g, [v('BJx', x), Jv(z)]); ul.append(g)
                    iff_or(v('BOuge', T), ul)
            for t in range(n):
                if h[t] != 1: continue
                rt = [c for c in rowsk if le[t][c]]
                for p_ in rt:
                    for c in rt:
                        if c == p_: continue
                        for T in range(n):
                            if col == 'BOt' and T != top: continue
                            for w in range(n):
                                if le[w][T] and not le[c][L.join[w][t]]:
                                    cl = [-Sm(p_), -Sm(c), -E(p_, c), -v('BOnl', p_, c), -LE(p_, T), -LE(c, T), -f(t, T, w)]
                                    if col == 'BOu': cl.append(-v('BOuge', T))
                                    add(cl)
        if col in ('BJH', 'FCH'):
            for t in range(n):
                if h[t] != 1: continue
                rt = [c for c in rowsk if le[t][c]]
                for i1, c in enumerate(rt):
                    for c2 in rt[i1 + 1:]:
                        for B in range(n):
                            if h[B] >= k + 2 and le[t][B]:
                                for w in range(n):
                                    if le[w][t]: add([-Sm(c), -Sm(c2), -f(t, B, w)])
        if col in ('JPXp', 'BJp', 'PPp', 'FCp'):
            for t in range(n):
                if h[t] != 1: continue
                for z in range(n):
                    for pp in range(n):
                        if not le[t][pp]: continue
                        for B in range(n):
                            if h[B] >= k + 2 and le[t][B]:
                                for w in range(n):
                                    if le[w][t]: add([-Jv(z), -f(0, z, pp), -f(t, B, w)])
        if col in ('WS', 'WSC'): add([-Jv(top)])
        if col == 'WSC':
            ch = []
            for c in rowsk:
                for e in rowsk:
                    if c != e and L.meet[c][e] == 0:
                        o = v('CHs', c, e); ch.append(o); add([-o, Sm(c)]); add([-o, Sm(e)]); add([-o, E(c, e)])
            add(ch)
        if col in ('JPX', 'JPX0', 'JPXp'):
            cand = [0] + ([t for t in range(n) if h[t] == 1] if col == 'JPX' else [])
            sel = [v('PXs', t) for t in cand]; add(sel)
            for t in cand:
                if t != 0: add([-v('PXs', t)] + [Sm(c) for c in rowsk if le[t][c]])
                for z in range(n):
                    for w in range(n):
                        if le[w][z]: add([-v('PXs', t), -Jv(z), -f(t, z, w)])
        if col == 'JPPn':
            cand = [0] + [t for t in range(n) if h[t] == 1]
            add([v('PQs', t) for t in cand])
            for t in cand:
                if t != 0:
                    add([-v('PQs', t)] + [Sm(c) for c in rowsk if le[t][c]])
                    for z in range(n):
                        for pp in range(n):
                            if not le[t][pp]: add([-v('PQs', t), -Jv(z), -f(0, z, pp)])
                for z in range(n):
                    for w in range(n):
                        if le[w][z]: add([-v('PQs', t), -Jv(z), -f(t, z, w)])
        if col in ('PPn', 'PPp', 'JFX'):
            for z in range(n):
                for pp in range(n):
                    if col == 'JFX': add([-Jv(z), -f(0, z, pp), -f(pp, z, z)])
                    else: add([-Jv(z), -f(0, z, pp)] + [f(pp, z, w) for w in range(n) if not le[w][z]])
        if col in ('FCn', 'FCp', 'FCH'):
            add([-Jv(top)])
            for x in range(n):
                for z in range(n):
                    for w in range(n): add([-Jv(z), -f(x, z, w), v('FCg', x, w)])
            NI = H + 2
            add([v('FCh', 0, 0)])
            for i in range(NI):
                for x in range(n):
                    for x2 in range(x + 1, n): add([-v('FCh', i, x), -v('FCh', i, x2)])
                    if i + 1 < NI:
                        for w in range(n): add([-v('FCh', i, x), -v('FCg', x, w), v('FCh', i + 1, w)])
            wit = []
            for i in range(NI):
                for x in range(n):
                    t = v('FCw', i, x); wit.append(t)
                    add([-t, v('FCh', i, x)]); add([-t, -f(0, x, 0)])
                    for z in range(n):
                        if le[z][x]: add([-t, -Jv(z)])
            add(wit)
        if col in ('BJn', 'BJp', 'BJH', 'BJG', 'BOg', 'BOu', 'BOt'):
            sel = [v('BJx', x) for x in range(n)]; add(sel)
            for x in range(n):
                for x2 in range(x + 1, n): add([-v('BJx', x), -v('BJx', x2)])
                for z in range(n):
                    if le[z][x]: add([-v('BJx', x), -Jv(z)])
                    for w in range(n):
                        if not le[w][x]: add([-v('BJx', x), -Jv(z), -f(x, z, w)])
        if col in ('JB', 'JBt'):
            for z in range(n):
                for y in range(n):
                    for w in range(n):
                        if le[z][w]: add([-Jv(z), -f(0, y, 0), -f(y, z, w)])
        if col == 'JBT':
            for y in range(n): add([-f(0, y, 0), -f(y, top, top)])
        if col == 'U2T':
            add([Jv(top)])
            for w in range(n): add([-f(0, top, w), -v('R', 2, w)])
        if col == 'JPT':
            for t in range(n):
                if h[t] != 1: continue
                for c in rowsk:
                    if not le[t][c]: continue
                    for B in range(n):
                        if h[B] >= k + 2 and le[t][B]:
                            for w in range(n):
                                if le[w][t]: add([-Sm(c), -f(t, B, w)])
        if col in ('XC2', 'XC1'):
            assert ('R', 2, 0) in ids, 'XC needs stage variables (flag ST2)'
            ri = 2 if col == 'XC2' else 1
            X = lambda i, w: v('CX', i, w); NI = L.height + 2
            add([X(0, 0)]); [add([-X(0, w)]) for w in range(1, n)]
            for i in range(NI):
                for w in range(n):
                    for w2 in range(w + 1, n): add([-X(i + 1, w), -X(i + 1, w2)])
                for x in range(n):
                    for z in range(n):
                        for w in range(n): add([-X(i, x), -Jv(z), -f(x, z, w), X(i + 1, w)])
            sel = []
            for i in range(NI + 1):
                for w in range(n):
                    t = v('CCsel', i, w); sel.append(t)
                    add([-t, X(i, w)]); add([-t, -v('R', ri, w)])
                    for z in range(n):
                        if le[z][w]: add([-t, -Jv(z)])
            add(sel)
    NEWC = ('XA2', 'XA1', 'XAT', 'LXT', 'JTU', 'JTB', 'RJ2', 'RJT', 'RT2', 'RJTh')
    if col in NEWC:
        pe = lambda x, y: v('pe', x, y)
        for x in range(n):
            for y in range(n): iff_or(pe(x, y), [f(x, y, w) for w in range(n) if le[w][x]])
        Qe = lambda y, x: v('Qe', y, x)
        for y in range(n):
            for x in range(n): iff_or(Qe(y, x), [U(y, w, w) for w in range(n) if le[x][w]])
        R1e = lambda y: v('R1e', y)
        for y in range(n): iff_or(R1e(y), [f(0, y, 0), Qe(0, y)])
        R2e = lambda x: v('R2e', x)
        for x in range(n):
            ors = [R1e(x)]
            for y in range(n):
                t = v('AY', y, x); iff_and(t, [R1e(y), Qe(y, x)]); ors.append(t)
                t = v('BZ', y, x); iff_and(t, [R1e(y), pe(y, x)]); ors.append(t)
            iff_or(R2e(x), ors)
        if col == 'RJ2':
            sl = [v('RJx', x) for x in range(n)]; add(sl)
            for x in range(n):
                for x2 in range(x + 1, n): add([-v('RJx', x), -v('RJx', x2)])
                add([-v('RJx', x), -R2e(x)])
                for z in range(n):
                    if le[z][x]: add([-v('RJx', x), -v('JPj', z)])
        if col in ('RJT', 'RT2', 'RJTh'):
            add([-R2e(top)])
            if col in ('RJT', 'RJTh'): add([v('JPj', top)])
        if col in ('JTU', 'JTB'):
            add([v('JPj', top)])
            for w in range(n): add([-f(0, top, w), -f(0, w, 0)])
            if col == 'JTB':
                for w in range(n):
                    for z in range(n): add([-f(0, top, w), -f(0, z, 0), -pe(z, w)])
        if col in ('XA2', 'XA1', 'XAT', 'LXT'):
            Rst = R1e if col == 'XA1' else R2e
            if col == 'LXT':
                Tm = lambda q: v('Tm', q); add([Tm(q) for q in rowsk])
                for q in rowsk: add([-Tm(q), X[q]])
                Bv = lambda z: v('LB', z); add([Bv(z) for z in range(n)])
                for z in range(n):
                    for z2 in range(z + 1, n): add([-Bv(z), -Bv(z2)])
                for c in rowsk:
                    for z1 in lows:
                        if not le[c][z1] or z1 == c: continue
                        for z in range(n):
                            if not le[z1][z]: add([-Bv(z), -Tm(c), -LAND(c, z1)])
                for z in range(n):
                    for w in L.covers_dn[z]:
                        wit = []
                        for c in rowsk:
                            for z1 in lows:
                                if le[c][z1] and z1 != c and not le[z1][w]:
                                    t = v('LBw', z, w, c, z1); wit.append(t); add([-t, Tm(c)]); add([-t, LAND(c, z1)])
                        add([-Bv(z)] + wit)
            else:
                Bv = lambda z: v('JPj', z)
            Xs_ = lambda x: v('XAx', x); add([Xs_(x) for x in range(n)])
            for x in range(n):
                for x2 in range(x + 1, n): add([-Xs_(x), -Xs_(x2)])
            for x in range(n):
                add([-Xs_(x), R2e(x) if col != 'XA1' else R1e(x)])
                for z in range(n):
                    if le[z][x]: add([-Xs_(x), -Bv(z)])
                    col2 = top if col == 'XAT' else z
                    for w in range(n):
                        add([-Xs_(x), -Bv(z), -f(x, col2, w), -Rst(w)])
                        if le[z][w]: add([-Xs_(x), -Bv(z), -f(x, col2, w)])
    if col in ('UB', 'BR'):
        for y in range(n): add([-f(0, y, 0), -f(y, top, top)])
        if col == 'UB':
            for w in range(n): add([-f(0, top, w), -f(0, w, 0)])
    if col in ('AU', 'AUT', 'AUM', 'AUMn', 'LU', 'LJ', 'LJA'):
        assert ('R', 2, 0) in ids, 'needs ST2'
        Qv = lambda x, w: v('Q', x, w)
        if col == 'AUT':
            for t in range(n):
                if h[t] != 1: continue
                for c in rowsk:
                    if not le[t][c]: continue
                    for B in range(n):
                        if h[B] >= k + 2 and le[t][B]:
                            for w in range(n):
                                if le[w][t]: add([-Sm(c), -f(t, B, w)])
        if col == 'AUMn':
            for w in range(n): add([-f(0, top, w), -f(0, w, 0)])
        H3 = os.environ.get('AUMH3') == '1'
        if col in ('AUM', 'AUMn'):
            sel = [v('AUMs', y) for y in range(n)]; add(sel)
            for y in range(n):
                if H3 and h[y] != 3: add([-sel[y]])
                add([-sel[y], f(0, y, 0)])
                for w2 in L.covers_up[y]: add([-sel[y], -f(0, w2, 0)])
                for w in range(n): add([-sel[y], -Qv(y, w), -f(0, top, w)])
        if col in ('AU', 'AUT'):
            for y in range(n):
                for w in range(n): add([-v('R', 1, y), -Qv(y, w), -f(0, top, w)])
        for c in rowsk:
            for z1 in lows:
                if not le[c][z1] or z1 == c: continue
                if col == 'LU':
                    for w in range(n): add([-Sm(c), -LAND(c, z1), -f(0, z1, 0), -Qv(z1, w), -f(0, top, w)])
                if col == 'LJ':
                    for z in range(n): add([-Sm(c), -LAND(c, z1), -f(0, z1, 0), -Qv(z1, z), -v('JPj', z)])
        if col == 'LJA':
            sel = []
            for c in rowsk:
                for z1 in lows:
                    if not le[c][z1] or z1 == c: continue
                    t = v('LJAs', c, z1); sel.append(t); add([-t, Sm(c)]); add([-t, LAND(c, z1)])
                    g = v('LJAg', c, z1)  # g: z1 flat (then J must not be below a(z1))
                    add([-g, f(0, z1, 0)]); add([g, -f(0, z1, 0)])
                    for z in range(n): add([-t, -g, -Qv(z1, z), -v('JPj', z)])
            add(sel)
    if col in ('U2', 'U1'):
        assert ('R', 2, 0) in ids, 'U2 needs stage variables (flag ST2)'
        for w in range(n): add([-f(0, top, w), -v('R', 2 if col == 'U2' else 1, w)])
    if col == 'LH':
        add([v('LHc', c) for c in rowsk])
        for c in rowsk:
            add([-v('LHc', c), Sm(c)])
            for z in lows:
                if not le[c][z] or z == c: continue
                for w in range(n): add([-v('LHc', c), -LAND(c, z), -U(0, top, w), -v('Q', w, z)])
    if col in ('JA2', 'JH'):
        assert ('R', 1, 0) in ids, 'JA2/JH need stage variables (flag ST2)'
        for c in rowsk:
            for e in rowsk:
                if c == e: continue
                Ece = E(c, e)
                for z1 in lows:
                    if not le[c][z1] or z1 == c: continue
                    for z2 in lows:
                        if not le[e][z2] or z2 == e: continue
                        jz = L.join[z1][z2]
                        g = [-Sm(c), -Sm(e), -Ece, -LAND(c, z1), -LAND(e, z2)]
                        if col == 'JA2':
                            add(g + [-v('R', 1, jz)])
                            for x in range(n): add(g + [-v('R', 1, x), -v('Q', x, jz)])
                        else:
                            for w in range(n): add(g + [-U(0, top, w), -v('Q', w, jz)])
    if col[:2] == 'JE':
        jj = int(col[2:]); Rv = lambda w: v('R', jj, w)
        assert ('R', jj, 0) in ids, 'JE needs stage variables up to its index (flag STj)'
        for c in rowsk:
            for e in rowsk:
                if c == e: continue
                Ece = E(c, e)
                for z1 in lows:
                    if not le[c][z1] or z1 == c: continue
                    for z2 in lows:
                        if not le[e][z2] or z2 == e: continue
                        jz = L.join[z1][z2] if hasattr(L, 'join') else None
                        add([-Sm(c), -Sm(e), -Ece, -LAND(c, z1), -LAND(e, z2), -Rv(jz)])
    if os.environ.get('FIX'):
        Mx = json.load(open(os.environ['FIX']))
        for x in range(n):
            for y in range(n): add([f(x, y, Mx['F'][x][y])])
        if os.environ.get('FIXS'):
            for q in rowsk: add([Sm(q)] if q in Mx['S'] else [-Sm(q)])
    assum = []
    if col in ('WS', 'WSN') and os.environ.get('SEED'):
        import random
        rg = random.Random(int(os.environ['SEED']) * 1000 + LATIDX)
        for _ in range(int(os.environ.get('NASS', '40'))):
            x = rg.randrange(n); y = rg.randrange(n); w = rg.randrange(n)
            if ('f', x, y, w) in ids: assum.append(-ids[('f', x, y, w)])
        rs = rg.sample(rowsk, max(1, len(rowsk) // 3))
        assum += [ids[('S', q)] for q in rs[:1]]
    if not S.solve(assumptions=assum): return None
    m = set(l for l in S.get_model() if l > 0)
    F = [[next(w for w in range(n) if ids[('f', x, y, w)] in m) for y in range(n)] for x in range(n)]
    global LASTS
    LASTS = [q for q in rowsk if ids[('S', q)] in m]
    global LASTB
    LASTB = None
    if ('XAx', 0) in ids:
        xx = next(x for x in range(n) if ids[('XAx', x)] in m)
        key = 'LB' if ('LB', 0) in ids else 'JPj'
        BB = next(z for z in range(n) if ids[(key, z)] in m)
        LASTB = (BB, xx, [q for q in rowsk if ('Tm', q) in ids and ids[('Tm', q)] in m])
    return F

def replay(L, F, col):
    n = L.n; le = L.le; h = L.rank; top = L.top
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n): assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'monotone'
    WF = WORLD.split('+')
    if any(w[:2] in ('TK', 'TO', 'TH', 'TL', 'RT', 'EH', 'AH', 'ST') for w in WF):
        j = max(int(w[2:]) for w in WF if w[:2] in ('TK', 'TO', 'TH', 'TL', 'RT', 'EH', 'AH', 'ST'))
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
            if w0[:2] == 'RT': assert all(h[w] <= jj for w in Rs[jj]), 'RT'
            if w0[:2] == 'EH': assert all(h[w] <= k + 1 for w in Rs[jj]), 'EH'
            if w0[:2] == 'AH': assert all(h[a(x)] <= k + 1 for x in Rs[jj]), 'AH'
            if w0[:2] in ('TH', 'TL'): assert not any(F[r][top] == top for r in Rs[jj] if (h[r] >= k) == (w0[:2] == 'TH')), w0
    for w0 in WF:
        if w0[:2] == 'AB': assert any(le[y][F[0][y]] for y in range(1, n)), 'AB'
        if w0[:2] == 'BR': assert not any(h[r] >= int(w0[2:]) and F[0][r] == 0 and F[r][top] == top for r in range(n)), 'BR'
        if w0[:2] == 'BJ': assert not any(h[r] == k and F[0][r] == 0 and F[r][top] == top for r in range(n)), 'BJ'
        if w0[:2] == 'BY':
            assert all(not le[F[x][top]][x] for x in range(n) if x != top), 'BY'
        if w0[:2] == 'AZ':
            assert all(not le[y][F[0][y]] for y in range(1, n)), 'AZ'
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
    if col != 'HY': assert core(Xs), 'cycle'
    if col[:2] == 'JE':
        jj = int(col[2:]); Sx = set(LASTS)
        assert Sx and Sx <= set(Xs) and all(any(e in Sx for e in E[c]) for c in Sx), 'S successor-closed'
        for c in Sx:
            for e in E[c]:
                if e in Sx: assert L.join[lam(c)][lam(e)] not in Rs[jj], ('edge join in R_j', c, e)
    if col in ('UB', 'BR'):
        u = F[0][top]
        assert not any(F[0][y] == 0 and F[y][top] == top for y in range(n)), 'UB: a bridge'
        if col == 'UB': assert F[0][u] != 0, 'UB: u flat'
        print(f'    {col} replay ok: u={u} h={h[u]} F(0,u)={F[0][u]} no bridge', flush=True)
    if col in ('AUM', 'AUMn'):
        u = F[0][top]
        if col == 'AUMn': assert F[0][u] != 0, 'AUMn: u flat'
        mx = [y for y in range(n) if F[0][y] == 0 and all(F[0][w2] != 0 for w2 in L.covers_up[y]) and (os.environ.get('AUMH3') != '1' or h[y] == 3)]
        bad = [y for y in mx if not le[u][a(y)]]
        assert bad, 'AUM'
        print(f'    AUM replay ok: u={u} h={h[u]} maximal flat {mx}, not witnesses {bad}, a={[a(y) for y in mx]}', flush=True)
    if col in ('AU', 'AUT', 'LU', 'LJ', 'LJA'):
        u = F[0][top]
        if col == 'AUT':
            Sx = set(LASTS); tr = [t for t in range(n) if h[t] == 1 and any(le[t][c] for c in Sx)]
            assert all(not le[F[t][B]][t] for t in tr for B in range(n) if h[B] >= k + 2 and le[t][B]), 'AUT trace HT'
            assert Sx and all(any(e in Sx for e in E[c]) for c in Sx), 'AUT: S successor-closed'
        if col in ('AU', 'AUT'):
            assert not any(le[u][a(y)] for y in Rs[1]), 'AU'
            print(f'    AU replay ok: u={u} h={h[u]} F(0,u)={F[0][u]}', flush=True)
        else:
            Sx = set(LASTS)
            assert Sx and Sx <= set(Xs) and all(any(e in Sx for e in E[c]) for c in Sx), 'S successor-closed'
            J = 0
            for c in Sx: J = L.join[J][lam(c)]
            lines = sorted({lam(c) for c in Sx})
            tgt = u if col == 'LU' else J
            good = [l for l in lines if F[0][l] == 0 and le[tgt][a(l)]]
            if col in ('LU', 'LJ'): assert not good, (col, good)
            else: assert len(good) < len(lines), 'LJA'
            print(f'    {col} replay ok: S={sorted(Sx)} J={J} u={u} lines={lines} flat={[l for l in lines if F[0][l] == 0]} good={good}', flush=True)
    if col in ('XA2', 'XA1', 'XAT', 'LXT', 'JTU', 'JTB', 'RJ2', 'RJT', 'RT2', 'RJTh'):
        def a2(x):
            u = top
            while F[x][u] != u: u = F[x][u]
            return u
        def b2(y):
            u = 0
            while F[u][y] != u: u = F[u][y]
            return u
        A2 = [a2(x) for x in range(n)]; B2 = [b2(y) for y in range(n)]
        R0 = {0}; g1 = R0 | {A2[0]} | {y for y in range(n) if B2[y] == 0}
        R1x = {w for w in range(n) if any(le[w][g] for g in g1)}
        g2 = R1x | {A2[x] for x in R1x} | {y for y in range(n) if B2[y] in R1x}
        R2x = {w for w in range(n) if any(le[w][g] for g in g2)}
        Sx = set(LASTS)
        assert Sx and Sx <= set(Xs) and all(any(e in Sx for e in E[c]) for c in Sx), 'S successor-closed'
        J = 0
        for c in Sx: J = L.join[J][lam(c)]
        u = F[0][top]
        if col in ('RJ2', 'RJT', 'RT2', 'RJTh'):
            out = [x for x in range(n) if x not in R2x and not le[J][x]]
            if col == 'RJ2': assert out, 'RJ2'
            if col in ('RJT', 'RT2', 'RJTh'): assert top not in R2x, col
            if col in ('RJT', 'RJTh'): assert J == top, 'RJT'
            print(f'    {col} replay ok: S={sorted(Sx)} J={J} u={u} h(u)={h[u]} |R2|={len(R2x)} outside R2 and not >= J: {out[:8]} u in R2: {u in R2x} chain-J: {[0, F[0][J], F[F[0][J]][J]]}', flush=True)
        elif col in ('JTU', 'JTB'):
            assert J == top and F[0][u] != 0, ('JTU', J, u)
            if col == 'JTB': assert B2[u] not in R1x, ('JTB', B2[u])
            print(f'    {col} replay ok: S={sorted(Sx)} J=top u={u} h(u)={h[u]} F(0,u)={F[0][u]} b(u)={B2[u]} u in R2: {u in R2x}', flush=True)
        else:
            if col == 'LXT':
                BB, xx, T = LASTB
                assert T and set(T) <= set(Xs), ('LXT T', T)
                z = 0
                for c in T: z = L.join[z][lam(c)]
                assert z == BB, ('LXT B is the join of the landings of T', z, BB)
                Bs = [BB]
            else:
                Bs = [J]
            Rst = R1x if col == 'XA1' else R2x
            bad = []
            for B in Bs:
                for x in (R1x if col == 'XA1' else R2x):
                    if le[B][x]: continue
                    xp = F[x][top if col == 'XAT' else B]
                    if xp not in Rst and not le[B][xp]: bad.append((B, x, xp))
            assert bad, (col, 'no failing step found by brute force (LXT: B over joins of <= 3 landings)')
            print(f'    {col} replay ok: S={sorted(Sx)} J={J} u={u} h(u)={h[u]} solver (B, x, T) = {LASTB} bad (B, x, x1) = {bad[:4]}', flush=True)
    if col in NEW7 and col != 'RJTh':
        Sx = set(LASTS)
        assert Sx and Sx <= set(Xs) and all(any(e in Sx for e in E[c]) for c in Sx), 'S successor-closed'
        J = 0
        for c in Sx: J = L.join[J][lam(c)]
        p = F[0][J]
        trt = [t for t in range(n) if h[t] == 1 and any(le[t][c] for c in Sx)]
        HTat = lambda t: all(not le[F[t][B]][t] for B in range(n) if h[B] >= k + 2 and le[t][B])
        if col in ('JPX', 'JPX0', 'BJn', 'WS', 'WSN', 'WSC', 'PPn', 'JFX', 'JPPn', 'FCn'): assert all(HTat(t) for t in trt), 'trace HT'
        if col == 'JPPn': assert any(not le[F[t][J]][J] for t in [0] + [t for t in trt if le[t][p]]), 'JointPrefix_p'
        if col in ('PPn', 'PPp'): assert not le[F[p][J]][J], 'PPre'
        if col == 'JFX': assert F[p][J] != J, 'JFix'
        if col == 'WSC': assert J != top and any(L.meet[c][e] == 0 for c in Sx for e in E[c] if e in Sx), 'WSC change edge'
        if col in ('JPXp', 'BJp', 'PPp', 'FCp'): assert all(HTat(t) for t in range(n) if h[t] == 1 and le[t][p]), 'HT at atoms <= p'
        if col == 'JPX': assert any(not le[F[t][J]][J] for t in [0] + trt), 'JPX'
        if col in ('JPX0', 'JPXp'): assert not le[p][J], 'PJ'
        if col in ('BJH', 'FCH'):
            hub = [t for t in trt if sum(1 for c in Sx if le[t][c]) >= 2]
            assert all(HTat(t) for t in hub), 'hub HT'
            print(f'    {col}: S={sorted(Sx)} J={J} hub atoms {hub} trace atoms failing HT {[t for t in trt if not HTat(t)]}', flush=True)
        if col == 'BJG':
            em = [t for t in trt if any(le[t][c] and le[t][e] and e in E[c] for c in Sx for e in Sx)]
            assert all(HTat(t) for t in em), 'edge-meet HT'
            print(f'    BJG: S={sorted(Sx)} J={J} edge-meet atoms {em} trace atoms failing HT {[t for t in trt if not HTat(t)]}', flush=True)
        if col in ('BOg', 'BOu', 'BOt'):
            xs = [x for x in range(n) if le[F[x][J]][x] and not le[J][x]]; assert xs, 'no BJ witness'
            nout = 0
            for t in range(n):
                if h[t] != 1: continue
                for p_ in Sx:
                    for c in Sx:
                        if c == p_ or c not in E[p_] or le[lam(c)][lam(p_)] or not (le[t][p_] and le[t][c]): continue
                        for T in range(n):
                            if col == 'BOt' and T != top: continue
                            if le[lam(p_)][T] and le[lam(c)][T] and le[F[t][T]][T]:
                                if col == 'BOu' and not any(le[T][L.join[x][J]] for x in xs): continue
                                nout += 1
                                if col != 'BOu': assert le[c][L.join[F[t][T]][t]], ('output fails', t, p_, c, T)
            if col == 'BOu':
                def okx(x):
                    for t in range(n):
                        if h[t] != 1: continue
                        for p_ in Sx:
                            for c in Sx:
                                if c == p_ or c not in E[p_] or le[lam(c)][lam(p_)] or not (le[t][p_] and le[t][c]): continue
                                for T in range(n):
                                    if le[lam(p_)][T] and le[lam(c)][T] and le[F[t][T]][T] and le[T][L.join[x][J]] and not le[c][L.join[F[t][T]][t]]: return False
                    return True
                assert any(okx(x) for x in xs), 'BOu: no witness x with all outputs below x v J'
            print(f'    {col}: S={sorted(Sx)} J={J} BJ witnesses {xs} outputs in range {nout} trace atoms failing HT {[t for t in trt if not HTat(t)]}', flush=True)
        if col in ('BJn', 'BJp', 'BJH', 'BJG', 'BOg', 'BOu', 'BOt'):
            bj = 0
            while F[bj][J] != bj: bj = F[bj][J]
            assert not le[J][bj], 'BJ'
        if col == 'WS': assert J != top
        if col in ('FCn', 'FCp', 'FCH'):
            assert J != top, 'FC: J = top'
            ch = [0]
            for _ in range(n + 1): ch.append(F[ch[-1]][J])
            assert any(not le[J][x] and F[0][x] != 0 for x in ch), 'FlatCross holds'
            print(f'    {col} chain {ch[:6]}', flush=True)
        print(f'    {col} replay ok: S={sorted(Sx)} J={J} top={top} p={p} F(0,p)={F[0][p]} F(p,J)={F[p][J]} JFt={[(t, F[t][J]) for t in trt]}', flush=True)
    if col == 'RJTh':
        pass
    if col in ('JB', 'JBt', 'JBT', 'JN', 'JTN'):
        Sx = set(LASTS)
        assert Sx and Sx <= set(Xs) and all(any(e in Sx for e in E[c]) for c in Sx), 'S successor-closed'
        J = 0
        for c in Sx: J = L.join[J][lam(c)]
        fl = [y for y in range(n) if F[0][y] == 0]
        if col in ('JB', 'JBt'): assert not any(le[J][F[y][J]] for y in fl), 'JB'
        if col == 'JBt':
            trt = [t for t in range(n) if h[t] == 1 and any(le[t][c] for c in Sx)]
            assert all(not le[F[t][B]][t] for t in trt for B in range(n) if h[B] >= k + 2 and le[t][B]), 'JBt HT'
        if col == 'JBT': assert not any(F[y][top] == top for y in fl), 'JBT'
        if col == 'JN': assert J != top, 'JN'
        if col == 'JTN': assert J == top and F[0][top] != 0, 'JTN'
        print(f'    {col} replay ok: S={sorted(Sx)} J={J} top={top} u={F[0][top]} p={F[0][J]} F(0,p)={F[0][F[0][J]]}', flush=True)
    if col == 'U2T':
        Sx = set(LASTS)
        assert Sx and Sx <= set(Xs) and all(any(e in Sx for e in E[c]) for c in Sx), 'U2T: S successor-closed'
        J = 0
        for c in Sx: J = L.join[J][lam(c)]
        assert J == top and F[0][top] not in Rs[2], ('U2T', J, F[0][top])
        print(f'    U2T replay ok: S={sorted(Sx)} J=⊤ u={F[0][top]} h={h[F[0][top]]}', flush=True)
    if col in ('U2', 'U1'):
        assert F[0][top] not in Rs[2 if col == 'U2' else 1], (col, F[0][top])
        print(f'    U2 replay ok: u={F[0][top]} h={h[F[0][top]]} F(0,u)={F[0][F[0][top]]}', flush=True)
    if col in ('XC2', 'XC1', 'JFn'):
        Sx = set(LASTS)
        assert Sx and Sx <= set(Xs) and all(any(e in Sx for e in E[c]) for c in Sx), 'S successor-closed'
        J = 0
        for c in Sx: J = L.join[J][lam(c)]
        if col == 'JFn': assert J != top and F[0][F[0][J]] != 0, ('JFn', J)
        if col in ('XC2', 'XC1'):
            ch = [0]
            for _ in range(n + 1): ch.append(F[ch[-1]][J])
            ri = 2 if col == 'XC2' else 1
            bad = [x for x in ch if x not in Rs[ri] and not le[J][x]]
            assert bad, (col, ch[:8], J)
            print(f'    {col} replay ok: S={sorted(Sx)} J={J} chain={ch[:6]} bad={bad[:3]}', flush=True)
        else:
            print(f'    JFn replay ok: S={sorted(Sx)} J={J} p={F[0][J]} F(0,p)={F[0][F[0][J]]}', flush=True)
    if col == 'JPT':
        Sx = set(LASTS)
        tr = [t for t in range(n) if h[t] == 1 and any(le[t][c] for c in Sx)]
        assert all(not le[F[t][B]][t] for t in tr for B in range(n) if h[B] >= k + 2 and le[t][B]), 'trace HT'
    if col in ('JP0', 'JF', 'JS2', 'JPT'):
        Sx = set(LASTS)
        assert Sx and Sx <= set(Xs) and all(any(e in Sx for e in E[c]) for c in Sx), 'S successor-closed'
        J = 0
        for c in Sx: J = L.join[J][lam(c)]
        if col in ('JP0', 'JPT'): assert not le[J][F[F[0][J]][J]], ('JP0', J)
        if col == 'JF': assert F[0][F[0][J]] != 0, ('JF', J)
        if col == 'JS2': assert J not in Rs[2], ('JS2', J)
        print(f'    JP0 replay ok: S={sorted(Sx)} J={J} p={F[0][J]} F(p,J)={F[F[0][J]][J]}', flush=True)
    if col == 'LH':
        Sx = set(LASTS)
        assert Sx and Sx <= set(Xs) and all(any(e in Sx for e in E[c]) for c in Sx), 'S successor-closed'
        u0 = top
        while F[F[0][top]][u0] != u0: u0 = F[F[0][top]][u0]
        assert any(not le[lam(c)][u0] for c in Sx), 'LH: every line below a(u)'
    if col in ('JA2', 'JH'):
        Sx = set(LASTS)
        assert Sx and Sx <= set(Xs) and all(any(e in Sx for e in E[c]) for c in Sx), 'S successor-closed'
        def a_(x):
            u = top
            while F[x][u] != u: u = F[x][u]
            return u
        for c in Sx:
            for e in E[c]:
                if e not in Sx: continue
                jz = L.join[lam(c)][lam(e)]
                if col == 'JA2': assert jz not in Rs[1] and not any(le[jz][a_(x)] for x in Rs[1]), ('JA2', c, e)
                else: assert not le[jz][a_(F[0][top])], ('JH', c, e)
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
LATIDX = 0
for idx, L in enumerate(lattices(rest)):
    LATIDX = idx
    if part and idx % part[1] != part[0]: continue
    if ONLY is not None and idx not in ONLY: continue
    if L.height <= k + 1: continue
    line = []; t0 = time.time()
    for col in COLS:
        F = solve(L, col)
        if F is None: T[col, 'unsat'] += 1; line.append(f'{col}:unsat'); continue
        Xs, E = replay(L, F, col); T[col, 'SAT'] += 1; line.append(f'{col}:SAT(rows={Xs}, S={LASTS})')
        models.append(dict(col=col, idx=idx, sets=L.S, F=F, k=k, S=list(LASTS), step=LASTB if col in ('XA2', 'XA1', 'XAT', 'LXT') else None))
    print(f'  #{idx} n={L.n} H={L.height} ' + ' '.join(line) + f' {time.time() - t0:.0f}s', flush=True)
print('TOTAL', dict(T), flush=True)
if models: json.dump(models, open('cc407_' + os.environ.get('SEED', '') + '_'.join(COLS) + f'_{k}_{WORLD}_' + '_'.join(rest[:5]) + (f'_p{part[0]}' if part else '') + '.json', 'w'))
