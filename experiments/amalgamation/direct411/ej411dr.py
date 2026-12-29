"""§34.3z⁴⁰⁹ ej409.py = direct408/ej408e.py + hinge-output forms of EdgeBJ (no HT at trace atoms; HU_0 kept):
  ZOg  for every edge p -> c inside S with lam_c !<= lam_p and every atom t <= p ^ c, and every T with lam_p, lam_c <= T
       and F(t,T) <= T:  c <= F(t,T) v t   (the output of hingeK_U at that edge).
  ZOt  mutant: the same output only at T = top.
  ZOj  outputs only at T >= J.   ZOJ  outputs only at T = J.
  ZOa  outputs at every atom t <= c (target row) of such an edge (the full hinge range, not only edge-meet atoms).
SAT = some x with F(x,J) <= x, J !<= x (refutes "outputs => BJ").
"""
"""§34.3z⁴⁰⁸ ej408e.py = ej408c.py + ZBg (HT only at edge-meet atoms t <= c ^ e, c -> e an edge inside S).
§34.3z⁴⁰⁸ ej408c.py = ej408.py + ZBh (HT only at trace atoms below at least two rows of S),
ZBs (HT only at trace atoms below exactly one row of S).
§34.3z⁴⁰⁸ ej408.py = verdict407/ej407.py + ablations of ZB0 (BJ: some x with F(x,J) <= x, J !<= x, x selected once):
  ZBc  HT at trace atoms only on the columns B >= J.
  ZBx  HT at trace atoms only on the one column B = x v J (when high).
  ZBo  HT only at the trace atoms t !<= x.
  ZBi  HT only at the trace atoms t <= x.
  ZBm  HT only at the trace atoms t <= x that lie below a row c of S with c !<= x (meet atoms of rows not below x).
  ZBd  HT at trace atoms only on the high columns B <= x.
  ZBe  HT at trace atoms only on the high columns B <= x with B <= J.
  ZBu  HT at trace atoms only on the high columns B <= x v J.
SAT refutes the ablated statement "for every prefixed x: (restricted HT) => J <= x".
"""
"""§34.3z⁴⁰⁷ ej407.py = ej406c.py + columns (order encoding; J and p = F(⊥,J) pinned as in JP0; world from variants):
  ZB0  SAT = S, HT at every trace atom, and some x (exactly one selected) with F(x,J) ≤ x and J ≰ x.   SAT refutes BJ(2)
  ZBp  mutant of ZB0: HT only at the atoms t ≤ p (any atom), same selector.
  ZP0  SAT = S, HT at every trace atom, and F(⊥,J) ≰ J.                                         SAT refutes PJ(2)
  ZPp  mutant of ZP0: HT only at the atoms t ≤ p.
  ZJp  calibrated mutant of TraceJBridge (JBt): no flat y has J ≤ F(y,J), HT only at the atoms t ≤ p.
"""
"""§34.3z⁴⁰⁶ ej406c.py = ej405.py + JBt: JBo with HT at the trace atoms (atoms below a row of S, every high B ≥ t).
Run with no world: SAT refutes "trace HT ⟹ JBridge(2)" (TraceJBridge)."""
"""§34.3z⁴⁰⁵ ej405.py = ej404c.py + columns (order; J pinned as in JP; fl(y) ⟺ no atom ≤ F(⊥,y)):
  JBo  SAT = S and no flat y has J ≤ F(y,J).                         SAT refutes JBridge(2)
  JBTo SAT = S and no flat y has ⊤ ≤ F(y,⊤) (mutant, BridgeAny(2))
  RJTo SAT = S with J = ⊤ and ⊤ ∉ R_2.                              SAT refutes TopJoin(2)
  JTNo SAT = S with J = ⊤ and u = F(⊥,⊤) ≠ ⊥ (mutant of TopJoin: ⊤ ∉ R_1)
§34.3z⁴⁰⁴ ej404c.py = ej404b.py + column AUT: AU plus HT at every atom below a member of S (as JPT)
ej404b.py = ej404.py + columns (fl(y) ⟺ no atom ≤ F(⊥,y)):
  UB   SAT = S, u = F(⊥,⊤) (pinned) not flat, and no flat y has ⊤ ≤ F(y,⊤).   SAT refutes FlatOrBridge(2)
  BR   SAT = S and no flat y is full (mutant, Bridge(2))
ej404.py = ej402e.py + columns (order encoding; S as in JP):
  AU   SAT = S, and u = F(⊥,⊤) (pinned as in JP) lies below a(y) for no y ∈ R_1.   SAT refutes "UStage2 by the a-route"
  JPT  SAT = as JP0 (J ≰ F(p,J)) while HT holds at every atom t below a member of S, at every high B ≥ t
       (F(t,B) ≰ t: ¬pre(t,B)).                                                SAT refutes JoinPost0_tr(2)
§34.3z⁴⁰² ej402e.py = ej402d.py + columns (J = the line join of S, pinned as in JP; p = F(⊥, J) pinned as in JP0):
  JF   SAT = S with F(⊥, p) ≠ ⊥ (some atom <= F(⊥,p)).          SAT refutes JFlat(2)
  JS2  SAT = S with J ∉ R_2.                                  SAT refutes JoinStage_2(2)
JP0 ∧ JF ⟹ JS2 (mem_two_of_flatLine_gfp) ⟹ every internal edge join in R_2 ⟹ EdgeJoinStage_2.
Base: ej402d.py = ej402c.py + column JP0: as JP with row u replaced by p = F(⊥, J): SAT = S whose line join J has
J ≰ F(F(⊥,J), J). Since F(⊥,J) <= u, JP0 ⟹ JP. SAT refutes JoinPost0(2).
Base: ej402c.py = ej402b.py + column JP: SAT = S (as LH) such that the join J of the lines λ_c, c ∈ S, is NOT
post-fixed in row u = F(⊥,⊤): J ≰ F(u, J). J is a one-hot point: an upper bound of every line of S, and no lower cover
of it is one; u is pinned by P(⊥,⊤,uu) ∧ ¬P(⊥,⊤,w) for the upper covers w of uu. SAT refutes JoinPost(2).
Base: ej402b.py = ej402.py + column LH: SAT = S (nonempty, successor-closed, height-2 rows) with a member c whose
line λ_c is NOT below a(u), u = F(⊥,⊤). SAT refutes LineHub(2) ("every cycle line lies below a(u)").
Base: ej402.py = verdict401/ej401b.py + column JH: SAT = S in which no internal edge join lies below a(u),
u = F(⊥,⊤) (clause per w: P(⊥,⊤,w) ∧ join <= a(w) forbidden; a monotone). SAT refutes HubRoute(2).
Base: §34.3z⁴⁰¹ ej401b.py = ej401.py + LineRoute columns LRa / LRb / LR (HU world as given):
  LRa  SAT = S (as JE) in which NO internal edge c -> e has a flat line with the join below its gfp: not (F(⊥,λ_c) = ⊥ and
       λ_c ⊔ λ_e <= a(λ_c)).                                   SAT refutes "the a-route alone"
  LRb  SAT = S in which no internal edge has a lower cell F(x, λ_c ⊔ λ_e) <= x with x in R_1.   SAT refutes "the b-route alone"
  LR   both at once.
  JA2  SAT = S in which no internal edge join lies in ↓(R_1 ∪ a(R_1)) (the a-part of R_2).  SAT refutes ARoute(2)                                            SAT refutes LineRoute(2)
Base: ej401.py = brief375/probes/ej375.py (order encoding, exact stages R_0..R_{k+1}
by iff clauses) + columns JE1, JE2, JE3, written from brief401/brief.md's statement of EdgeJoinStage_j(k), not from its
one-hot cc8b.py:
  JEj  SAT = a nonempty S of height-k rows q < lam_q (any stage, Xr), every member with an out-edge into S, such that
       EVERY edge c -> e with c, e in S has lam_c v lam_e NOT in R_j.        SAT refutes EdgeJoinStage_j(k).
  Replay: exact stages recomputed by brute force; S read from the model; S nonempty, inside Xr, successor-closed, and
  every internal edge's line join outside R_j.  Mutant: JE1 (join in R_1) at the same world."""
"""brief375 ej375.py = direct375/ej5.py + world spec per variant (world_spec, flags in its docstring), variants solved in parallel processes, SAT models replayed against the flags by brute force (check_spec). Usage: python3 ej375.py k COLS CORPUS... [only i] variants NAME=FLAG+FLAG ...
§34.3z³⁷⁴ ej5: ej4 + EG (EdgeGap: chordless depth-2 cycle, triples ALLOWED, HT-up at t AND at every edge meet z_i ⊓ z_{i+1}). SAT = EdgeGap counterexample. Mutant: TX (HT at t only, triple-free)."""
"""§34.3z³⁷² ej3: ej2 + TripleExists ablations TA (HT at t only above a cycle row), TB (only above a cycle line), TD (only at height k+2), TC (chords allowed), TJ (HT at t only at joins of consecutive cycle lines), TL (only at joins of any two cycle lines), TO (only at the one join J_0 = lam(z_0) v lam(z_1)), TE (only at consecutive joins of height exactly k+2), TF (only above a cycle line AND at height exactly k+2). SAT = a triple-free depth-2 cycle exists under the weakened hypothesis. §34.3z³⁷¹ direct: ej2.py = verdict357/ex5.py (ORDER lineage: P(x,y,u) <=> u <= F(x,y); positions MP(i,q); meet via
Below/IsMeet) + columns, all over a CHORDLESS simple cycle of height-k rows q < λ_q whose meet t has height EXACTLY k-2:
  EJM  HT-up at t (no high y >= t with F(t,y) <= t), and some i with em_i = em_{i+1} = x != em_{i+2}
       (a run of length >= 2 ending at row c_{i+2}) and F(x, λ_{c_{i+1}} ⊔ λ_{c_{i+2}}) ≰ x.   SAT refutes EndJoin(k)
  EKM  mutant: the same at the end of a run of length 1 (em_i != em_{i+1} = x != em_{i+2})
  SJM  HT-up at t, and some i with em_{i-1} != x = em_i = em_{i+1} (a run of length >= 2 STARTING at row c_i) and
       F(x, λ_{c_{i-1}} ⊔ λ_{c_i}) ≰ x.                                                    SAT refutes StartJoin(k)
  SKM  mutant: the same at the start of a run of length 1 (em_{i-1} != x = em_i != em_{i+1})
  BJM  HT-up at t, and a run of length EXACTLY 2 (edges i, i+1; start row c_i, end row c_{i+2}) at which BOTH the start
       join λ_{c_{i-1}} ⊔ λ_{c_i} and the end join λ_{c_{i+1}} ⊔ λ_{c_{i+2}} have F(x, ·) ≰ x.   SAT refutes EitherJoin(k)
  BKM  mutant: a run of length 1 (edge i) at which both λ_{c_{i-1}} ⊔ λ_{c_i} and λ_{c_i} ⊔ λ_{c_{i+1}} fail
  TXM  HT-up at t and no triple (em_i != em_{i+1} for all i).                              SAT refutes TripleExists(k)
  TYM  mutant: no triple, no HT at t
Selector `only i,j`. Use with flag noworld.
"""
"""§34.3z³⁵⁷ (verdict on brief run 42): ex5.py = ex4.py + columns MCcM / MChM (M = cycle length 3..8), worker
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
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from pysat.solvers import Cadical153
from tight_probe import lattices
argv = sys.argv[1:]; k = int(argv[0]); COLS = argv[1].split(','); rest = argv[2:]
VARIANTS = []
if 'variants' in rest:
    j = rest.index('variants'); VARIANTS = [tuple(a.split('=', 1)) for a in rest[j + 1:]]; rest = rest[:j]
assert VARIANTS, 'brief375 ej375 needs: variants NAME=FLAG+FLAG ...'
NOW = 'noworld' in rest; ABL = set(a for a in rest if a in ('noNT', 'noTop', 'onlyZT', 'tight1', 'tightk') or a[:2] in ('TK', 'AH', 'HT')); rest = [a for a in rest if a not in ('noworld', 'noNT', 'noTop', 'onlyZT', 'tight1', 'tightk') and a[:2] not in ('TK', 'AH', 'HT')]; NODF = 'nodf' in rest; BR = [a for a in rest if a in ('r1T', 'r1n')]; rest = [a for a in rest if a not in ('nodf', 'r1T', 'r1n')]
part = None; ONLY = None
if 'only' in rest:
    j = rest.index('only'); ONLY = set(int(a) for a in rest[j + 1].split(',')); rest = rest[:j] + rest[j + 2:]
if 'part' in rest:
    j = rest.index('part'); part = (int(rest[j + 1]), int(rest[j + 2])); rest = rest[:j] + rest[j + 3:]
print('k', k, 'cols', COLS, 'corpus', rest, 'nodf' if NODF else '', BR, 'part', part, flush=True)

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
    FIXF = None
    if __import__('os').environ.get('FIX'):   # FIX=model.json: F fixed to the stored model (same lattice sets)
        _m = __import__('json').load(open(__import__('os').environ['FIX'])); assert _m['sets'] == list(L.sets) if hasattr(L, 'sets') else True; FIXF = _m['F']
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
    if FIXF is not None:
        for x in range(n):
            for y in range(n):
                for u in range(n): add([P(x, y, u)] if le[u][FIXF[x][y]] else [-P(x, y, u)])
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
    def world_spec(spec):
        """brief375 world flags (joined by '+'), each a clause family on the order-encoded F:
          HUj   HT at every s with h s <= j at every high y >= s        (HU_j)
          HTj   HT at every s with h s <= j at every high y              (HT_j)
          TKj   HT at every x in R_j at every high y                     (TK_j)
          AHj   h(a x) <= k+1 for every x in R_j                         (AH_j)
          TOj   top not in R_j                                           (TO_j)
          TAj   no r in R_j with F(r, top) = top                         (TA_j)
          NBRm  no bridge of height >= m: no r with F(bot, r) = bot, F(r, top) = top, h r >= m
          NBEm  no bridge of height exactly m
          Tj_b  every z in R_j has h z <= b                              (R_j of height <= b)
          NT    R_k not tight (some z in R_k with h z > k)
          DF    DiagFree(k): no r in R_i, 1 <= i < k, h r >= i, r <= F(r, r)
          W     the world W(k) and DF: TO_{k+1}, T{k+1}_{k+1}, NT, DF
        """
        fl = [f for f in (spec.split('+') if spec else []) if f[:1] != '@']
        if 'W' in fl: fl = [f for f in fl if f != 'W'] + [f'TO{k + 1}', f'T{k + 1}_{k + 1}', 'NT', 'DF']
        for f in fl:
            if f[:2] == 'HU' or f[:2] == 'HT':
                j = int(f[2:])
                for x in range(n):
                    if h[x] > j: continue
                    for y in range(n):
                        if h[y] >= k + 2 and (f[:2] == 'HT' or le[x][y]): add([-pre(x, y)])
            elif f[:2] in ('TK', 'AH'):
                j = int(f[2:])
                for x in range(n):
                    for y in range(n):
                        if f[:2] == 'TK' and h[y] >= k + 2: add([-R(j, x), -pre(x, y)])
                        if f[:2] == 'AH' and h[y] >= k + 2: add([-R(j, x), -Q(x, y)])
            elif f[:2] == 'TO': add([-R(int(f[2:]), top)])
            elif f[:2] == 'TA':
                j = int(f[2:])
                for r in range(n): add([-R(j, r), -P(r, top, top)])
            elif f[:3] in ('NBR', 'NBE'):
                m = int(f[3:])
                for r in range(n):
                    if (h[r] >= m if f[:3] == 'NBR' else h[r] == m): add([-pre(0, r), -P(r, top, top)])
            elif f == 'NT': add([R(k, z) for z in range(n) if h[z] > k])
            elif f == 'DF':
                for i in range(1, k):
                    for r in range(n):
                        if h[r] >= i: add([-R(i, r), -P(r, r, r)])
            elif f[0] == 'T' and '_' in f:
                j, bnd = (int(u) for u in f[1:].split('_'))
                for z in range(n):
                    if h[z] > bnd: add([-R(j, z)])
            else: raise SystemExit('unknown world flag ' + f)
    def world():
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
        fam = [a for a in ABL if a[:2] in ('TK', 'AH')]
        if fam:
            for a in fam:
                j = int(a[2:])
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
    world_spec(SPEC)
    for col in COLS:
        s = v('sel', col); sels[col] = s
        if col == 'vac': continue
        assert col[:2] in ('EJ', 'EK', 'TX', 'TY', 'SJ', 'SK', 'BJ', 'BK', 'TA', 'TB', 'TD', 'TC', 'TJ', 'TL', 'TO', 'TE', 'TF', 'TQ', 'TR', 'EG') or col[:3] in ('MCc', 'MCh', 'MCn') or col in ('LRa', 'LRb', 'LR', 'JA2', 'JH', 'LH', 'JP', 'JP0', 'JF', 'JS2', 'AU', 'JPT', 'UB', 'BR', 'AUT', 'JBo', 'JBt', 'JBTo', 'RJTo', 'JTNo', 'ZB0', 'ZBp', 'ZP0', 'ZPp', 'ZJp', 'ZBc', 'ZBx', 'ZBo', 'ZBi', 'ZBm', 'ZBd', 'ZBe', 'ZBu', 'ZBh', 'ZBs', 'ZBg', 'ZOg', 'ZOt', 'ZOa', 'ZOj', 'ZOJ', 'ZQj', 'ZQt', 'ZRs', 'ZRa', 'ZRc', 'ZRo', 'ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp', 'ZQp', 'ZQpt', 'ZQl', 'ZQlt', 'ZQv', 'ZQc', 'ZQn', 'ZQw', 'ZQe', 'JE1', 'JE2', 'JE3', 'NCC', 'NCCm', 'NCCa', 'NCCr', 'NCCn', 'NCCc', 'NCCt', 'SK', 'SKm', 'SKs', 'SKr', 'SKf'), ('unknown column', col)
        NEWC = col[:2] in ('EJ', 'EK', 'TX', 'TY', 'SJ', 'SK', 'BJ', 'BK', 'TA', 'TB', 'TD', 'TC', 'TJ', 'TL', 'TO', 'TE', 'TF', 'TQ', 'TR', 'EG')
        if NEWC or col[:3] in ('MCc', 'MCh', 'MCn'):
            M = int(col[2:]) if NEWC else int(col[3:]); chordless = (NEWC and col[:2] != 'TC') or col[:3] in ('MCc', 'MCn')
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
                    if h[y] >= k + 2 and col[:3] != 'MCn' and col[:2] != 'TY':
                        if col[:2] in ('TD', 'TF') and h[y] != k + 2: continue
                        if col[:2] in ('TJ', 'TL', 'TO', 'TE'): continue
                        if col[:2] == 'TA':
                            g = v('TAab', col, y); iff_or(g, [Ch[q] for q in on if le[q][y]]); add([-s, -im, -g, -pre(t, y)])
                        elif col[:2] in ('TQ', 'TR'):
                            if h[t] != k - 2: continue
                            gs = []
                            for q in on:
                                for z in lowz:
                                    if le[z][y] and le[t][z]:
                                        gg = v('TQqz', col, t, q, z)
                                        iff_and(gg, [Ch[q], v('LD', q, z), pre(t, z) if col[:2] == 'TQ' else -pre(t, z)]); gs.append(gg)
                            g = v('TQab', col, t, y); iff_or(g, gs); add([-s, -im, -g, -pre(t, y)])
                        elif col[:2] in ('TB', 'TF'):
                            gs = []
                            for q in on:
                                for z in lowz:
                                    if le[z][y]:
                                        gg = v('TBqz', col, q, z); iff_and(gg, [Ch[q], v('LD', q, z)]); gs.append(gg)
                            g = v('TBab', col, y); iff_or(g, gs); add([-s, -im, -g, -pre(t, y)])
                        else: add([-s, -im, -pre(t, y)])
            if NEWC:
                add([-s] + [v('MIM', col, t) for t in range(n) if h[t] == k - 2])
                EMp = lambda i, x: v('EMp', col, i % M, x)
                for i in range(M):
                    for x in range(n):
                        prs = []
                        for q in on:
                            for r in on:
                                if q != r and L.meet[q][r] == x:
                                    g = v('EMqr', col, i, q, r); iff_and(g, [Pq(i, q), Pq((i + 1) % M, r)]); prs.append(g)
                        iff_or(EMp(i, x), prs)
                if col[:2] == 'EG':
                    for i in range(M):
                        for x in range(n):
                            for y in range(n):
                                if h[y] >= k + 2 and le[x][y]: add([-s, -EMp(i, x), -pre(x, y)])
                if col[:2] in ('TX', 'TY', 'TA', 'TB', 'TD', 'TC', 'TJ', 'TL', 'TO', 'TE', 'TF', 'TQ', 'TR'):
                    for i in range(M):
                        for x in range(n): add([-s, -EMp(i, x), -EMp(i + 1, x)])
                    if col[:2] in ('TJ', 'TL', 'TO', 'TE'):
                        LDP = lambda i, z: v('LDP', col, i % M, z)
                        for i in range(M):
                            for z in lowz:
                                prs = []
                                for q in on:
                                    g = v('LDPq', col, i, q, z); iff_and(g, [Pq(i, q), v('LD', q, z)]); prs.append(g)
                                iff_or(LDP(i, z), prs)
                        for y in range(n):
                            if h[y] < k + 2 or (col[:2] == 'TE' and h[y] != k + 2): continue
                            gs = []
                            for i in ([0] if col[:2] == 'TO' else range(M)):
                                for j in ([i + 1] if col[:2] in ('TJ', 'TO', 'TE') else range(M)):
                                    if j % M == i: continue
                                    for z1 in lowz:
                                        for z2 in lowz:
                                            if z1 != z2 and jn[z1][z2] == y:
                                                g = v('TJg', col, i, j % M, z1, z2); iff_and(g, [LDP(i, z1), LDP(j, z2)]); gs.append(g)
                            if not gs: continue
                            gy = v('TJy', col, y); iff_or(gy, gs)
                            for t in range(n):
                                if h[t] == k - 2: add([-s, -v('MIM', col, t), -gy, -pre(t, y)])
                else:
                    LDP = lambda i, z: v('LDP', col, i % M, z)
                    for i in range(M):
                        for z in lowz:
                            prs = []
                            for q in on:
                                g = v('LDPq', col, i, q, z); iff_and(g, [Pq(i, q), v('LD', q, z)]); prs.append(g)
                            iff_or(LDP(i, z), prs)
                    ws = []
                    if col[:2] in ('BJ', 'BK'):
                        def JF(a, x):
                            key = ('JF', col, a % M, x)
                            if key not in pool:
                                gs = []
                                for z1 in lowz:
                                    for z2 in lowz:
                                        if z1 == z2 or h[z1] != k + 1 or h[z2] != k + 1: continue
                                        g = v('JFz', col, a % M, x, z1, z2); gs.append(g)
                                        add([-g, LDP(a, z1)]); add([-g, LDP(a + 1, z2)]); add([-g, -pre(x, jn[z1][z2])])
                                add([-v(*key)] + gs)
                            return v(*key)
                        for i in range(M):
                            for x in range(n):
                                if h[x] != k - 1: continue
                                g = v('BJw', col, i, x); ws.append(g)
                                if col[:2] == 'BJ': cl = [-EMp(i - 1, x), EMp(i, x), EMp(i + 1, x), -EMp(i + 2, x), JF(i - 1, x), JF(i + 1, x)]
                                else: cl = [-EMp(i - 1, x), EMp(i, x), -EMp(i + 1, x), JF(i - 1, x), JF(i, x)]
                                for l in cl: add([-g, l])
                    for i in (range(M) if col[:2] not in ('BJ', 'BK') else []):
                        for x in range(n):
                            if h[x] != k - 1: continue
                            for z1 in lowz:
                                for z2 in lowz:
                                    if z1 == z2 or h[z1] != k + 1 or h[z2] != k + 1: continue
                                    g = v('EJw', col, i, x, z1, z2); ws.append(g)
                                    if col[:2] in ('EJ', 'EK'):
                                        add([-g, EMp(i + 1, x)]); add([-g, -EMp(i + 2, x)]); add([-g, EMp(i, x) if col[:2] == 'EJ' else -EMp(i, x)])
                                        add([-g, LDP(i + 1, z1)]); add([-g, LDP(i + 2, z2)]); add([-g, -pre(x, jn[z1][z2])])
                                    else:
                                        add([-g, -EMp(i - 1, x)]); add([-g, EMp(i, x)]); add([-g, EMp(i + 1, x) if col[:2] == 'SJ' else -EMp(i + 1, x)])
                                        add([-g, LDP(i - 1, z1)]); add([-g, LDP(i, z2)]); add([-g, -pre(x, jn[z1][z2])])
                    add([-s] + ws)
            continue
        if col in ('NCC', 'NCCm', 'NCCa', 'NCCr', 'NCCn', 'NCCc', 'NCCt', 'JE1', 'JE2', 'JE3', 'LRa', 'LRb', 'LR', 'JA2', 'JH', 'LH', 'JP', 'JP0', 'JF', 'JS2', 'AU', 'JPT', 'UB', 'BR', 'AUT', 'JBo', 'JBt', 'JBTo', 'RJTo', 'JTNo', 'ZB0', 'ZBp', 'ZP0', 'ZPp', 'ZJp', 'ZBc', 'ZBx', 'ZBo', 'ZBi', 'ZBm', 'ZBd', 'ZBe', 'ZBu', 'ZBh', 'ZBs', 'ZBg', 'ZOg', 'ZOt', 'ZOa', 'ZOj', 'ZOJ', 'ZQj', 'ZQt', 'ZRs', 'ZRa', 'ZRc', 'ZRo', 'ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp', 'ZQp', 'ZQpt', 'ZQl', 'ZQlt', 'ZQv', 'ZQc', 'ZQn', 'ZQw', 'ZQe', 'ZBg'):
            mut = {'NCC': False, 'NCCm': True, 'NCCa': 'a', 'NCCr': 'r', 'NCCn': 'r', 'NCCc': 'r', 'NCCt': False, 'JE1': 'r', 'JE2': 'r', 'JE3': 'r', 'LRa': 'r', 'LRb': 'r', 'LR': 'r', 'JA2': 'r', 'JH': 'r', 'LH': 'r', 'JP': 'r', 'JP0': 'r', 'JF': 'r', 'JS2': 'r', 'AU': 'r', 'JPT': 'r', 'UB': 'r', 'BR': 'r', 'AUT': 'r', 'JBo': 'r', 'JBt': 'r', 'ZB0': 'r', 'ZBp': 'r', 'ZP0': 'r', 'ZPp': 'r', 'ZJp': 'r', 'ZBc': 'r', 'ZBx': 'r', 'ZBo': 'r', 'ZBi': 'r', 'ZBm': 'r', 'ZBd': 'r', 'ZBe': 'r', 'ZBu': 'r', 'ZBh': 'r', 'ZBs': 'r', 'ZBg': 'r', 'ZOg': 'r', 'ZOt': 'r', 'ZOa': 'r', 'ZOj': 'r', 'ZOJ': 'r', 'ZQj': 'r', 'ZRs': 'r', 'ZRa': 'r', 'ZRc': 'r', 'ZRo': 'r', 'ZRsc': 'r', 'ZRac': 'r', 'ZRcc': 'r', 'ZRoc': 'r', 'ZRf': 'r', 'ZRfc': 'r', 'ZRn': 'r', 'ZRna': 'r', 'ZRp': 'r', 'ZRpa': 'r', 'ZRnp': 'r', 'ZQt': 'r', 'ZQp': 'r', 'ZQpt': 'r', 'ZQl': 'r', 'ZQlt': 'r', 'ZQv': 'r', 'ZQc': 'r', 'ZQn': 'r', 'ZQw': 'r', 'ZQe': 'r', 'JBTo': 'r', 'RJTo': 'r', 'JTNo': 'r'}[col]; Sm = lambda q: v('S', col, q)
            if col in ('JP', 'JP0', 'JF', 'JS2', 'AU', 'JPT', 'UB', 'BR', 'AUT', 'JBo', 'JBt', 'JBTo', 'RJTo', 'JTNo', 'ZB0', 'ZBp', 'ZP0', 'ZPp', 'ZJp', 'ZBc', 'ZBx', 'ZBo', 'ZBi', 'ZBm', 'ZBd', 'ZBe', 'ZBu', 'ZBh', 'ZBs', 'ZBg', 'ZOg', 'ZOt', 'ZOa', 'ZOj', 'ZOJ', 'ZQj', 'ZQt', 'ZRs', 'ZRa', 'ZRc', 'ZRo', 'ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp', 'ZQp', 'ZQpt', 'ZQl', 'ZQlt', 'ZQv', 'ZQc', 'ZQn', 'ZQw', 'ZQe', 'ZBg'):
                Jv = lambda z: v('JPj', z); Uv = lambda uu: v('JPu', uu)
                add([-s] + [Jv(z) for z in range(n)])
                add([-s] + [Uv(uu) for uu in range(n)])
                for z in range(n):
                    for z2 in range(z + 1, n): add([-Jv(z), -Jv(z2)])
                for uu in range(n):
                    for u2 in range(uu + 1, n): add([-Uv(uu), -Uv(u2)])
                    if col == 'JS2': continue
                    if col in ('JP', 'AU', 'UB', 'BR', 'AUT'):
                        add([-Uv(uu), P(0, top, uu)])
                        for w in L.covers_up[uu]: add([-Uv(uu), -P(0, top, w)])
                    else:
                        for z in range(n):
                            add([-Jv(z), -Uv(uu), P(0, z, uu)])
                            for w in L.covers_up[uu]: add([-Jv(z), -Uv(uu), -P(0, z, w)])
                for c in on:
                    for z1 in lowz:
                        if not (le[c][z1] and z1 != c): continue
                        for z in range(n):
                            if not le[z1][z]: add([-s, -Jv(z), -Sm(c), -v('LD', c, z1)])
                for z in range(n):
                    for w in L.covers_dn[z]:
                        wit = []
                        for c in on:
                            for z1 in lowz:
                                if le[c][z1] and z1 != c and not le[z1][w]:
                                    t = v('JPw', z, w, c, z1); wit.append(t)
                                    add([-t, Sm(c)]); add([-t, v('LD', c, z1)])
                        add([-s, -Jv(z)] + wit)
                    if col in ('JP', 'JP0', 'JPT'):
                        for uu in range(n): add([-s, -Jv(z), -Uv(uu), -P(uu, z, z)])
                    if col == 'JF':
                        for uu in range(n): add([-s, -Jv(z), -Uv(uu)] + [P(0, uu, at) for at in range(n) if h[at] == 1])
                    if col == 'JS2': add([-s, -Jv(z), -R(2, z)])
            if col in ('JBo', 'JBt', 'JBTo', 'RJTo', 'JTNo', 'ZB0', 'ZBp', 'ZP0', 'ZPp', 'ZJp', 'ZBc', 'ZBx', 'ZBo', 'ZBi', 'ZBm', 'ZBd', 'ZBe', 'ZBu', 'ZBh', 'ZBs', 'ZBg', 'ZOg', 'ZOt', 'ZOa', 'ZOj', 'ZOJ', 'ZQj', 'ZQt', 'ZRs', 'ZRa', 'ZRc', 'ZRo', 'ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp', 'ZQp', 'ZQpt', 'ZQl', 'ZQlt', 'ZQv', 'ZQc', 'ZQn', 'ZQw', 'ZQe', 'ZBg'):
                fl = lambda y: v('fl', y)
                for y in range(n): iff_and(fl(y), [-P(0, y, at) for at in range(n) if h[at] == 1])
                if col == 'JBt':
                    for y in range(n):
                        for z in range(n): add([-s, -fl(y), -v('JPj', z), -P(y, z, z)])
                    for t in range(n):
                        if h[t] != 1: continue
                        for c in on:
                            if le[t][c]:
                                for B in range(n):
                                    if h[B] >= k + 2 and le[t][B]: add([-s, -Sm(c), -pre(t, B)])
                if col[0] == 'Z':
                    # HT clauses: trace atoms (ZB0, ZP0) or atoms below p = JPu (ZBp, ZPp, ZJp)
                    X = lambda x: v('ZX', col, x)
                    for t in range(n):
                        if h[t] != 1: continue
                        for B in range(n):
                            if not (h[B] >= k + 2 and le[t][B]): continue
                            if col in ('ZOg', 'ZOt', 'ZOa', 'ZOj', 'ZOJ', 'ZQj', 'ZQt', 'ZRs', 'ZRa', 'ZRc', 'ZRo', 'ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp', 'ZQp', 'ZQpt', 'ZQl', 'ZQlt', 'ZQv', 'ZQc', 'ZQn', 'ZQw', 'ZQe'): pass
                            elif col in ('ZBc', 'ZBx', 'ZBo', 'ZBi', 'ZBm', 'ZBd', 'ZBe', 'ZBu', 'ZBh', 'ZBs', 'ZBg', 'ZOg', 'ZOt', 'ZOa', 'ZOj', 'ZOJ', 'ZQj', 'ZQt', 'ZRs', 'ZRa', 'ZRc', 'ZRo', 'ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp', 'ZQp', 'ZQpt', 'ZQl', 'ZQlt', 'ZQv', 'ZQc', 'ZQn', 'ZQw', 'ZQe', 'ZBu'):
                                for c in on:
                                    if not le[t][c]: continue
                                    if col == 'ZBc':
                                        for z in range(n):
                                            if le[z][B]: add([-s, -Sm(c), -v('JPj', z), -pre(t, B)])
                                    elif col == 'ZBx':
                                        for x in range(n):
                                            for z in range(n):
                                                if jn[x][z] == B: add([-s, -Sm(c), -X(x), -v('JPj', z), -pre(t, B)])
                                    elif col == 'ZBo':
                                        for x in range(n):
                                            if not le[t][x]: add([-s, -Sm(c), -X(x), -pre(t, B)])
                                    elif col == 'ZBi':
                                        for x in range(n):
                                            if le[t][x]: add([-s, -Sm(c), -X(x), -pre(t, B)])
                                    elif col == 'ZBd':
                                        for x in range(n):
                                            if le[B][x]: add([-s, -Sm(c), -X(x), -pre(t, B)])
                                    elif col == 'ZBe':
                                        for x in range(n):
                                            if le[B][x]:
                                                for z in range(n):
                                                    if le[B][z]: add([-s, -Sm(c), -X(x), -v('JPj', z), -pre(t, B)])
                                    elif col == 'ZBu':
                                        for x in range(n):
                                            for z in range(n):
                                                if le[B][jn[x][z]]: add([-s, -Sm(c), -X(x), -v('JPj', z), -pre(t, B)])
                                    elif col == 'ZBg':
                                        for e2 in on:
                                            if le[t][e2] and e2 != c: add([-s, -Sm(c), -Sm(e2), -ED(c, e2, 'r'), -pre(t, B)])
                                    elif col in ('ZBh', 'ZBs'):
                                        others = [c2 for c2 in on if c2 != c and le[t][c2]]
                                        if col == 'ZBh':
                                            for c2 in others: add([-s, -Sm(c), -Sm(c2), -pre(t, B)])
                                        else: add([-s, -Sm(c), -pre(t, B)] + [Sm(c2) for c2 in others])
                                    elif col == 'ZBm':
                                        for x in range(n):
                                            if le[t][x] and not le[c][x]: add([-s, -Sm(c), -X(x), -pre(t, B)])
                            elif col in ('ZB0', 'ZP0'):
                                for c in on:
                                    if le[t][c]: add([-s, -Sm(c), -pre(t, B)])
                            else:
                                for uu in range(n):
                                    if le[t][uu]: add([-s, -v('JPu', uu), -pre(t, B)])
                    if col in ('ZOg', 'ZOt', 'ZOa', 'ZOj', 'ZOJ', 'ZQj', 'ZQt', 'ZRs', 'ZRa', 'ZRc', 'ZRo', 'ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp', 'ZQp', 'ZQpt', 'ZQl', 'ZQlt', 'ZQv'):
                        LE = lambda c, T: v('ZOle', c, T)
                        for c in on:
                            for T in range(n): iff_or(LE(c, T), [v('LD', c, z) for z in lowz if le[z][T]])
                        for p_ in on:
                            for c in on:
                                if c == p_: continue
                                lits = []
                                for z0 in lowz:
                                    for z1 in lowz:
                                        if not le[z1][z0]:
                                            g = v('ZOnlz', p_, c, z0, z1); iff_and(g, [v('LD', p_, z0), v('LD', c, z1)]); lits.append(g)
                                iff_or(v('ZOnl', p_, c), lits)
                        PT = lambda t, T: v('ZOpt', t, T)
                        for T in range(n):
                            iff_or(v('ZOjle', T), [v('JPj', z) for z in range(n) if le[z][T]])
                        for t in range(n):
                            if h[t] != 1: continue
                            for T in range(n): iff_and(PT(t, T), [-P(t, T, u) for u in range(n) if not le[u][T]])
                            for p_ in on:
                                for c in on:
                                    if c == p_ or not le[t][c]: continue
                                    if col != 'ZOa' and not le[t][p_]: continue
                                    for T in range(n):
                                        if col in ('ZOt', 'ZQt', 'ZQpt', 'ZQlt') and T != top: continue
                                        outs = [P(t, T, w) for w in range(n) if le[c][jn[w][t]]]
                                        if col == 'ZOj': outs = outs + [-v('ZOjle', T)]
                                        if col == 'ZOJ': outs = outs + [-v('JPj', T)]
                                        gZR = [-v('ZRA', col, p_, c, t)] if col in ('ZRs', 'ZRa', 'ZRc', 'ZRo', 'ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp') else []
                                        add(gZR + [-s, -Sm(p_), -Sm(c), -ED(p_, c, 'r'), -v('ZOnl', p_, c), -LE(p_, T), -LE(c, T), -PT(t, T)] + outs)
                    if col in ('ZQj', 'ZQt', 'ZRs', 'ZRa', 'ZRc', 'ZRo', 'ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp', 'ZQp', 'ZQpt', 'ZQl', 'ZQlt', 'ZQv', 'ZQc', 'ZQn', 'ZQw', 'ZQe'):
                        # §34.3z⁴¹⁰ columns (brief run 62 lead and programme 3), independent of enc410
                        items = [(p_, c, t) for t in range(n) if h[t] == 1 for p_ in on for c in on if c != p_ and le[t][c] and le[t][p_]]
                        if col in ('ZQc', 'ZQn', 'ZQw', 'ZQe'):
                            # JOut world: c <= F(t,J) v t at every edge p -> c inside S and every atom t <= p ^ c
                            for (p_, c, t) in items:
                                for z in range(n):
                                    add([-s, -Sm(p_), -Sm(c), -ED(p_, c, 'r'), -v('JPj', z)] + [P(t, z, w) for w in range(n) if le[c][jn[w][t]]])
                            if col in ('ZQc', 'ZQw'):   # closed: every row of S has an S-predecessor
                                for c in on:
                                    ins = []
                                    for p_ in on:
                                        if p_ == c: continue
                                        g = v('ZQin', p_, c); iff_and(g, [Sm(p_), ED(p_, c, 'r')]); ins.append(g)
                                    add([-s, -Sm(c)] + ins)
                        if col in ('ZQj', 'ZQt', 'ZRs', 'ZRa', 'ZRc', 'ZRo', 'ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp', 'ZQl', 'ZQlt'):
                            Yq = lambda it: v('ZQy', col, *it)
                            add([-s] + [Yq(it) for it in items])
                            if col in ('ZRs', 'ZRa', 'ZRc', 'ZRo', 'ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp'):
                                for a1 in range(len(items)):
                                    for a2 in range(a1 + 1, len(items)): add([-Yq(items[a1]), -Yq(items[a2])])
                                rel = {'ZRs': lambda a, b: a == b, 'ZRa': lambda a, b: a[2] == b[2], 'ZRc': lambda a, b: a[1] == b[1], 'ZRo': lambda a, b: a != b, 'ZRsc': lambda a, b: a == b, 'ZRac': lambda a, b: a[2] == b[2], 'ZRcc': lambda a, b: a[1] == b[1], 'ZRoc': lambda a, b: a != b, 'ZRf': lambda a, b: a == b, 'ZRfc': lambda a, b: a == b, 'ZRn': lambda a, b: a == b or b[0] == a[1], 'ZRna': lambda a, b: a == b or (b[0] == a[1] and b[2] == a[2]), 'ZRp': lambda a, b: a == b or b[1] == a[0], 'ZRpa': lambda a, b: a == b or (b[1] == a[0] and b[2] == a[2]), 'ZRnp': lambda a, b: a == b or b[0] == a[1] or b[1] == a[0]}[col]
                                for a in items:
                                    for b in items:
                                        if rel(a, b): add([-Yq(a), v('ZRA', col, *b)])
                                if col in ('ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp'):   # OAF: for each atom s, S-edges among rows above s are acyclic (unary ranks)
                                    KR = len(on) + 1
                                    for s_ in range(n):
                                        if h[s_] != 1: continue
                                        up = [q for q in on if le[s_][q]]
                                        if len(up) < 2: continue
                                        Rk = lambda q, i: v('ZRrk', col, s_, q, i)
                                        for q in up:
                                            add([-Rk(q, KR)])
                                            for i in range(1, KR): add([-Rk(q, i + 1), Rk(q, i)])
                                        for p_ in up:
                                            for c in up:
                                                if p_ == c: continue
                                                g = [-s, -Sm(p_), -Sm(c), -ED(p_, c, 'r')]
                                                add(g + [Rk(c, 1)])
                                                for i in range(1, KR): add(g + [-Rk(p_, i), Rk(c, i + 1)])
                                if col in ('ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRfc'):   # S closed: every row has an S-predecessor
                                    for c in on:
                                        ins = []
                                        for p_ in on:
                                            if p_ == c: continue
                                            g = v('ZRin', col, p_, c); iff_and(g, [Sm(p_), ED(p_, c, 'r')]); ins.append(g)
                                        add([-s, -Sm(c)] + ins)
                            for it in items:
                                p_, c, t = it; y = Yq(it)
                                add([-y, Sm(p_)]); add([-y, Sm(c)]); add([-y, ED(p_, c, 'r')])
                                for z in range(n):
                                    if col in ('ZQj', 'ZQt', 'ZRs', 'ZRa', 'ZRc', 'ZRo', 'ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp'):   # SAT: c !<= F(t,J) v t
                                        for w in range(n):
                                            if le[c][jn[w][t]]: add([-y, -v('JPj', z), -P(t, z, w)])
                                    else:                       # SAT: no F_t-prefixed T in [lam_p v lam_c, J]
                                        for T in range(n):
                                            if le[T][z]: add([-y, -v('JPj', z), -LE(p_, T), -LE(c, T), -PT(t, T)])
                        if col in ('ZQp', 'ZQpt'):   # SAT: F(bot,J) !<= J
                            for z in range(n): add([-s, -v('JPj', z)] + [P(0, z, u) for u in range(n) if not le[u][z]])
                        if col == 'ZQv': add([-s, -v('JPj', top)])
                        if col == 'ZQe':   # vacuity: HU_0, HT at every edge-meet atom (every high B >= t), J != top
                            add([-s, -v('JPj', top)])
                            for (p_, c, t) in items:
                                for B in range(n):
                                    if h[B] >= k + 2 and le[t][B]: add([-s, -Sm(p_), -Sm(c), -ED(p_, c, 'r'), -pre(t, B)])
                    if col in ('ZB0', 'ZBp') + ('ZBc', 'ZBx', 'ZBo', 'ZBi', 'ZBm', 'ZBd', 'ZBe', 'ZBu', 'ZBh', 'ZBs', 'ZBg', 'ZOg', 'ZOt', 'ZOa', 'ZOj', 'ZOJ', 'ZQc', 'ZQn', 'ZBu'):
                        add([-s] + [X(x) for x in range(n)])
                        for x in range(n):
                            for x2 in range(x + 1, n): add([-X(x), -X(x2)])
                            for z in range(n):
                                add([-s, -X(x), -v('JPj', z), pre(x, z)])
                                if le[z][x]: add([-s, -X(x), -v('JPj', z)])
                    if col in ('ZP0', 'ZPp'):
                        for z in range(n):
                            for uu in range(n):
                                if le[uu][z]: add([-s, -v('JPj', z), -v('JPu', uu)])
                    if col == 'ZJp':
                        for y in range(n):
                            for z in range(n): add([-s, -fl(y), -v('JPj', z), -P(y, z, z)])
                if col == 'JBo':
                    for y in range(n):
                        for z in range(n): add([-s, -fl(y), -v('JPj', z), -P(y, z, z)])
                if col == 'JBTo':
                    for y in range(n): add([-s, -fl(y), -P(y, top, top)])
                if col in ('RJTo', 'JTNo'): add([-s, v('JPj', top)])
                if col == 'RJTo': add([-s, -R(2, top)])
                if col == 'JTNo': add([-s] + [P(0, top, at) for at in range(n) if h[at] == 1])
            if col in ('UB', 'BR'):
                fl = lambda y: v('fl', y)
                for y in range(n): iff_and(fl(y), [-P(0, y, at) for at in range(n) if h[at] == 1])
                for y in range(n): add([-s, -fl(y), -P(y, top, top)])
                if col == 'UB':
                    for w in range(n): add([-s, -v('JPu', w), -fl(w)])
            if col in ('AU', 'AUT'):
                for y in range(n):
                    for w in range(n): add([-s, -R(1, y), -v('JPu', w), -Q(y, w)])
            if col in ('JPT', 'AUT'):
                for c in on:
                    for t in range(n):
                        if h[t] != 1 or not le[t][c]: continue
                        for B in range(n):
                            if h[B] >= 4 and le[t][B]: add([-s, -Sm(c), -pre(t, B)])
            if col == 'LH':
                add([-s] + [v('LHc', c) for c in on])
                for c in on:
                    add([-v('LHc', c), Sm(c)])
                    for z1 in lowz:
                        if not (le[c][z1] and z1 != c): continue
                        for w in range(n): add([-v('LHc', c), -v('LD', c, z1), -P(0, top, w), -Q(w, z1)])
            if col[:2] == 'LR' or col in ('JA2', 'JH'):
                for c in on:
                    for e in on:
                        if c == e: continue
                        for z1 in lowz:
                            if not (le[c][z1] and z1 != c): continue
                            for z2 in lowz:
                                if not (le[e][z2] and z2 != e): continue
                                g = [-s, -Sm(c), -Sm(e), -ED(c, e, 'r'), -v('LD', c, z1), -v('LD', e, z2)]
                                if col in ('LRa', 'LR'): add(g + [-pre(0, z1), -Q(z1, jn[z1][z2])])
                                if col in ('LRb', 'LR'):
                                    for x in range(n): add(g + [-R(1, x), -pre(x, jn[z1][z2])])
                                if col == 'JA2':
                                    add(g + [-R(1, jn[z1][z2])])
                                    for x in range(n): add(g + [-R(1, x), -Q(x, jn[z1][z2])])
                                if col == 'JH':
                                    for w in range(n): add(g + [-P(0, top, w), -Q(w, jn[z1][z2])])
            if col[:2] == 'JE':
                jj = int(col[2:]); assert jj <= k + 1
                for c in on:
                    for e in on:
                        if c == e: continue
                        for z1 in lowz:
                            if not (le[c][z1] and z1 != c): continue
                            for z2 in lowz:
                                if not (le[e][z2] and z2 != e): continue
                                add([-s, -Sm(c), -Sm(e), -ED(c, e, 'r'), -v('LD', c, z1), -v('LD', e, z2), -R(jj, jn[z1][z2])])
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
        cubes = [int(u) for f in SPEC.split('+') if f[:1] == '@' for u in f[1:].split(',') if u != ''] if col == 'NCCr' else []
        if cubes:   # cube split: NCCr is UNSAT iff it is UNSAT with S(q) assumed, for every listed row q (the cubes must cover 'on')
            ok = False
            for q0 in cubes:
                tq = time.time(); ok = S.solve(assumptions=[sels[col], v('S', col, q0)] + [-sels[d] for d in COLS if d != col])
                print(f'    cube S({q0}): {"SAT" if ok else "unsat"} {time.time() - tq:.0f}s', flush=True)
                if ok: break
                S.add_clause([-v('S', col, q0)])   # no cycle through q0: valid for every later NCCr cube
        else:
            ok = S.solve(assumptions=[sels[col]] + [-sels[d] for d in COLS if d != col])
        if not ok: out.append((col, 'unsat', None)); continue
        val = set(l for l in S.get_model() if l > 0)
        F = [[max((u for u in range(n) if v('P', x, y, u) in val), key=lambda u: h[u]) for y in range(n)] for x in range(n)]
        for x in range(n):
            for y in range(n): assert all(le[u][F[x][y]] == (v('P', x, y, u) in val) for u in range(n))
        A, B, Rs, dsc, good = replay(L, F)
        check_spec(L, F, A, B, Rs, SPEC)
        assert True or (top not in Rs[k + 1] and all(h[z] <= k + (2 if col == 'NCCt' else 1) for z in Rs[k + 1]) and any(h[z] > k for z in Rs[k])), 'world'
        pass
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
        if col == 'NCCr': assert cyc(False, [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]), 'cycle replay r'
        if col == 'NCCt': assert cyc(False), 'cycle replay t'
        if col in ('JF', 'JS2'):
            Sx = {q for q in on if v('S', col, q) in val}
            assert Sx and all(any(edge(c, e) for e in Sx) for c in Sx), 'JF: S successor-closed'
            J = 0
            for c in Sx: J = jn[J][lam(c)]
            p0 = F[0][J]
            if col == 'JF': assert F[0][p0] != 0, ('JF', J, p0)
            else: assert J not in Rs[2], ('JS2', J)
            print(f'    {col} replay ok: S={sorted(Sx)} J={J} p={p0} F(⊥,p)={F[0][p0]}', flush=True)
        if col[0] == 'Z':
            Sx = {q for q in on if v('S', col, q) in val}
            assert Sx and all(any(edge(c, e) for e in Sx) for c in Sx), col + ': S successor-closed'
            J = 0
            for c in Sx: J = jn[J][lam(c)]
            p0 = F[0][J]
            ats = [t for t in range(n) if h[t] == 1]
            ht = lambda t: all(not le[F[t][B]][t] for B in range(n) if h[B] >= k + 2 and le[t][B])
            htB = lambda t, B: not le[F[t][B]][t]
            trt = [t for t in ats if any(le[t][c] for c in Sx)]
            if col in ('ZOg', 'ZOt', 'ZOa', 'ZOj', 'ZOJ'):
                xsel = [x for x in range(n) if v('ZX', col, x) in val]; assert len(xsel) == 1; x0 = xsel[0]
                assert le[F[x0][J]][x0] and not le[J][x0], col + ': not a BJ counterexample'
                nout = 0
                for t in ats:
                    for p_ in Sx:
                        for c in Sx:
                            if c == p_ or not edge(p_, c) or le[lam(c)][lam(p_)] or not le[t][c]: continue
                            if col != 'ZOa' and not le[t][p_]: continue
                            for T in range(n):
                                if col == 'ZOt' and T != top: continue
                                if col == 'ZOj' and not le[J][T]: continue
                                if col == 'ZOJ' and T != J: continue
                                if le[lam(p_)][T] and le[lam(c)][T] and le[F[t][T]][T]:
                                    assert le[c][jn[F[t][T]][t]], (col, 'output fails', t, p_, c, T); nout += 1
                print(f'    {col}: x = {x0} h(x) = {h[x0]} x<=J {le[x0][J]} outputs checked {nout} trace atoms failing HT {[t for t in ats if any(le[t][c] for c in Sx) and not ht(t)]} S={sorted(Sx)} J={J}', flush=True)
            elif col in ('ZQj', 'ZQt', 'ZRs', 'ZRa', 'ZRc', 'ZRo', 'ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp', 'ZQp', 'ZQpt', 'ZQl', 'ZQlt', 'ZQv', 'ZQc', 'ZQn', 'ZQw', 'ZQe'):
                its = [(p_, c, t) for t in ats for p_ in Sx for c in Sx if c != p_ and edge(p_, c) and le[t][p_] and le[t][c]]
                outp = lambda t, p_, c, T: le[c][jn[F[t][T]][t]]
                def Utop(t, p_, c):
                    cand = [T for T in range(n) if le[jn[lam(p_)][lam(c)]][T] and le[F[t][T]][T]]
                    m = [T for T in cand if all(le[T][T2] for T2 in cand)]; assert len(m) == 1; return m[0]
                if col in ('ZQj', 'ZQt', 'ZRs', 'ZRa', 'ZRc', 'ZRo', 'ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp', 'ZQp', 'ZQpt', 'ZQl', 'ZQlt', 'ZQv'):
                    ysel0 = [it for it in its if v('ZQy', col, *it) in val]
                    relr = {'ZRs': lambda a, b: a == b, 'ZRa': lambda a, b: a[2] == b[2], 'ZRc': lambda a, b: a[1] == b[1], 'ZRo': lambda a, b: a != b, 'ZRsc': lambda a, b: a == b, 'ZRac': lambda a, b: a[2] == b[2], 'ZRcc': lambda a, b: a[1] == b[1], 'ZRoc': lambda a, b: a != b, 'ZRf': lambda a, b: a == b, 'ZRfc': lambda a, b: a == b, 'ZRn': lambda a, b: a == b or b[0] == a[1], 'ZRna': lambda a, b: a == b or (b[0] == a[1] and b[2] == a[2]), 'ZRp': lambda a, b: a == b or b[1] == a[0], 'ZRpa': lambda a, b: a == b or (b[1] == a[0] and b[2] == a[2]), 'ZRnp': lambda a, b: a == b or b[0] == a[1] or b[1] == a[0]}.get(col)
                    if relr: assert len(ysel0) == 1, col + ': exactly one item'
                    if col in ('ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRfc'): assert all(any(edge(p_, c) for p_ in Sx) for c in Sx), col + ': S not closed'
                    if col in ('ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp'):
                        for s_ in range(n):
                            if h[s_] != 1: continue
                            C = [q for q in Sx if le[s_][q]]
                            while True:
                                C2 = [c for c in C if any(edge(c, e) for e in C) and any(edge(p_, c) for p_ in C)]
                                if C2 == C: break
                                C = C2
                            assert not C, (col, 'OAF violated at atom', s_, C)
                    for (p_, c, t) in its:
                        if relr and not relr(ysel0[0], (p_, c, t)): continue
                        for T in range(n):
                            if col in ('ZQt', 'ZQpt', 'ZQlt') and T != top: continue
                            if le[lam(p_)][T] and le[lam(c)][T] and le[F[t][T]][T]: assert outp(t, p_, c, T), (col, 'HO output fails', p_, c, t, T)
                if col == 'ZQw':
                    assert all(outp(t, p_, c, J) for (p_, c, t) in its), 'ZQw: JOut fails'
                    assert not [c for c in Sx if not any(edge(p_, c) for p_ in Sx)], 'ZQw: S not closed'
                if col in ('ZQc', 'ZQn'):
                    assert all(outp(t, p_, c, J) for (p_, c, t) in its), col + ': JOut fails'
                    xsel = [x for x in range(n) if v('ZX', col, x) in val]; assert len(xsel) == 1; x0 = xsel[0]
                    assert le[F[x0][J]][x0] and not le[J][x0], col + ': not a BJ counterexample'
                    srcs = [c for c in Sx if not any(edge(p_, c) for p_ in Sx)]
                    if col == 'ZQc': assert not srcs, 'ZQc: S not closed'
                    print(f'    {col}: x = {x0} rows not <= x {[c for c in sorted(Sx) if not le[c][x0]]} source rows {srcs}', flush=True)
                if col in ('ZQj', 'ZQt', 'ZRs', 'ZRa', 'ZRc', 'ZRo', 'ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp', 'ZQl', 'ZQlt'):
                    ysel = [it for it in its if v('ZQy', col, *it) in val]
                    assert ysel and all(it in its for it in [it for it in [(a, b, c2) for a in on for b in on for c2 in range(n)] if v('ZQy', col, *it) in val]), col + ': selected item not an item'
                    for (p_, c, t) in ysel:
                        if col in ('ZQj', 'ZQt', 'ZRs', 'ZRa', 'ZRc', 'ZRo', 'ZRsc', 'ZRac', 'ZRcc', 'ZRoc', 'ZRf', 'ZRfc', 'ZRn', 'ZRna', 'ZRp', 'ZRpa', 'ZRnp'): assert not outp(t, p_, c, J), (col, 'JOut holds at selected item')
                        else: assert not le[Utop(t, p_, c)][J], (col, 'hinge top <= J at selected item')
                    print(f'    {col}: failing items {ysel} hinge tops {[Utop(t, p_, c) for (p_, c, t) in ysel]}', flush=True)
                if col in ('ZQp', 'ZQpt'): assert not le[F[0][J]][J], col + ': F(bot,J) <= J'
                if col == 'ZQv': assert J != top, 'ZQv: J = top'
                if col == 'ZQe':
                    assert J != top, 'ZQe: J = top'
                    assert all(not le[F[t][B]][t] for (p_, c, t) in its for B in range(n) if h[B] >= k + 2 and le[t][B]), 'ZQe: edge HT'
                print(f'    {col}: items {len(its)} HO-at-all-T checked; J = {J} h(J) = {h[J]} top = {top}', flush=True)
            elif col in ('ZBc', 'ZBx', 'ZBo', 'ZBi', 'ZBm', 'ZBd', 'ZBe', 'ZBu', 'ZBh', 'ZBs', 'ZBg', 'ZBu'):
                xsel = [x for x in range(n) if v('ZX', col, x) in val]; assert len(xsel) == 1, 'one x'; x0 = xsel[0]
                assert le[F[x0][J]][x0] and not le[J][x0], col + ': selected x not a BJ counterexample'
                hiB = lambda t: [B for B in range(n) if h[B] >= k + 2 and le[t][B]]
                if col == 'ZBc': assert all(htB(t, B) for t in trt for B in hiB(t) if le[J][B]), 'ZBc HT'
                if col == 'ZBx':
                    Bx = jn[x0][J]; assert all(htB(t, Bx) for t in trt if Bx in hiB(t)), 'ZBx HT'
                if col == 'ZBo': assert all(ht(t) for t in trt if not le[t][x0]), 'ZBo HT'
                if col == 'ZBi': assert all(ht(t) for t in trt if le[t][x0]), 'ZBi HT'
                if col == 'ZBd': assert all(htB(t, B) for t in trt for B in hiB(t) if le[B][x0]), 'ZBd HT'
                if col == 'ZBe': assert all(htB(t, B) for t in trt for B in hiB(t) if le[B][x0] and le[B][J]), 'ZBe HT'
                if col == 'ZBu': assert all(htB(t, B) for t in trt for B in hiB(t) if le[B][jn[x0][J]]), 'ZBu HT'
                nr = lambda t: sum(1 for c in Sx if le[t][c])
                if col == 'ZBg':
                    em = [t for t in trt if any(le[t][c] and le[t][e2] and edge(c, e2) for c in Sx for e2 in Sx)]
                    assert all(ht(t) for t in em), 'ZBg HT'
                    print(f'    edge-meet atoms {em}; hub atoms {[t for t in trt if nr(t) >= 2]}', flush=True)
                if col == 'ZBh': assert all(ht(t) for t in trt if nr(t) >= 2), 'ZBh HT'
                if col == 'ZBs': assert all(ht(t) for t in trt if nr(t) == 1), 'ZBs HT'
                if col in ('ZBh', 'ZBs'): print(f'    rows per trace atom: {[(t, nr(t), ht(t)) for t in trt]}', flush=True)
                if col == 'ZBm': assert all(ht(t) for t in trt if le[t][x0] and any(le[t][c] and not le[c][x0] for c in Sx)), 'ZBm HT'
                print(f'    {col}: x = {x0} h(x) = {h[x0]} x<=J {le[x0][J]} F(x,J) = {F[x0][J]} trace atoms {trt} (<= x: {[t for t in trt if le[t][x0]]}) rows not <= x: {[c for c in sorted(Sx) if not le[c][x0]]}', flush=True)
            elif col in ('ZB0', 'ZP0'): assert all(ht(t) for t in ats if any(le[t][c] for c in Sx)), col + ' trace HT'
            else: assert all(ht(t) for t in ats if le[t][p0]), col + ' HT at atoms <= p'
            bad = [t for t in ats if any(le[t][c] for c in Sx) and not ht(t)]
            extra = ''
            if col in ('ZB0', 'ZBp') + ('ZBc', 'ZBx', 'ZBo', 'ZBi', 'ZBm', 'ZBd', 'ZBe', 'ZBu', 'ZBh', 'ZBs', 'ZBg', 'ZOg', 'ZOt', 'ZOa', 'ZOj', 'ZOJ', 'ZQc', 'ZQn', 'ZBu'):
                xs = [x for x in range(n) if le[F[x][J]][x] and not le[J][x]]
                assert xs, col + ': no prefixed x with J not below x'
                extra = f'prefixed x not above J: {xs}'
            if col in ('ZP0', 'ZPp'):
                assert not le[p0][J], col + ': p <= J'
                extra = ''
            if col == 'ZJp':
                assert not any(le[J][F[y][J]] for y in range(n) if F[0][y] == 0), 'ZJp: a JBridge witness'
                extra = 'no JBridge witness'
            print(f'    {col} replay ok: S={sorted(Sx)} J={J} p={p0} h(p)={h[p0]} trace atoms failing HT={bad} {extra}', flush=True)
        if col in ('JBo', 'JBt', 'JBTo', 'RJTo', 'JTNo'):
            Sx = {q for q in on if v('S', col, q) in val}
            assert Sx and all(any(edge(c, e) for e in Sx) for c in Sx), col + ': S successor-closed'
            J = 0
            for c in Sx: J = jn[J][lam(c)]
            flat = [y for y in range(n) if F[0][y] == 0]
            if col in ('JBo', 'JBt'): assert not any(le[J][F[y][J]] for y in flat), 'JBo'
            if col == 'JBt':
                trt = [t for t in range(n) if h[t] == 1 and any(le[t][c] for c in Sx)]
                assert all(not le[F[t][B]][t] for t in trt for B in range(n) if h[B] >= k + 2 and le[t][B]), 'JBt HT'
            if col == 'JBTo': assert not any(F[y][top] == top for y in flat), 'JBTo'
            if col in ('RJTo', 'JTNo'): assert J == top, col
            if col == 'RJTo': assert top not in Rs[2], 'RJTo'
            if col == 'JTNo': assert F[0][top] != 0, 'JTNo'
            print(f'    {col} replay ok: S={sorted(Sx)} J={J} u={F[0][top]} p={F[0][J]} top∈R2={top in Rs[2]}', flush=True)
        if col in ('UB', 'BR'):
            Sx = {q for q in on if v('S', col, q) in val}
            assert Sx and all(any(edge(c, e) for e in Sx) for c in Sx), 'UB: S successor-closed'
            uu = F[0][top]
            assert not any(F[0][y] == 0 and F[y][top] == top for y in range(n)), 'UB: a bridge'
            if col == 'UB': assert F[0][uu] != 0, 'UB: u flat'
            print(f'    {col} replay ok: S={sorted(Sx)} u={uu} h={h[uu]} F(0,u)={F[0][uu]} no bridge', flush=True)
        if col in ('AU', 'AUT'):
            Sx = {q for q in on if v('S', col, q) in val}
            assert Sx and all(any(edge(c, e) for e in Sx) for c in Sx), 'AU: S successor-closed'
            if col == 'AUT': assert all(not le[F[t][B]][t] for c in Sx for t in range(n) if h[t] == 1 and le[t][c] for B in range(n) if h[B] >= 4 and le[t][B]), 'AUT: trace HT'
            uu = F[0][top]
            assert not any(le[uu][A[y]] for y in Rs[1]), ('AU', uu)
            print(f'    AU replay ok: S={sorted(Sx)} u={uu} h={h[uu]} F(0,u)={F[0][uu]}', flush=True)
        if col == 'JPT':
            Sx = {q for q in on if v('S', col, q) in val}
            assert all(not le[F[t][B]][t] for c in Sx for t in range(n) if h[t] == 1 and le[t][c] for B in range(n) if h[B] >= 4 and le[t][B]), 'JPT: trace HT'
        if col in ('JP', 'JP0', 'JPT'):
            Sx = {q for q in on if v('S', col, q) in val}
            assert Sx and all(any(edge(c, e) for e in Sx) for c in Sx), 'JP: S successor-closed'
            J = 0
            for c in Sx: J = jn[J][lam(c)]
            uu = F[0][top] if col == 'JP' else F[0][J]
            assert not le[J][F[uu][J]], ('JP: J post-fixed', J, uu, F[uu][J])
            print(f'    JP replay ok: S={sorted(Sx)} J={J} u={uu} F(u,J)={F[uu][J]} a(u)={A[uu]}', flush=True)
        if col == 'LH':
            Sx = {q for q in on if v('S', col, q) in val}
            assert Sx and all(any(edge(c, e) for e in Sx) for c in Sx), 'LH: S successor-closed'
            bad = [c for c in Sx if not le[lam(c)][A[F[0][top]]]]
            assert bad, 'LH: every line below a(u)'
            print(f'    LH replay ok: S={sorted(Sx)} lines above a(u) at {bad}', flush=True)
        if col[:2] == 'LR' or col in ('JA2', 'JH'):
            Sx = {q for q in on if v('S', col, q) in val}
            assert Sx and all(any(edge(c, e) for e in Sx) for c in Sx), ('LR: S successor-closed', sorted(Sx), {c: [e for e in Sx if edge(c, e)] for c in Sx}, {q: lam(q) for q in Sx})
            for c in Sx:
                for e in Sx:
                    if not edge(c, e): continue
                    jz = jn[lam(c)][lam(e)]
                    if col in ('LRa', 'LR'): assert not (F[0][lam(c)] == 0 and le[jz][A[lam(c)]]), ('LR: a-route', c, e)
                    if col in ('LRb', 'LR'): assert not any(le[F[x][jz]][x] for x in Rs[1]), ('LR: b-route', c, e)
                    if col == 'JH': assert not le[jz][A[F[0][top]]], ('JH: hub route', c, e)
                    if col == 'JA2': assert jz not in Rs[1] and not any(le[jz][A[x]] for x in Rs[1]), ('JA2: a-route', c, e)
            print(f'    {col} replay ok: S={sorted(Sx)}', flush=True)
        if col[:2] == 'JE':
            jj = int(col[2:]); Xr_ = [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]
            Sx = {q for q in on if v('S', col, q) in val}
            assert Sx and Sx <= set(Xr_) and all(any(edge(c, e) for e in Sx) for c in Sx), 'JE: S successor-closed'
            for c in Sx:
                for e in Sx:
                    if edge(c, e): assert jn[lam(c)][lam(e)] not in Rs[jj], ('JE: edge join in R_j', c, e)
            print(f'    {col} replay ok: S={sorted(Sx)} joins={sorted({jn[lam(c)][lam(e)] for c in Sx for e in Sx if edge(c, e)})}', flush=True)
        NEWC = col[:2] in ('EJ', 'EK', 'TX', 'TY', 'SJ', 'SK', 'BJ', 'BK', 'TA', 'TB', 'TD', 'TC', 'TJ', 'TL', 'TO', 'TE', 'TF', 'TQ', 'TR', 'EG')
        if NEWC or col[:3] in ('MCc', 'MCh', 'MCn'):
            M = int(col[2:]) if NEWC else int(col[3:])
            cy = [next(q for q in on if v('MP', col, i, q) in val) for i in range(M)]
            assert len(set(cy)) == M
            for i in range(M):
                c0 = cy[i]; e0 = cy[(i + 1) % M]
                assert lam(c0) != top and le[c0][lam(c0)] and lam(c0) != c0, 'row'
                assert edge(c0, e0), 'cycle edge'
                if (NEWC and col[:2] != 'TC') or col[:3] in ('MCc', 'MCn'):
                    for j in range(M):
                        if j not in (i, (i + 1) % M): assert not edge(c0, cy[j]), 'chord'
            mt = cy[0]
            for q in cy: mt = L.meet[mt][q]
            HTy = lambda y: (col[:2] not in ('TD', 'TF') or h[y] == k + 2) and (col[:2] != 'TF' or any(le[lam(q)][y] for q in cy)) and (col[:2] != 'TA' or any(le[q][y] for q in cy)) and (col[:2] != 'TB' or any(le[lam(q)][y] for q in cy)) and (col[:2] != 'TQ' or any(le[lam(q)][y] and le[F[mt][lam(q)]][mt] for q in cy)) and (col[:2] != 'TR' or any(le[lam(q)][y] and not le[F[mt][lam(q)]][mt] for q in cy)) and (col[:2] != 'TE' or h[y] == k + 2) and (col[:2] not in ('TJ', 'TL', 'TO', 'TE') or any(lam(cy[i]) != lam(cy[j]) and jn[lam(cy[i])][lam(cy[j])] == y for i in ([0] if col[:2] == 'TO' else range(M)) for j in ([(i + 1) % M] if col[:2] in ('TJ', 'TO', 'TE') else range(M))))
            assert col[:3] == 'MCn' or col[:2] == 'TY' or all(not le[F[mt][y]][mt] for y in range(n) if h[y] >= k + 2 and HTy(y)), 'HT at meet'
            if NEWC:
                assert h[mt] == k - 2, 'depth 2'
                em = [L.meet[cy[i]][cy[(i + 1) % M]] for i in range(M)]
                if col[:2] == 'EG': assert all(not le[F[x][y]][x] for x in em for y in range(n) if h[y] >= k + 2 and le[x][y]), 'HT at edge meets'
                if col[:2] in ('TX', 'TY', 'TA', 'TB', 'TD', 'TC', 'TJ', 'TL', 'TO', 'TE', 'TF', 'TQ', 'TR'): assert all(em[i] != em[(i + 1) % M] for i in range(M)), 'no triple'
                elif col[:2] in ('BJ', 'BK'):
                    ok = False
                    J = lambda a: jn[lam(cy[a % M])][lam(cy[(a + 1) % M])]
                    for i in range(M):
                        x = em[i]
                        if em[(i - 1) % M] == x: continue
                        if col[:2] == 'BJ':
                            if em[(i + 1) % M] != x or em[(i + 2) % M] == x: continue
                            if not le[F[x][J(i - 1)]][x] and not le[F[x][J(i + 1)]][x]: ok = True
                        else:
                            if em[(i + 1) % M] == x: continue
                            if not le[F[x][J(i - 1)]][x] and not le[F[x][J(i)]][x]: ok = True
                    assert ok, 'both-join witness'
                elif col[:2] in ('SJ', 'SK'):
                    ok = False
                    for i in range(M):
                        x = em[i]
                        if em[(i - 1) % M] == x or (em[(i + 1) % M] == x) != (col[:2] == 'SJ'): continue
                        y = jn[lam(cy[(i - 1) % M])][lam(cy[i])]
                        if not le[F[x][y]][x]: ok = True
                    assert ok, 'start-join witness'
                else:
                    ok = False
                    for i in range(M):
                        x = em[(i + 1) % M]
                        if em[(i + 2) % M] == x or (em[i] == x) != (col[:2] == 'EJ'): continue
                        y = jn[lam(cy[(i + 1) % M])][lam(cy[(i + 2) % M])]
                        if not le[F[x][y]][x]: ok = True
                    assert ok, 'end-join witness'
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

def check_spec(L, F, A, B, Rs, spec):
    """brute-force replay of the world flags (independent of the clauses)."""
    n = L.n; le = L.le; h = L.rank; top = L.top
    fl = [f for f in (spec.split('+') if spec else []) if f[:1] != '@']
    if 'W' in fl: fl = [f for f in fl if f != 'W'] + [f'TO{k + 1}', f'T{k + 1}_{k + 1}', 'NT', 'DF']
    hi = lambda y: h[y] >= k + 2
    for f in fl:
        if f[:2] in ('HU', 'HT'):
            j = int(f[2:]); assert all(not le[F[x][y]][x] for x in range(n) if h[x] <= j for y in range(n) if hi(y) and (f[:2] == 'HT' or le[x][y])), f
        elif f[:2] == 'TK': assert all(not le[F[x][y]][x] for x in Rs[int(f[2:])] for y in range(n) if hi(y)), f
        elif f[:2] == 'AH': assert all(h[A[x]] <= k + 1 for x in Rs[int(f[2:])]), f
        elif f[:2] == 'TO': assert top not in Rs[int(f[2:])], f
        elif f[:2] == 'TA': assert not any(F[r][top] == top for r in Rs[int(f[2:])]), f
        elif f[:3] == 'NBR': assert not any(F[L.bot][r] == L.bot and F[r][top] == top and h[r] >= int(f[3:]) for r in range(n)), f
        elif f[:3] == 'NBE': assert not any(F[L.bot][r] == L.bot and F[r][top] == top and h[r] == int(f[3:]) for r in range(n)), f
        elif f == 'NT': assert any(h[z] > k for z in Rs[k]), f
        elif f == 'DF': assert not any(h[r] >= i and le[r][F[r][r]] for i in range(1, k) for r in Rs[i]), f
        elif f[0] == 'T' and '_' in f:
            j, bnd = (int(u) for u in f[1:].split('_')); assert all(h[z] <= bnd for z in Rs[j]), f

import multiprocessing as mp
def one(args):
    name, spec, idx = args
    global SPEC
    SPEC = spec
    L = LAT[idx]; t0 = time.time(); r = run(L)
    return name, spec, idx, L.n, L.height, r, time.time() - t0
LAT = {}
for idx, L in enumerate(lattices(rest)):
    if part and idx % part[1] != part[0]: continue
    if ONLY is not None and idx not in ONLY: continue
    LAT[idx] = L
print('quantifier: for each variant V (world flags) and column C: SAT = a model of V in which C holds (for NCCr: some', flush=True)
print('  cycle of height-k rows q < lam_q, edge c->e iff e != c, e <= lam_c, lam_e != lam_c); UNSAT = V excludes every such cycle.', flush=True)
T = collections.Counter(); models = []
jobs = [(nm, sp, idx) for idx in LAT for nm, sp in VARIANTS]
with mp.get_context('fork').Pool(min(len(jobs), int(__import__('os').environ.get('NPROC', '4')))) as pool:
  for name, spec, idx, nL, HL, r, dt in pool.imap_unordered(one, jobs):
    if r is None: continue
    L = LAT[idx]
    w = max(sum(1 for z in range(L.n) if L.rank[z] == lv) for lv in range(L.height + 1))
    line = []
    for col, st, m in r:
        T[name, col, st] += 1
        if m and 'cycle' in m: line.append(f"{col}:{st}(cycle={m['cycle']} lam={m['lam']} meet={m['meet']} h={m['hmeet']})")
        else: line.append(f'{col}:{st}' + (f"(X={m['X']} sinks={m['sinks']} good={m['good']})" if m and col != 'vac' else ''))
        if m: models.append(dict(col=col, variant=name, spec=spec, idx=idx, sets=L.S, F=m['F'], k=k))
    print(f'  [{name}={spec}] #{idx} n={L.n} H={L.height} w={w} ' + ' '.join(line) + f' {dt:.0f}s', flush=True)
    if models: json.dump(models, open('ej375_' + '_'.join(COLS[:3]) + '_' + '_'.join([str(k)] + rest[:5] + [nm for nm, _ in VARIANTS] + ([f'o{min(ONLY)}'] if ONLY else [])) + '.json', 'w'))
print('TOTAL', dict(T), flush=True)
raise SystemExit
T = collections.Counter(); models = []
for idx, L in enumerate(lattices(rest)):
    if part and idx % part[1] != part[0]: continue
    if ONLY is not None and idx not in ONLY: continue
    t0 = time.time(); r = run(L)
    if r is None: continue
    w = max(sum(1 for z in range(L.n) if L.rank[z] == lv) for lv in range(L.height + 1))
    line = []
    for col, st, m in r:
        T[col, st] += 1
        if m and 'cycle' in m: line.append(f"{col}:{st}(cycle={m['cycle']} lam={m['lam']} meet={m['meet']} h={m['hmeet']})")
        else: line.append(f'{col}:{st}' + (f"(X={m['X']} sinks={m['sinks']} good={m['good']})" if m and col != 'vac' else ''))
        if m: models.append(dict(col=col, idx=idx, sets=L.S, F=m['F'], k=k))
    print(f'  #{idx} n={L.n} H={L.height} w={w} ' + ' '.join(line) + f' {time.time() - t0:.0f}s', flush=True)
print('TOTAL', dict(T), flush=True)
if models: json.dump(models, open('ex5_' + '_'.join(COLS[:3]) + '_' + '_'.join([str(k)] + rest[:5] + ([f'p{part[0]}'] if part else [])) + '.json', 'w'))
