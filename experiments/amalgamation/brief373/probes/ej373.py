"""brief373 ej373: ej3 (direct372) + POINTER columns (brief run 47). All over a chordless simple cycle Z of height-k rows
q < lam_q with meet t of height EXACTLY k-2 (depth 2), TRIPLES ALLOWED, and the LineGap hypothesis LH: HT-up at t at every
high column (h >= k+2) above some cycle line. phi = F t; T = least phi-prefixed above all lines; D = phi T v t;
U+_i = least phi-prefixed above L_i, L_{i+1}; Om+-_i = {w in [L_i, U+-_i], h w >= k+2, phi w <= L_i}; psi = phi w v t.
PEAK(l): rows z_l, z_{l+1} not <= D and no w in Om-_l u Om+_l has phi w <= em_l.  SINK(j): z_j not <= D, em_{j-1} = em_j
(triple) and some w in Om-_j has phi w <= em_j.  VALLEY(j): z_j, z_{j+1} not <= D, em_j no triple point, and em_j in both
Psi-_j and Psi+_j.
  HYm  the hypothesis alone (LH + depth-2 chordless m-cycle, triples allowed)          SAT = hypothesis model
  PSm  HY and #PEAK >= #SINK + 2                                    SAT refutes PeakSink(k)   (lead)
  PMm  HY and #PEAK >= #SINK + 1                                    SAT refutes 'PEAK <= SINK' (calibrated mutant)
  SWm  HY and a SINK z_j whose triple point x = em_j has HT-up at x  SAT refutes SinkWitness(k) (programme B)
  SVm  HY and a VALLEY em_j with HT-up at em_j                       SAT refutes ValleyWitness (mutant of SW)
Every SAT model is replayed by probes/pointer373.py (brute force from the statements). Flag noworld.
"""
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
from pysat.card import CardEnc, EncType
import pointer373
MYC = ('HY', 'PS', 'PM', 'SW', 'SV')
argv = sys.argv[1:]; k = int(argv[0]); COLS = argv[1].split(','); rest = argv[2:]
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

def pointer_replay(L, F, col, cy):
    """Brute-force replay (probes/pointer373.py): find the cycle cy and check the column's property."""
    M = len(cy); recs = pointer373.analyse(L.S, F, k)
    rot = None
    for r in recs:
        Z = r['Z']
        if len(Z) == M and set(Z) == set(cy):
            j = Z.index(cy[0])
            if Z[j:] + Z[:j] == cy: rot = r
    assert rot is not None, 'replay: cycle not found'
    assert rot['LH'], 'replay: LineGap hypothesis'
    npk = len(rot['peaks']); nsk = len(rot['sinks'])
    if col[:2] == 'PS': assert npk >= nsk + 2, ('replay PS', npk, nsk)
    if col[:2] == 'PM': assert npk >= nsk + 1, ('replay PM', npk, nsk)
    if col[:2] == 'SW': assert any(not rot['htfail'][x] for x in rot['sinkx']), 'replay SW'
    if col[:2] == 'SV': assert any(not rot['htfail'][x] for x in rot['valleyx']), 'replay SV'
    print('    replay', col, 'Z', rot['Z'], 'em', rot['em'], 'triples', rot['triples'], 'peaks', rot['peaks'], 'sinks', rot['sinks'],
          'valleys', rot['valleys'], 'third', rot['third'], 'Drow', rot['Drow'], flush=True)
    return rot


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
    def pointer_clauses(col, M, s, Pq, EMp):
        LDP = lambda i, z: v('LDP', col, i % M, z)
        for i in range(M):
            for z in lowz:
                prs = []
                for q in on:
                    g = v('LDPq', col, i, q, z); iff_and(g, [Pq(i, q), v('LD', q, z)]); prs.append(g)
                iff_or(LDP(i, z), prs)
        tl = [t for t in range(n) if h[t] == k - 2]
        MIMc = lambda t: v('MIM', col, t)
        PT = lambda y, u: v('PT', col, y, u)                      # u <= phi(y) = F(t*, y)
        for y in range(n):
            for u in range(n):
                gs = []
                for t in tl:
                    g = v('PTt', col, t, y, u); iff_and(g, [MIMc(t), P(t, y, u)]); gs.append(g)
                iff_or(PT(y, u), gs)
        Lle = lambda i, y: v('Lle', col, i % M, y)
        for i in range(M):
            for y in range(n): iff_or(Lle(i, y), [LDP(i, z) for z in lowz if le[z][y]])
        AA = lambda y: v('AA', col, y)
        for y in range(n): iff_and(AA(y), [Lle(i, y) for i in range(M)])
        PRE = lambda y: v('PREp', col, y)                         # phi y <= y
        for y in range(n): iff_and(PRE(y), [-PT(y, u) for u in range(n) if not le[u][y]])
        Tv = lambda y: v('Tv', col, y)                            # T (least prefixed above all lines)
        add([-s] + [Tv(y) for y in range(n)])
        for y in range(n):
            add([-Tv(y), AA(y)]); add([-Tv(y), PRE(y)])
            for y2 in range(n):
                if not le[y][y2]: add([-Tv(y), -AA(y2), -PRE(y2)])
        FTle = lambda u: v('FTle', col, u)
        for u in range(n):
            gs = []
            for y in range(n):
                g = v('FTy', col, y, u); iff_and(g, [Tv(y), PT(y, u)]); gs.append(g)
            iff_or(FTle(u), gs)
        FTv = lambda e: v('FTv', col, e)
        for e in range(n): iff_and(FTv(e), [FTle(e)] + [-FTle(u) for u in range(n) if not le[u][e]])
        Dv = lambda d: v('Dv', col, d)
        for d in range(n):
            gs = []
            for e in range(n):
                for t in tl:
                    if jn[e][t] == d:
                        g = v('Det', col, e, t); iff_and(g, [FTv(e), MIMc(t)]); gs.append(g)
            iff_or(Dv(d), gs)
        Dle = lambda x: v('Dle', col, x)
        for x in range(n): iff_or(Dle(x), [Dv(d) for d in range(n) if le[x][d]])
        RD = lambda i: v('RD', col, i % M)                        # row at position i is <= D
        for i in range(M):
            gs = []
            for q in on:
                g = v('RDq', col, i, q); iff_and(g, [Pq(i, q), Dle(q)]); gs.append(g)
            iff_or(RD(i), gs)
        Uv = lambda i, y: v('Uv', col, i % M, y)                  # U+_i
        for i in range(M):
            add([-s] + [Uv(i, y) for y in range(n)])
            for y in range(n):
                add([-Uv(i, y), Lle(i, y)]); add([-Uv(i, y), Lle(i + 1, y)]); add([-Uv(i, y), PRE(y)])
                for y2 in range(n):
                    if not le[y][y2]: add([-Uv(i, y), -Lle(i, y2), -Lle(i + 1, y2), -PRE(y2)])
        high = [w for w in range(n) if h[w] >= k + 2]
        PH = lambda w, z: v('PH', col, w, z)                      # phi w <= z
        for w in high:
            for z in range(n):
                if h[z] <= k + 1: iff_and(PH(w, z), [-PT(w, u) for u in range(n) if not le[u][z]])
        Uge = lambda i, w: v('Uge', col, i % M, w)
        for i in range(M):
            for w in high: iff_or(Uge(i, w), [Uv(i, y) for y in range(n) if le[w][y]])
        PHL = lambda i, w: v('PHL', col, i % M, w)
        for i in range(M):
            for w in high:
                gs = []
                for z in lowz:
                    g = v('PHLz', col, i, w, z); iff_and(g, [LDP(i, z), PH(w, z)]); gs.append(g)
                iff_or(PHL(i, w), gs)
        Om = lambda i, sg, w: v('Om', col, i % M, sg, w)
        for i in range(M):
            for w in high:
                iff_and(Om(i, '+', w), [Lle(i, w), Uge(i, w), PHL(i, w)])
                iff_and(Om(i, '-', w), [Lle(i, w), Uge(i - 1, w), PHL(i, w)])
        PHE = lambda i, w: v('PHE', col, i % M, w)                # phi w <= em_i (em_i of height k-1)
        for i in range(M):
            for w in high:
                gs = []
                for x in range(n):
                    if h[x] == k - 1:
                        g = v('PHEx', col, i, w, x); iff_and(g, [EMp(i, x), PH(w, x)]); gs.append(g)
                iff_or(PHE(i, w), gs)
        EI = lambda i, sg: v('EI', col, i % M, sg)                # em_i in Psi^sg_i
        for i in range(M):
            for sg in '+-':
                gs = []
                for w in high:
                    g = v('EIw', col, i, sg, w); iff_and(g, [Om(i, sg, w), PHE(i, w)]); gs.append(g)
                iff_or(EI(i, sg), gs)
        PK = lambda l: v('PKl', col, l % M)
        for l in range(M): iff_and(PK(l), [-RD(l), -RD(l + 1), -EI(l, '+'), -EI(l, '-')])
        TR = lambda i: v('TRi', col, i % M)                       # em_i = em_{i+1}
        for i in range(M):
            gs = []
            for x in range(n):
                g = v('TRx', col, i, x); iff_and(g, [EMp(i, x), EMp(i + 1, x)]); gs.append(g)
            iff_or(TR(i), gs)
        SKv = lambda j: v('SKj', col, j % M)
        for j in range(M): iff_and(SKv(j), [-RD(j), TR(j - 1), EI(j, '-')])
        if col[:2] in ('PS', 'PM'):
            bound = M + (2 if col[:2] == 'PS' else 1)
            cnf = CardEnc.atleast(lits=[PK(l) for l in range(M)] + [-SKv(j) for j in range(M)], bound=bound,
                                  top_id=len(pool), encoding=EncType.seqcounter)
            for vid in range(len(pool) + 1, cnf.nv + 1): pool[('cardaux', col, vid)] = vid
            for cl in cnf.clauses: add([-s] + cl)
        if col[:2] in ('SW', 'SV'):
            ws = []
            for j in range(M):
                g = v('SWsel', col, j); ws.append(g)
                if col[:2] == 'SW': add([-g, SKv(j)])
                else:
                    for l in (-RD(j), -RD(j + 1), EI(j, '-'), EI(j, '+'), -TR(j - 1), -TR(j)): add([-g, l])
                for x in range(n):
                    if h[x] != k - 1: continue
                    for y in high:
                        if le[x][y]: add([-g, -EMp(j, x), -pre(x, y)])
            add([-s] + ws)
    sels = {}
    if not NOW: world()
    for col in COLS:
        s = v('sel', col); sels[col] = s
        if col == 'vac': continue
        assert col[:2] in ('EJ', 'EK', 'TX', 'TY', 'SJ', 'SK', 'BJ', 'BK', 'TA', 'TB', 'TD', 'TC', 'TJ', 'TL', 'TO', 'TE', 'TF', 'HY', 'PS', 'PM', 'SW', 'SV') or col[:3] in ('MCc', 'MCh', 'MCn') or col in ('NCC', 'NCCm', 'NCCa', 'NCCr', 'NCCn', 'NCCc', 'NCCt', 'SK', 'SKm', 'SKs', 'SKr', 'SKf'), ('unknown column', col)
        NEWC = col[:2] in ('EJ', 'EK', 'TX', 'TY', 'SJ', 'SK', 'BJ', 'BK', 'TA', 'TB', 'TD', 'TC', 'TJ', 'TL', 'TO', 'TE', 'TF', 'HY', 'PS', 'PM', 'SW', 'SV')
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
                        elif col[:2] in ('TB', 'TF', 'HY', 'PS', 'PM', 'SW', 'SV'):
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
                if col[:2] in ('TX', 'TY', 'TA', 'TB', 'TD', 'TC', 'TJ', 'TL', 'TO', 'TE', 'TF'):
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
                elif col[:2] in MYC:
                    pointer_clauses(col, M, s, Pq, EMp)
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
        if col in ('NCC', 'NCCm', 'NCCa', 'NCCr', 'NCCn', 'NCCc', 'NCCt'):
            mut = {'NCC': False, 'NCCm': True, 'NCCa': 'a', 'NCCr': 'r', 'NCCn': 'r', 'NCCc': 'r', 'NCCt': False}[col]; Sm = lambda q: v('S', col, q)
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
        if col == 'NCCr': assert cyc(False, [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]), 'cycle replay r'
        if col == 'NCCt': assert cyc(False), 'cycle replay t'
        NEWC = col[:2] in ('EJ', 'EK', 'TX', 'TY', 'SJ', 'SK', 'BJ', 'BK', 'TA', 'TB', 'TD', 'TC', 'TJ', 'TL', 'TO', 'TE', 'TF', 'HY', 'PS', 'PM', 'SW', 'SV')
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
            HTy = lambda y: (col[:2] not in ('TD', 'TF') or h[y] == k + 2) and (col[:2] != 'TF' or any(le[lam(q)][y] for q in cy)) and (col[:2] != 'TA' or any(le[q][y] for q in cy)) and (col[:2] not in ('TB',) + MYC or any(le[lam(q)][y] for q in cy)) and (col[:2] != 'TE' or h[y] == k + 2) and (col[:2] not in ('TJ', 'TL', 'TO', 'TE') or any(lam(cy[i]) != lam(cy[j]) and jn[lam(cy[i])][lam(cy[j])] == y for i in ([0] if col[:2] == 'TO' else range(M)) for j in ([(i + 1) % M] if col[:2] in ('TJ', 'TO', 'TE') else range(M))))
            assert col[:3] == 'MCn' or col[:2] == 'TY' or all(not le[F[mt][y]][mt] for y in range(n) if h[y] >= k + 2 and HTy(y)), 'HT at meet'
            if NEWC:
                assert h[mt] == k - 2, 'depth 2'
                em = [L.meet[cy[i]][cy[(i + 1) % M]] for i in range(M)]
                if col[:2] in ('TX', 'TY', 'TA', 'TB', 'TD', 'TC', 'TJ', 'TL', 'TO', 'TE', 'TF'): assert all(em[i] != em[(i + 1) % M] for i in range(M)), 'no triple'
                elif col[:2] in MYC:
                    pointer_replay(L, F, col, cy)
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
