# brief run 36: evf36.py, built by patch36.py from ks35.py (brief run 35's tester, copied unchanged into this directory).
# Every anchor must match exactly once (asserted).
#
# NEW COLUMNS (world W0 = guard w0: every row of Z lands, Tb at every row of Z; run with noCG noPJ noUnb to drop the
# tester's standing W extras; NoFix is NOT imposed by any new column):
#   an envN violator at w is (c, y): w a candidate cut (w high, w != top, phi(top) <= w), c an atom of Z below w, y high
#   <= w, envN(c, y) meet w <= c, where envN(c, y) = meet of the descent envelopes E_m(y) of the lines m of Z above c,
#   or E_c(y) if there is none; E_x(y) = meet{u_{j+1}(x) : y <= u_j(x)}.
#   EVv   SAT = some envN violator (c, y) with >= 2 lines of Z above c          (hypothesis models of the open case)
#   EVR   SAT = some envN violator (c, y) with lines of Z above c, such that NO line m of Z above c has
#         lambda(m) meet w <= c with lambda(m) not a line of Z above c           (the residual case EnvViolFix2's hypothesis:
#         SAT = LineDip fails)
#   EVF   SAT = some envN violator (c, y) with c NOT mu-fixed                    (SAT = EnvViolFix fails; LEAD)
#   EVT   SAT = some F^T violator (c, y) (F^T(c, y) = meet of F(m, y) over the lines m of Z above c, F(c, y) if none)
#         with >= 2 lines of Z above c and c NOT mu-fixed                        (calibrated mutant: F^T in place of envN)
#   EVM   SAT = some F violator (c, y) with c NOT mu-fixed  (= §339 VFc, refuted s339_violator_notfixed_width_h8; calibration)
#   EVF2  SAT = some envN violator (c, y) with >= 2 lines of Z above c, in the residual case (EVR's condition), c NOT
#         mu-fixed.  EVF SAT <=> EVF2 SAT by the Lean lemmas envViol_fixed_lineFree / envViol_fixed_viaLine (implied guards);
#         per-cut selectors evf2w(w) for a split run (evfsplit.py)
#   MXC   RN4 world (W0 + NSL, non-base, a candidate cut; NoFix dropped) and EVERY maximal candidate cut (= high coatom
#         above phi(top)) has an envN violator                                   (SAT = MaxCut fails; programme 2)
#   AMX   RN4 world and SOME maximal candidate cut has an envN violator          (SAT = AllMax fails; mutant of MXC)
# §34.3z³²¹: copied from brief318/probes/ks_probe.py (brief run 28) and extended by the worker with column SSL / guard nSS.
# §34.3z³²⁶ (worker): columns VPK, SKU2, SKUL2, SKC2 -- second, independent (down-set) encoding of brief run 31's
#   V0P / SKU / SKUL / SKC (brief326/brief.md), written from the statements, not from brief326/probes/kfl_probe.py.
#   World of all four: W+ (guard X), NoFix, NoStar (guards nS, sS), ColourGain + Tb at colour rows (W).
#   VPK   some K-edge bad pair (c' <= lambda(c) or c <= lambda(c'))                     (hypothesis models)
#   SKU2  some nonempty forward-closed colour set S such that every frontier PJ (UHB frontier: landings + low meets with
#         both index parents high) of every K-edge bad pair inside S satisfies D_p     (SAT = SinkKUHB fails)
#   SKUL2 SKU2 + D_p at lambda(z) whenever z is such a frontier PJ and lambda(z) is a PJ (SAT = SKUL fails; lead)
#   SKC2  some such S with D_p at the join (height 2, in Z) of every K-edge bad pair inside S   (SAT = SKC fails; mutant)
#   TCF2  W0 (every Z row lands, Tb at every Z row), NoFix dropped, run with flag cyc2: the selected 2-cycle
#         (lambda(c) = c', lambda(c') = c, atoms) has NO interior frontier corner z (z = u_j ^ v_k low, z != bot, j, k >= 1,
#         u_j, v_k high, both index parents high) that is a Cert1 row (z in Z, lambda(z) not in Z, phi(lambda(z)) <= z)
#         (SAT = TwoCycleFC fails; brief run 31 programme B)
#   TCJ2  the same with "the join c v c' is not a Cert1 row" (a high join counts as not Cert1)   (mutant)
# §34.3z³²⁷ (worker): the 2-cycle base of SKUL, run with flag cyc2 (S = the selected 2-cycles; a 2-cycle {c, d} of atom
#   landings is forward-closed and its only K-edge bad pair is (c, d) itself).  SAT = the base fails: every frontier PJ z of
#   the 2-cycle satisfies D_p, and so does lambda(z) whenever it is a PJ.
#   TCB   world of SKUL2 (W+, NoFix, NoStar)            TCB0  without the landing step (SKU base; mutant)
#   TCV   hypothesis models: world of TCB + some 2-cycle (flag cyc2)
#   TCBn  NoFix dropped    TCBs  NoStar dropped    TCBw  W+ dropped (W only)
#   TCX   §328: NoFix-free certificate form of the base, world W WITHOUT NoFix (flag cyc2): SAT = some selected 2-cycle all of
#         whose frontier PJs z satisfy D_p, have a clean landing step (lambda(z) a PJ w => lambda(w) not <= w) and are NOT
#         Cert1 rows (z in Z, lambda(z) not in Z, phi(lambda(z)) <= z)
#   TCXm  mutant: TCX without the Cert1 alternative (= TCBw with NoFix dropped)
#   SKUs / SKUw  SKUL2 with NoStar dropped / with W+ dropped (W only)
#   SKUq  SKUL with the stronger conclusion lambda(w) = w (SAT: D_p at frontier PJs z, and lambda(z) a PJ w => lambda(w) != w)
# §34.3z³²⁹ (worker): second, independent encoding of brief run 32's BC / STC (brief329/brief.md), written from the
#   statements, not from brief329/probes/ks_probe.py.  World W0 (guard w0: every Z row lands, Tb at every Z row), NoFix
#   NOT imposed; run with noCG (and noUnb / noPJ to drop the tester's standing extras).  A 2-cycle here is ANY pair of
#   atoms c < d of Z with lambda(c) = d, lambda(d) = c (no colour requirement, no flag cyc2).  B = u_{i(c)-1} ^ v_{i(d)-1}.
#   BWv   hypothesis models: some 2-cycle            BW1 / BW2  some 2-cycle in regime R1 (c v d <= B) / R2 (not)
#   BW    SAT = some 2-cycle whose B is not a Cert1 row (B = bot counts as not Cert1)         (BCert fails; lead)
#   BWa   SAT = some 2-cycle whose B is not (an atom and Cert1)                                (mutant; fails on R1)
#   STW   SAT = some nonempty set S of colours, forward-closed under K, with no mu-fixed member and no 2-cycle
#         (c, d in S, lambda(c) = d, lambda(d) = c)                                              (STC fails)
#   STWf  STW without "no mu-fixed member"                                                       (mutant)
#   STWv  hypothesis models: some nonempty forward-closed colour set with no mu-fixed member
#   STWm  SAT = some such set has a member on no 2-cycle inside it (mutant: every fix-free closed set is a union of 2-cycles)
#   BWj   SAT = some 2-cycle whose join c v d is not a Cert1 row (mutant; TCJ2 in this encoding)
# §34.3z³³⁰ (worker): BCert's hypothesis map.  Guard w0L = every Z row lands (no Tb beyond the colour rows of the base
#   world; add noTb to drop that too); w0A = Tb at the atom rows of Z.  BWlv / BWl / BWlA = BWv / BW in w0L / w0L + w0A.
#   w0B = Tb at the row B of the selected 2-cycle.  BWlB / BWlB0 = BW in w0L + w0A + w0B / w0L + w0B.
#   BWlS  BWlB with the alternative 'lambda(B) is a height-2 row of Z with lambda(lambda(B)) <= lambda(B)' (SAT: neither)
#   BWlS0 BWlS without Tb at the atom rows of Z (w0A dropped)
r"""BRIEF RUN 28 PATCH:
Build ks_probe.py from uc_probe.py @ ec35dbc (brief run 28).  Every anchor must match exactly once.
New world/columns (see the docstring block NEW in the output):
  star(m): m in Z, h(m) = 2, S(m) = {atoms q <= m : lambda(q) = m} nonempty, and every high-column phi-atom t <= m outside
           S(m) has some q in S(m) below lambda(t).   (selfStar_land / star_W0, SelfStar.lean: impossible with D_p at m)
  KS   W+, hint fails, D_p at the joins (h 2, in Z) of K-edge bad pairs (c' <= lambda(c) or c <= lambda(c')) and at every
       star landing                          (SAT = KS fails; LEAD)
  KAS  KS with the K-edge joins restricted to lambda(c) = c' (one colour lands at the other)   (mutant)
  KJS  KS with the K-edge joins restricted to lambda(c) = c' or lambda(c) = c v c'            (narrowing)
  SL   W+, hint fails, D_p at every star landing only                                          (mutant)
  STX  W+, some star landing m with D_p at m   (Lean: selfStar_land => UNSAT on every lattice; encoding self-test)
  VW   W0 + ColourGain at every row of Z, NoFix DROPPED (hypothesis models of programme C)
  HW   VW + hint fails                      (SAT = 'W0 + CG-everywhere => hint' fails; programme C)
  HWc  W0 (CG only at colour rows, as in W), NoFix dropped, hint fails   (mutant of HW)
  FH   W0 + W extras, NoFix DROPPED, some bad pair (c, c') with NO mu-fixed atom below lambda(c) or lambda(c')
       (SAT = FixHint fails; programme C')
  FHp  W0 + W extras, NoFix dropped, some bad pair (c, c') with neither c nor c' mu-fixed   (mutant of FH)
  FR   W0 + W extras, NoFix dropped, some bad pair (c, c') from which (c, c' included) NO mu-fixed atom is reachable in
       the colour digraph K   (SAT = FixReach fails; programme C'' -- repair of FixHint; mutant FH)
  KE   W+, NoFix, hint fails, NO star configuration, and NO K-edge bad pair   (SAT = KEdge fails; programme B)
  KEm  W+, NoFix, hint fails, no star configuration, some bad pair that is not a K-edge  (mutant: 'every bad pair is a K-edge')
  guard NF: NoFix is now guarded; every old column assumes it, VW/HW/HWc do not.
§34.3z³⁰⁹ (worker): second, independent encoding of brief run 25's probes (brief309/brief.md §6).
Written from the statements in the brief, not from brief309/probes/brief_probe.py or hint_probe.py.

ENCODING (order / down-set; hint_probe.py and brief_probe.py use one-hot values):
  rows x of height <= 2: b(x,y,u) <-> u <= F(x,y); {u : b(x,y,u)} is a principal ideal (contains bot, down-closed along
    covers, closed under binary joins).  Monotone: b(x,y,u) -> b(x,y',u) for y' covering y, -> b(x',y,u) for x' covering x.
  rows of height >= 3 are the constant top (WLOG: no hypothesis mentions them; top keeps monotonicity).
  descents: D(x,j,u) <-> u <= d_j(x), d_0 = top, d_{j+1} = F(x,d_j), j <= h(top); e(x,j,z) <-> d_j = z is read off D
    (z in D, no upper cover of z in D); D(x,j+1,u) <-> b(x,z,u) under e(x,j,z).
  low(x,j) <-> no height-3 element below d_j; lands(x) <-> low(x,h(top)); LD(x,u) <-> x lands and u <= lambda(x).
WORLD W (brief §1): a(bot) = bot (no y != bot with y <= phi(y)); ZT; n1; h(top) >= 3; colour = atom of Z that is a
  phi-value; colours unbounded in Z; some pair-join (height-2 element of Z above two colours); colour rows land, Tb
  (F(c,y) not <= c at every high y), ColourGain (a colour d != c below lambda(c)); pair-join rows land; NoFix (no atom q of
  Z landing at p outside Z with phi(p) = q).
  W+ adds: every row of Z lands; Tb at every row of Z other than bot and the pair-joins; ColourGain at every non-PJ row of Z.
D_p at m: m lands and lambda(m) not <= m.  bad pair: colours c != c' with no colour below both landings (hint fails there).
COLUMNS (per lattice: exists F; SAT = the column's hypotheses have a model):
  V0  W, hint fails                                           (vacuity of UC's world)
  M1  W, hint fails, D_p at every height-2 element of Z that is a colour-row landing and whose row lands (DpL, §308 form)
  M2  W, DpL, D_p at every pair-join above a colour-row atom landing (PairSelfLoc; refuted at H 8 in §308)
  UC  W, hint fails, D_p at every pair-join that is a staircase corner d_j(c) meet d_k(c'), j <= i(c), k <= i(c'),
      of SOME bad pair (c, c')                                (SAT = UC fails)
  PS  W, D_p at every pair-join                               (SAT = PairSelf fails)
  JD  W, D_p at every pair-join below the join of all colour-row landings   (SAT = JoinDp fails)
  PH  W+, hint fails                                          (SAT = hint fails in W+)
  PC  W+, hint fails, UC                                      (SAT = UC fails in W+)
  UP  per-pair UHB: D_p at the frontier pair-joins of the selected bad pair only (SAT = per-pair UHB fails)
  SB0 W, hint fails, a sink component S of the colour digraph (c -> e iff colour e <= lambda(c)) containing a bad pair
  SC  SB0 + D_p at the frontier pair-joins of every bad pair inside S   (SAT = SinkClose fails; brief run 26 lead)
  SP  per-pair SelfClose: a bad pair (c, d) with self-colour c (c <= lambda(c)); D_p only at lambda(c) and at the
      interior frontier pair-joins of (c, d)   (SAT = per-pair SelfClose fails)
  DDK DD with the (J) half restricted to K-edge bad pairs; DDL: to bad-pair joins that are a colour's landing (DJL alone)
  JK / J2 / JA  W+, hint fails, D_p at the joins (height 2, in Z) of the bad pairs joined by a K-edge / that are 2-cycles /
      whose landings are both atoms (BadJoin sub-families, §317)
  DD  W+, hint fails, D_p at every bad-pair join of height 2 in Z and at the landing of every colour in PLS configuration
      (c0 <= lambda(c0) = m in Z, h(m) = 2, c0 <= lambda(t) for every high-column phi-atom t != c0 below m)  (SAT = DD fails;
      brief run 27 lead). Mutants DJ (joins only), DPL (PLS landings only).
  SP5 star, local: SP4 with the landings restricted to the self-colours of the star (c0 and its bad self partners)
  SP4 star: interior frontier of all bad pairs containing one selected bad self-colour + landings of all bad self-colours
  SP3 per-pair interior of one selected self-containing bad pair + landings of ALL bad self-colours
  SP2 per-pair: a bad pair with a self-colour member; D_p at both landings and its interior frontier
  USL D_p only at the self-colour landings of bad colours (no interior corners)
  UBSS UBS with the interior corners restricted to bad pairs containing a self-colour
  UBS UHB with the landings restricted to self-colour landings (bad colour c with c <= lambda(c)); UBN: to the others
  SA  SB0 + D_p at the frontier pair-joins of the bad pairs inside EVERY sink, and at lambda(c) for every colour c of
      every bad-pair-free sink  (SAT = SinkAll fails; §312 repair of SinkClose)
  SC1 SB0 + D_p at the frontier pair-joins of one selected bad pair inside S (mutant: per-pair inside a sink)
  FB0 W, hint fails, a forward-closed colour set S containing a bad pair; FC = FB0 + D_p on the frontiers of the bad
      pairs inside S (FC holds => SinkClose holds); sink by pairwise reachability, not by roots and rankings
  UHH UH without the landings; UHL UH with the landings only; UHB = boundary low corners (both meet parents high) + landings; UHO boundary only
  drop flags (world weakening; checker follows): noNF noCG noTb noUnb noAbot; TbBad / CGBad = Tb / ColourGain only at colours in a bad pair; TbBadK = Tb at those and at colours below their landings;
  TbFr = Tb only at colours below a frontier corner (low corner with high meet parents, incl. the landings) of a bad pair; TbFrB adds the bad colours;
  cyc2 = some 2-cycle lambda(c) = c', lambda(c') = c of colour rows at atoms (made a selected pair, so UP applies to it);
  cyc3 = some 3-cycle c1 -> c2 -> c3 -> c1 of colour rows at atoms, with (c1, c2) selected;
  Sge4 = the set S of the sink columns has >= 4 colours;
  noSelfBad = no colour of a bad pair lies below its own landing; selfBad = some does;
  noPLS = no colour in PLS configuration (c0 <= lambda(c0) = m in Z, h(m) = 2, c0 <= lambda(t) for every high-column phi-atom t != c0 below m)
  UH  W, hint fails, D_p at every pair-join that is d_j(c) meet d_k(c') with j < i(c), k < i(c') (both high) for a bad
      pair, or is the landing of a colour in a bad pair      (SAT = UH fails; UH is a sub-family of UC, §309 anatomy)
Every definition variable that a hypothesis consumes is two-sided or forced true by its condition; every SAT model is
replayed by `check` below (plain Python on the full table F, from the definitions) and a mismatch aborts.
  python3 uc_probe.py COLS corpus... [part I P] [tag T] [maxn N] [Nge K]    COLS e.g. V0,M1,UC,PS
  python3 uc_probe.py replay FILE.json COL                  replay stored models (key 'sets', 'F') for column COL"""
import sys, itertools, json, time, collections, os
HERE = '/home/user/mordor/experiments/amalgamation'; sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'separation'))
from pysat.solvers import Cadical153, Solver
from planted_lat import lattices
import tight_probe as tp
ss = tp.ss

# ---------------------------------------------------------------- replay (definitions, no SAT)
def check(L, F, drop=frozenset()):
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Z = [y for y in range(n) if phi[y] == bot]; Zs = set(Z)
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lidx(x): return next((j for j, z in enumerate(desc(x)) if h[z] <= 2), None)
    def lam(x):
        j = lidx(x); return None if j is None else desc(x)[j]
    atoms = [x for x in range(n) if h[x] == 1]; hi = [y for y in range(n) if h[y] > 2]
    mono = all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n) for y2 in range(n) if le[y][y2])
    abot = not any(y != bot and le[y][phi[y]] for y in range(n))       # a(bot) = gfp phi = bot
    cols = [c for c in atoms if c in Zs and any(phi[w] == c for w in range(n))]
    PJ = [m for m in Z if h[m] == 2 and sum(le[c][m] for c in cols) >= 2]
    def tb(x): return all(not le[F[x][y]][x] for y in hi)
    def cg(x): return lam(x) is not None and any(le[d][lam(x)] and not le[d][x] for d in cols)
    def dp(m): return lam(m) is not None and not le[lam(m)][m]
    _land = all(lam(c) is not None for c in cols)
    cyc2 = [(c, d) for c, d in itertools.combinations(cols, 2) if _land and lam(c) == d and lam(d) == c]
    cyc3 = [tuple(sorted((a, lam(a)))) for a in cols if _land and h[lam(a)] == 1 and lam(a) in cols and h[lam(lam(a))] == 1
            and lam(lam(a)) in cols and lam(lam(lam(a))) == a and len({a, lam(a), lam(lam(a))}) == 3]
    _K = {c: {d for d in cols if le[d][lam(c)]} for c in cols} if _land else {}
    badc = {x for c, c2 in itertools.combinations(cols, 2) if _land and not (_K[c] & _K[c2]) for x in (c, c2)}
    frall = set()
    if _land:
        for c, c2 in itertools.combinations(cols, 2):
            if _K[c] & _K[c2]: continue
            u = desc(c)[:lidx(c) + 1]; v_ = desc(c2)[:lidx(c2) + 1]
            for j in range(len(u)):
                for k in range(len(v_)):
                    z = L.meet[u[j]][v_[k]]
                    if h[z] <= 2 and (j == 0 or h[L.meet[u[j - 1]][v_[k]]] > 2) and (k == 0 or h[L.meet[u[j]][v_[k - 1]]] > 2): frall.add(z)
    belowfr = {t for t in cols if any(le[t][z] for z in frall)}
    if 'TbFr' in drop: tbset = belowfr | (badc if 'TbFrB' in drop else set())
    elif 'TbBadK' in drop: tbset = badc | {d for x in badc for d in _K[x]}
    elif 'TbBad' in drop: tbset = badc
    else: tbset = set(cols)
    cgset = badc if 'CGBad' in drop else set(cols)
    selfbadc = {x for c, c2 in itertools.combinations(cols, 2) if _land and not (_K[c] & _K[c2]) for x in (c, c2) if le[x][lam(x)]}
    plsconf = [c0 for c0 in cols if _land and lam(c0) in Zs and h[lam(c0)] == 2 and le[c0][lam(c0)]
               and all(lam(t) is not None and le[c0][lam(t)] for t in atoms if t != c0 and le[t][lam(c0)] and any(phi[X_] == t for X_ in hi))]
    W = (('noPLS' not in drop or not plsconf) and ('noSelfBad' not in drop or not selfbadc) and ('selfBad' not in drop or bool(selfbadc)) and (cyc2 or 'cyc2' not in drop) and (cyc3 or 'cyc3' not in drop) and mono and (abot or 'noAbot' in drop) and h[top] >= 3 and all(h[z] <= 2 for z in Z) and any(h[z] == 2 for z in Z)
         and ('noUnb' in drop or not any(all(le[c][z] for c in cols) for z in Z)) and (len(PJ) > 0 or 'noPJ' in drop)
         and all(lam(c) is not None and ('noTb' in drop or c not in tbset or tb(c)) and ('noCG' in drop or c not in cgset or cg(c)) for c in cols)
         and all(lam(m) is not None for m in PJ)
         )
    _nofix = not any(h[q] == 1 and lam(q) is not None and lam(q) not in Zs and phi[lam(q)] == q for q in Z)
    Wbase = W; W = Wbase and ('noNF' in drop or _nofix)
    _hcs0 = {t for t in atoms if any(phi[X_] == t for X_ in hi)}
    def _star0(m):
        if not (m in Zs and h[m] == 2): return False
        S_ = [q for q in atoms if le[q][m] and lam(q) == m]
        return bool(S_) and all(lam(t) is not None and any(le[q][lam(t)] for q in S_) for t in _hcs0 if le[t][m] and t not in S_)
    if 'noStar' in drop: W = W and not any(_star0(m) for m in Z); Wbase = Wbase and not any(_star0(m) for m in Z)
    Wp = W and all(lam(x) is not None for x in Z) and all(tb(x) for x in Z if x != bot and x not in PJ) \
        and all(cg(x) for x in Z if x not in PJ)
    if not all(lam(c) is not None for c in cols):
        return {c: False for c in COLS_ALL}, dict(note='a colour row does not land', N=None, hd=None, Cm=0, viol=[], violIn={})
    K = {c: {d for d in cols if le[d][lam(c)]} for c in cols}
    bad = [(c, c2) for c, c2 in itertools.combinations(cols, 2) if not (K[c] & K[c2])]
    corners = set()
    for c, c2 in bad:
        u = desc(c)[:lidx(c) + 1]; v = desc(c2)[:lidx(c2) + 1]
        corners |= {L.meet[a][b] for a in u for b in v}
    hcorners = set(); hh = set(); bl = set(); bnd = set(); perfr = []; perfrd = {}; blS = set(); blN = set(); bndS = set(); perint = {}
    for c, c2 in bad:
        u = desc(c)[:lidx(c)]; v_ = desc(c2)[:lidx(c2)]
        hh |= {L.meet[a][b] for a in u for b in v_}; bl |= {lam(c), lam(c2)}
        for x_ in (c, c2): (blS if le[x_][lam(x_)] else blN).add(lam(x_))
        selfpair = le[c][lam(c)] or le[c2][lam(c2)]
        fr_ = {lam(c), lam(c2)}; perint[c, c2] = set()
        for j in range(1, len(u)):
            for k in range(1, len(v_)):
                if h[L.meet[u[j - 1]][v_[k]]] > 2 and h[L.meet[u[j]][v_[k - 1]]] > 2:
                    bnd.add(L.meet[u[j]][v_[k]]); fr_.add(L.meet[u[j]][v_[k]]); perint[c, c2].add(L.meet[u[j]][v_[k]])
                    if selfpair: bndS.add(L.meet[u[j]][v_[k]])
        perfr.append(fr_); perfrd[c, c2] = fr_
    hcorners = hh | bl
    Kg = {c: {e for e in cols if le[e][lam(c)]} for c in cols}
    def clos(X):
        X = set(X); ch = True
        while ch:
            ch = False
            for c in list(X):
                if not Kg[c] <= X: X |= Kg[c]; ch = True
        return X
    badset = set(bad)
    sinks = {frozenset(clos({c})) for c in cols if all(c in clos({e}) for e in clos({c}))}
    def inside(S): return [P for P in bad if P[0] in S and P[1] in S]
    def cleanS(S): return all(dp(m) for P in inside(S) for m in perfrd[P] if m in PJ)
    sinksB = [S for S in sinks if inside(S) and ('Sge4' not in drop or len(S) >= 4)]
    SAok = all(cleanS(S) for S in sinks) and all(dp(lam(c)) for S in sinks if not inside(S) for c in S if lam(c) in PJ)
    colland = {lam(c) for c in cols}
    atomland = {t for t in colland if h[t] == 1}
    J = bot
    for t in colland: J = L.join[J][t]
    DpL = all(lam(m) is None or dp(m) for m in colland if m in Zs and h[m] == 2)   # §308 form: free if row m does not land
    DpUp = all(dp(m) for m in PJ if any(le[t][m] for t in atomland))
    st = dict(W=W, Wp=Wp, hintfail=bool(bad), DpL=DpL, DpUp=DpUp, PS=all(dp(m) for m in PJ),
              UC=all(dp(m) for m in PJ if m in corners), UH=all(dp(m) for m in PJ if m in hcorners), UHH=all(dp(m) for m in PJ if m in hh), UHL=all(dp(m) for m in PJ if m in bl),
              UHB=all(dp(m) for m in PJ if m in bnd | bl), UP=any(all(dp(m) for m in PJ if m in frp) for P, frp in perfrd.items() if ('cyc2' not in drop or P in cyc2) and ('cyc3' not in drop or P in cyc3)), UHO=all(dp(m) for m in PJ if m in bnd), UBS=all(dp(m) for m in PJ if m in bnd | blS), UBSS=all(dp(m) for m in PJ if m in bndS | blS), SP=any(all(dp(m) for m in PJ if m in perint[P] | {lam(x_)}) for P in perfrd for x_ in P if le[x_][lam(x_)]),
              DJok=all(dp(L.join[c][c2]) for c, c2 in bad if h[L.join[c][c2]] == 2 and L.join[c][c2] in Zs),
              JKok=all(dp(L.join[c][c2]) for c, c2 in bad if h[L.join[c][c2]] == 2 and L.join[c][c2] in Zs and (le[c2][lam(c)] or le[c][lam(c2)])),
              JLok=all(dp(L.join[c][c2]) for c, c2 in bad if h[L.join[c][c2]] == 2 and L.join[c][c2] in Zs and any(lam(x) == L.join[c][c2] for x in cols)),
              J2ok=all(dp(L.join[c][c2]) for c, c2 in bad if h[L.join[c][c2]] == 2 and L.join[c][c2] in Zs and lam(c) == c2 and lam(c2) == c),
              JAok=all(dp(L.join[c][c2]) for c, c2 in bad if h[L.join[c][c2]] == 2 and L.join[c][c2] in Zs and h[lam(c)] == 1 and h[lam(c2)] == 1),
              DPok=all(dp(lam(c0)) for c0 in cols if lam(c0) in Zs and h[lam(c0)] == 2 and le[c0][lam(c0)]
                       and all(lam(t) is not None and le[c0][lam(t)] for t in atoms if t != c0 and le[t][lam(c0)] and any(phi[X_] == t for X_ in hi))),
              SP5=any(all(dp(m) for m in PJ if m in set().union(*[perint[P] for P in perfrd if x_ in P]) | {lam(y) for P in perfrd if x_ in P for y in P if le[y][lam(y)]}) for x_ in cols if le[x_][lam(x_)] and any(x_ in P for P in perfrd)),
              SP4=any(all(dp(m) for m in PJ if m in set().union(*[perint[P] for P in perfrd if x_ in P]) | blS) for x_ in cols if le[x_][lam(x_)] and any(x_ in P for P in perfrd)),
              SP3=any(all(dp(m) for m in PJ if m in perint[P] | {lam(x_)} | blS) for P in perfrd for x_ in P if le[x_][lam(x_)]),
              SP2=any(all(dp(m) for m in PJ if m in perfrd[P]) for P in perfrd if any(le[x_][lam(x_)] for x_ in P)), USL=all(dp(m) for m in PJ if m in blS), UBN=all(dp(m) for m in PJ if m in bnd | blN), SB0=bool(sinksB), FB0=bool(bad),
              SC=any(cleanS(S) for S in sinksB), SC1=any(all(dp(m) for m in perfrd[P] if m in PJ) for S in sinksB for P in inside(S)),
              FC=any(cleanS(clos(set(P))) for P in bad), SA=bool(sinksB) and SAok, JD=all(dp(m) for m in PJ if le[m][J]))
    col = dict(V0=W and st['hintfail'], M1=W and st['hintfail'] and DpL, M2=W and DpL and DpUp,
               UC=W and st['hintfail'] and st['UC'], PS=W and st['PS'], JD=W and st['JD'],
               PH=Wp and st['hintfail'], PC=Wp and st['hintfail'] and st['UC'], UH=W and st['hintfail'] and st['UH'],
               **{k: W and st['hintfail'] and st[k] for k in ('UHH', 'UHL', 'UHB', 'UHO', 'UP', 'SB0', 'SC', 'SC1', 'FB0', 'FC', 'SA', 'UBS', 'UBN', 'UBSS', 'USL', 'SP', 'SP2', 'SP3', 'SP4', 'SP5')},
               DD=Wp and st['hintfail'] and st['DJok'] and st['DPok'], DJ=Wp and st['hintfail'] and st['DJok'], DPL=Wp and st['hintfail'] and st['DPok'],
               JK=Wp and st['hintfail'] and st['JKok'], DDK=Wp and st['hintfail'] and st['JKok'] and st['DPok'], DDL=Wp and st['hintfail'] and st['JLok'] and st['DPok'], DJL=Wp and st['hintfail'] and st['JLok'], J2=Wp and st['hintfail'] and st['J2ok'], JA=Wp and st['hintfail'] and st['JAok'])
    hcs = {t for t in atoms if any(phi[X_] == t for X_ in hi)}
    def star(m):
        if not (m in Zs and h[m] == 2): return False
        S_ = [q for q in atoms if le[q][m] and lam(q) == m]
        return bool(S_) and all(lam(t) is not None and any(le[q][lam(t)] for q in S_) for t in hcs if le[t][m] and t not in S_)
    stars = [m for m in Z if star(m)]
    STok = all(dp(m) for m in stars)
    JKok2 = all(dp(L.join[c][c2]) for c, c2 in bad if h[L.join[c][c2]] == 2 and L.join[c][c2] in Zs and (le[c2][lam(c)] or le[c][lam(c2)]))
    JKaok = all(dp(L.join[c][c2]) for c, c2 in bad if h[L.join[c][c2]] == 2 and L.join[c][c2] in Zs and (lam(c) == c2 or lam(c2) == c))
    JKjok = all(dp(L.join[c][c2]) for c, c2 in bad if h[L.join[c][c2]] == 2 and L.join[c][c2] in Zs and (lam(c) == c2 or lam(c2) == c or lam(c) == L.join[c][c2] or lam(c2) == L.join[c][c2]))
    W0all = Wbase and all(lam(x) is not None for x in Z) and all(tb(x) for x in Z if x != bot)
    CGall = all(cg(x) for x in Z)
    col.update(KS=Wp and st['hintfail'] and JKok2 and STok, KAS=Wp and st['hintfail'] and JKaok and STok,
               KJS=Wp and st['hintfail'] and JKjok and STok, SL=Wp and st['hintfail'] and STok,
               STX=Wp and any(dp(m) for m in stars), VW=W0all and CGall, HW=W0all and CGall and st['hintfail'],
               HWc=W0all and st['hintfail'])
    _fixed = [q for q in Z if h[q] == 1 and lam(q) is not None and lam(q) not in Zs and phi[lam(q)] == q]
    _Kc = {c: {d for d in cols if le[d][lam(c)]} for c in cols}
    _ke = [(c, c2) for c, c2 in bad if c2 in _Kc[c] or c in _Kc[c2]]
    col.update(SSL=W and st['hintfail'] and not _ke and not any(lam(c_) in stars for c_ in cols if le[c_][lam(c_)]),
               SSL0=W and not _ke and not any(lam(c_) in stars for c_ in cols if le[c_][lam(c_)]) and any(le[c_][lam(c_)] and lam(c_) in Zs and h[lam(c_)] == 2 for c_ in cols),
               KE=Wp and st['hintfail'] and not stars and not _ke, KEm=Wp and st['hintfail'] and not stars and len(_ke) < len(bad))
    def _clos(X):
        X = set(X); ch = True
        while ch:
            ch = False
            for c_ in list(X):
                if not _Kc[c_] <= X: X |= _Kc[c_]; ch = True
        return X
    col.update(FH=W0all and any(not any(le[q][lam(c)] or le[q][lam(c2)] for q in _fixed) for c, c2 in bad),
               FHp=W0all and any(c not in _fixed and c2 not in _fixed for c, c2 in bad))
    col.update(FR=W0all and any(not any(q in _clos({c, c2}) for q in _fixed) for c, c2 in bad))
    # §326 (from the statements): S ranges over closures of single colours (every nonempty closed set contains one, and a
    # closed subset of a clean S is clean)
    _W326 = Wp and not stars
    _cl326 = [frozenset(_clos({c_})) for c_ in cols]
    def _ins(S_): return [P for P in _ke if P[0] in S_ and P[1] in S_]
    def _fr(P): return [m for m in perfrd[P] if m in PJ]
    def _jn(P): z_ = L.join[P[0]][P[1]]; return (not (h[z_] == 2 and z_ in Zs)) or dp(z_)
    col.update(VPK=_W326 and bool(_ke),
               SKU2=_W326 and any(all(dp(m) for P in _ins(S_) for m in _fr(P)) for S_ in _cl326),
               SKUL2=_W326 and any(all(dp(m) and (lam(m) not in PJ or dp(lam(m))) for P in _ins(S_) for m in _fr(P)) for S_ in _cl326),
               SKC2=_W326 and any(all(_jn(P) for P in _ins(S_)) for S_ in _cl326))
    def _cert1(z): return z in Zs and z != bot and lam(z) is not None and lam(z) not in Zs and le[phi[lam(z)]][z]
    def _inner(c_, d_):
        u_, w_ = desc(c_), desc(d_); I_, J_ = lidx(c_), lidx(d_); out = set()
        for j in range(1, I_):
            for k in range(1, J_):
                z_ = L.meet[u_[j]][w_[k]]
                if z_ != bot and h[z_] <= 2 and h[L.meet[u_[j - 1]][w_[k]]] > 2 and h[L.meet[u_[j]][w_[k - 1]]] > 2: out.add(z_)
        return out
    _cy2 = [(c_, d_) for c_, d_ in itertools.combinations(cols, 2) if lam(c_) == d_ and lam(d_) == c_]
    _wpx = all(lam(x) is not None for x in Z) and all(tb(x) for x in Z if x != bot and x not in PJ) and all(cg(x) for x in Z if x not in PJ)
    def _clean(P, step=True, eq=False):
        for m in perfrd[P]:
            if m not in PJ: continue
            if not dp(m): return False
            if step and lam(m) in PJ and not dp(lam(m)): return False
            if eq and lam(m) in PJ and lam(lam(m)) == lam(m): return False
        return True
    _cyc = [P for P in bad if lam(P[0]) == P[1] and lam(P[1]) == P[0]]
    def _c1(z_): return z_ in Zs and lam(z_) is not None and lam(z_) not in Zs and le[phi[lam(z_)]][z_]
    col.update(TCX=Wbase and any(_clean(P) and not any(_c1(m) for m in perfrd[P] if m in PJ) for P in _cyc),
               TCXm=Wbase and any(_clean(P) for P in _cyc))
    _skl = any(all(_clean(P) for P in _ins(S_)) for S_ in _cl326)
    col.update(SKUs=W and _wpx and _skl, SKUw=W and not stars and _skl)
    col.update(TCV=W and _wpx and not stars and bool(_cyc), TCB=W and _wpx and not stars and any(_clean(P) for P in _cyc),
               TCB0=W and _wpx and not stars and any(_clean(P, False) for P in _cyc),
               TCBn=Wbase and _wpx and not stars and any(_clean(P) for P in _cyc),
               TCBs=W and _wpx and any(_clean(P) for P in _cyc),
               TCBw=W and not stars and any(_clean(P) for P in _cyc),
               SKUq=_W326 and any(all(_clean(P, False, True) for P in _ins(S_)) for S_ in _cl326))
    col.update(TCF2=W0all and any(not any(_cert1(z_) for z_ in _inner(c_, d_)) for c_, d_ in _cy2),
               TCJ2=W0all and any(not _cert1(L.join[c_][d_]) for c_, d_ in _cy2))
    # §329 (worker, from the statements)
    def _c1w(z_): return z_ in Zs and z_ != bot and lam(z_) is not None and lam(z_) not in Zs and le[phi[lam(z_)]][z_]
    _cyw = [(c_, d_) for c_, d_ in itertools.combinations([a_ for a_ in atoms if a_ in Zs], 2) if lam(c_) == d_ and lam(d_) == c_]
    def _Bw(c_, d_): return L.meet[desc(c_)[lidx(c_) - 1]][desc(d_)[lidx(d_) - 1]]
    _W0L = Wbase and all(lam(x) is not None for x in Z); _W0A = _W0L and all(tb(x) for x in Z if h[x] == 1)
    col.update(BWlv=_W0L and bool(_cyw), BWl=_W0L and any(not _c1w(_Bw(c_, d_)) for c_, d_ in _cyw),
               BWlA=_W0A and any(not _c1w(_Bw(c_, d_)) for c_, d_ in _cyw),
               BWlB=_W0A and any(tb(_Bw(c_, d_)) and not _c1w(_Bw(c_, d_)) for c_, d_ in _cyw),
               BWlS=_W0A and any(tb(_Bw(c_, d_)) and not _c1w(_Bw(c_, d_)) and not (lam(_Bw(c_, d_)) in Zs and h[lam(_Bw(c_, d_))] == 2 and not dp(lam(_Bw(c_, d_)))) for c_, d_ in _cyw),
               BWlS0=_W0L and any(tb(_Bw(c_, d_)) and not _c1w(_Bw(c_, d_)) and not (lam(_Bw(c_, d_)) in Zs and h[lam(_Bw(c_, d_))] == 2 and not dp(lam(_Bw(c_, d_)))) for c_, d_ in _cyw),
               BWlB0=_W0L and any(tb(_Bw(c_, d_)) and not _c1w(_Bw(c_, d_)) for c_, d_ in _cyw))
    col.update(BWv=W0all and bool(_cyw), BW1=W0all and any(le[L.join[c_][d_]][_Bw(c_, d_)] for c_, d_ in _cyw),
               BW2=W0all and any(not le[L.join[c_][d_]][_Bw(c_, d_)] for c_, d_ in _cyw),
               BW=W0all and any(not _c1w(_Bw(c_, d_)) for c_, d_ in _cyw),
               BWa=W0all and any(not (h[_Bw(c_, d_)] == 1 and _c1w(_Bw(c_, d_))) for c_, d_ in _cyw),
               BWj=W0all and any(not _c1w(L.join[c_][d_]) for c_, d_ in _cyw))
    _fxw = {q for q in atoms if q in Zs and lam(q) is not None and lam(q) not in Zs and phi[lam(q)] == q}
    def _clw(c_):
        S_ = {c_}; fr_ = [c_]
        while fr_:
            x_ = fr_.pop()
            for e_ in cols:
                if e_ not in S_ and lam(x_) is not None and le[e_][lam(x_)]: S_.add(e_); fr_.append(e_)
        return S_
    def _stw(S_, fix=True, cyc=True):
        return (not fix or not (S_ & _fxw)) and (not cyc or not any(c_ in S_ and d_ in S_ for c_, d_ in _cyw))
    col.update(STW=W0all and any(_stw(_clw(c_)) for c_ in cols), STWf=W0all and any(_stw(_clw(c_), False) for c_ in cols),
               STWv=W0all and any(_stw(_clw(c_), True, False) for c_ in cols),
               STWm=W0all and any(_stw(_clw(c_), True, False) and not any((c_, x_) in _cyw or (x_, c_) in _cyw for x_ in _clw(c_)) for c_ in cols))
    # §332 (worker, from the statements): AllAtomSink, NoLineSink, AtomDown, NoAtomCycle>=3
    def _snk(c_):                                                # cl(c) fix-free and strongly connected (c reachable back)
        S_ = _clw(c_); return not (S_ & _fxw) and all(c_ in _clw(e_) for e_ in S_)
    def _ff(c_): return not (_clw(c_) & _fxw)
    def _h2(c_): return lam(c_) is not None and h[lam(c_)] == 2
    def _h1(c_): return lam(c_) is not None and h[lam(c_)] == 1
    _W0N = _W0A and all(dp(m_) for m_ in Z if h[m_] == 2)          # no line of Z self-lands
    _AAS = any(_h2(c_) and _snk(c_) for c_ in cols); _AAm = any(_h2(c_) and _ff(c_) for c_ in cols)
    _NLf = any(all(_h2(e_) for e_ in _clw(c_)) for c_ in cols)
    _NLS = any(_snk(c_) and all(_h2(e_) for e_ in _clw(c_)) for c_ in cols); _NLm = any(_ff(c_) and all(_h2(e_) for e_ in _clw(c_)) for c_ in cols)
    _ADN = any(_ff(c_) and _h1(c_) and lam(c_) in atoms and lam(lam(c_)) is not None and h[lam(lam(c_))] == 2 for c_ in cols)
    _ADM = any(_ff(c_) and _h2(c_) and any(le[e_][lam(c_)] and _h1(e_) for e_ in cols) for c_ in cols)
    def _ret(e_):                                                # first return time of e under lambda through atoms of Z
        x_ = e_
        for k_ in range(1, n + 1):
            x_ = lam(x_) if x_ in Zs else None
            if x_ is None or h[x_] != 1: return None
            if x_ == e_: return k_
        return None
    _NAC = any((_ret(e_) or 0) >= 3 for e_ in atoms if e_ in Zs)
    # §333 (worker): SC_min = every fix-free sink S has the meet of its last highs a Cert1 row; SCf = same over closed sets
    def _mS(S_):
        z_ = top
        for c_ in S_: z_ = L.meet[z_][desc(c_)[lidx(c_) - 1]]
        return z_
    _sinks = {frozenset(_clw(c_)) for c_ in cols if _snk(c_)}
    _SCM = any(not _c1w(_mS(S_)) for S_ in _sinks)
    _ccl = []
    if W0all and len(cols) <= 14:
        for r_ in range(1, len(cols) + 1):
            for T_ in itertools.combinations(cols, r_):
                T_ = set(T_)
                if not (T_ & _fxw) and all(_clw(c_) <= T_ for c_ in T_): _ccl.append(T_)
    _SCF = any(not _c1w(_mS(S_)) for S_ in _ccl)
    def _pc(S_, kedge=False):                                    # every (K-edge) pair of S has a non-Cert1 last-high meet
        return all(_c1w(L.meet[desc(a_)[lidx(a_) - 1]][desc(b_)[lidx(b_) - 1]]) is False
                   for a_, b_ in itertools.combinations(sorted(S_), 2) if not kedge or le[a_][lam(b_)] or le[b_][lam(a_)])
    col.update(SCM=W0all and _SCM, SCf=W0all and _SCF, PCM=W0all and any(_pc(S_) for S_ in _sinks),
               PCf=W0all and any(_pc(S_) for S_ in _ccl), PKM=W0all and any(_pc(S_, True) for S_ in _sinks), KE2=W0all and any(_pc(S_, True) for S_ in _sinks),
               UFX=W0all and any(all(not any(le[q_][desc(c_)[lidx(c_) - 1]] for q_ in _fxw) for c_ in S_) for S_ in _sinks),
               UFXm=W0all and any(not any(le[q_][desc(c_)[lidx(c_) - 1]] for q_ in _fxw) for S_ in _sinks for c_ in S_),
               PKE=W0all and any(_c1w(L.meet[desc(a_)[lidx(a_) - 1]][desc(b_)[lidx(b_) - 1]]) is False for S_ in _sinks for a_ in S_ for b_ in S_ if a_ != b_ and le[b_][lam(a_)]))
    col.update(AAS=W0all and _AAS, AAm=W0all and _AAm, AASl=_W0L and _AAS, AASA=_W0A and _AAS,
               NLS=W0all and _NLS, NLSm=W0all and _NLm, NLSf=W0all and _NLf, NLSA=_W0A and _NLm, ADNA=_W0A and _ADN,
               AASN=_W0N and _AAS, NLSN=_W0N and _NLm, ADNN=_W0N and _ADN, ADN=W0all and _ADN, ADM=W0all and _ADM, NAC=W0all and _NAC)

    # ---- brief 34: ReflectPhi (RFX*) and ReducePhi (RDX*) -----------------------------------
    def _rmeet(a_, b_): return L.meet[a_][b_]
    def _rland(q_, w_):                                          # lambda of row q in F_w = F meet w on [bot, w]
        z_ = w_; seen = []
        while z_ not in seen:
            if h[z_] <= 2: return z_
            seen.append(z_); z_ = _rmeet(F[q_][z_], w_)
        return None
    def _muF(q_): return lam(q_) is not None and lam(q_) not in Zs and phi[lam(q_)] == q_
    def _rf(needP, needT):                                       # some (w, q): q mu-fixed in F_w, not mu-fixed in F
        for w_ in hi:
            if w_ == top or (needP and not le[phi[top]][w_]): continue
            for q_ in atoms:
                if q_ not in Zs or not le[q_][w_] or _muF(q_): continue
                if needT and not all(not le[_rmeet(F[q_][y_], w_)][q_] for y_ in hi if le[y_][w_]): continue
                p_ = _rland(q_, w_)
                if p_ is not None and _rmeet(phi[p_], w_) == q_: return True
        return False
    def _cut(w_, atomcut):                                       # phi(top) <= w and Tb_w at every row x of Z, bot < x <= w
        if not le[phi[top]][w_]: return False
        if atomcut and not all(le[F[q_][top]][w_] for q_ in Z if h[q_] == 1 and le[q_][w_]): return False
        return all(not le[_rmeet(F[x_][y_], w_)][x_] for x_ in Z if x_ != bot and le[x_][w_] for y_ in hi if le[y_][w_])
    _tbd = desc(bot); _nzb = [t_ for t_ in _tbd if t_ != bot]; _Nb = _tbd.index(_nzb[-1]) if _nzb else 0
    _nonbase = (_Nb >= 2 and len(cols) >= 3 and bool(bad) and bool(PJ)
                and not any(all(le[c_][x_] for c_ in cols) for x_ in Z))       # not N1, C>=3, hint fails, not Thin, not Bounded
    _his = [w_ for w_ in hi if w_ != top]
    col.update(RFX=W0all and _rf(True, True), RFXn=W0all and _rf(True, False), RFnP=W0all and _rf(False, True),
               RDX=W0all and _nonbase and bool(_his) and not any(_cut(w_, False) for w_ in _his),
               RDXa=W0all and _nonbase and bool(_his) and not any(_cut(w_, True) for w_ in _his))
    def _cutA(w_):                                               # atom cut: phi(top) <= w and Tb_w at every ATOM row of Z below w
        return le[phi[top]][w_] and all(not le[_rmeet(F[x_][y_], w_)][x_] for x_ in Z if h[x_] == 1 and le[x_][w_] for y_ in hi if le[y_][w_])
    col.update(NFN=_W0N and _nofix, NFA=_W0A and _nofix,
               RDA=_W0N and _nonbase and bool(_his) and not any(_cutA(w_) for w_ in _his),
               RDXN=_W0N and _nonbase and bool(_his) and not any(_cut(w_, False) for w_ in _his))
    def _cutF(w_):                                               # FixCut (atom part): every atom-row Tb_w violator is mu-fixed
        return le[phi[top]][w_] and all(x_ in _fxw or not le[_rmeet(F[x_][y_], w_)][x_] for x_ in Z if h[x_] == 1 and le[x_][w_] for y_ in hi if le[y_][w_])
    col.update(FXA=_W0N and _nonbase and bool(_his) and not any(_cutF(w_) for w_ in _his))
    def _FT(c_, y_):                                             # brief 35: top normal form row of atom c of Z
        ls_ = [m_ for m_ in Z if h[m_] == 2 and le[c_][m_]]
        if not ls_: return F[c_][y_]
        r_ = top
        for m_ in ls_: r_ = L.meet[r_][F[m_][y_]]
        return r_
    def _cutT(w_):                                               # atom cut of F^T: phi(top) <= w, Tb_w for F^T at atoms of Z below w
        return le[phi[top]][w_] and all(not le[_rmeet(_FT(x_, y_), w_)][x_] for x_ in Z if h[x_] == 1 and le[x_][w_] for y_ in hi if le[y_][w_])
    _hasc = any(le[phi[top]][w_] for w_ in _his)
    def _env(x_, y_):                                            # sInf succSet F x y
        d_ = desc(x_); r_ = top
        for t_ in d_:
            if le[y_][t_]: r_ = L.meet[r_][F[x_][t_]]
        return r_
    def _FN(c_, y_, own):
        ls_ = [m_ for m_ in Z if h[m_] == 2 and le[c_][m_]]
        if not ls_: return _env(c_, y_) if own else F[c_][y_]
        r_ = top
        for m_ in ls_: r_ = L.meet[r_][_env(m_, y_)]
        return r_
    def _cutN(w_, own):
        return le[phi[top]][w_] and all(not le[_rmeet(_FN(x_, y_, own), w_)][x_] for x_ in Z if h[x_] == 1 and le[x_][w_] for y_ in hi if le[y_][w_])
    _nslA = all(dp(m_) for m_ in Z if h[m_] == 2)
    col.update(RN5=W0all and _nslA and _nonbase and _hasc and not any(_cutN(w_, False) for w_ in _his),
               RN4=W0all and _nslA and _nonbase and _hasc and not any(_cutN(w_, True) for w_ in _his),
               RN4b=W0all and _nslA and _nonbase and _hasc and not any(_cutN(w_, True) for w_ in _his),   # RN4 without the implied guards
               RTCn=W0all and _nslA and _nonbase and _hasc and not any(_cutT(w_) for w_ in _his))
    # ---- brief run 36: EnvViolFix columns (definitions, no SAT) ----
    def _evlines(c_): return [m_ for m_ in Z if h[m_] == 2 and le[c_][m_]]
    def _evviol(kind):
        out = []
        for w_ in _his:
            if not le[phi[top]][w_]: continue
            for c_ in atoms:
                if c_ not in Zs or not le[c_][w_]: continue
                for y_ in hi:
                    if not le[y_][w_]: continue
                    val = _FN(c_, y_, True) if kind == 'N' else (_FT(c_, y_) if kind == 'T' else F[c_][y_])
                    if le[_rmeet(val, w_)][c_]: out.append((w_, c_, y_))
        return out
    _vN = _evviol('N'); _vT = _evviol('T'); _vF = _evviol('F')
    def _resid(w_, c_):
        ls_ = _evlines(c_)
        return bool(ls_) and not any(lam(m_) is not None and le[_rmeet(lam(m_), w_)][c_] and lam(m_) not in ls_ for m_ in ls_)
    _maxc = [w_ for w_ in _his if not any(w2 != w_ and w2 != top and le[w_][w2] for w2 in range(n)) and le[phi[top]][w_]]
    _vNw = {w_ for w_, _, _ in _vN}
    col.update(EVv=W0all and any(len(_evlines(c_)) >= 2 for w_, c_, y_ in _vN),
               EVR=W0all and any(_resid(w_, c_) for w_, c_, y_ in _vN),
               EVF=W0all and any(not _muF(c_) for w_, c_, y_ in _vN),
               EVT=W0all and any(len(_evlines(c_)) >= 2 and not _muF(c_) for w_, c_, y_ in _vT),
               EVM=W0all and any(not _muF(c_) for w_, c_, y_ in _vF),
               EVF2=W0all and any(len(_evlines(c_)) >= 2 and _resid(w_, c_) and not _muF(c_) for w_, c_, y_ in _vN),
               MXC=W0all and _nslA and _nonbase and _hasc and all(w_ in _vNw for w_ in _maxc),
               AMX=W0all and _nslA and _nonbase and _hasc and any(w_ in _vNw for w_ in _maxc))
    col.update(RTC=W0all and _nonbase and _hasc and not any(_cutT(w_) for w_ in _his),
               RDAc=W0all and _nonbase and _hasc and not any(_cutA(w_) for w_ in _his))
    viol = [m for m in Z if h[m] == 2 and lam(m) is not None and le[lam(m)][m]]
    tb_ = desc(bot); nz = [t for t in tb_ if t != bot]; d = nz[-1] if nz else None
    info = dict(stars=stars, nofix=_nofix, st=st, cols=cols, PJ=PJ, violIn=dict(hh=[m in hh for m in viol], bl=[m in bl for m in viol], bnd=[m in bnd for m in viol]), lam={c: lam(c) for c in cols}, bad=bad, viol=viol, J=J,
                violOnCorner=[m in corners for m in viol], N=tb_.index(d) if d is not None else None,
                hd=h[d] if d is not None else None,
                Cm=max((sum(le[c][m] for c in cols) for m in PJ), default=0))
    return col, info

COLS_ALL = ('EVv', 'EVR', 'EVF', 'EVT', 'EVM', 'EVF2', 'MXC', 'AMX', 'RN5', 'RN4', 'RN4b', 'RTCn', 'RTC', 'RDAc', 'RFX', 'RFXn', 'RFnP', 'RDX', 'RDXa', 'NFN', 'NFA', 'RDA', 'RDXN', 'FXA', 'UFX', 'UFXm', 'KE2', 'PKE', 'PCM', 'PCf', 'PKM', 'SCM', 'SCf', 'AASN', 'NLSN', 'ADNN', 'NLSA', 'ADNA', 'NLSf', 'AAS', 'AAm', 'AASl', 'AASA', 'NLS', 'NLSm', 'ADN', 'ADM', 'NAC', 'BWv', 'BW1', 'BW2', 'BW', 'BWa', 'STW', 'STWf', 'STWv', 'STWm', 'BWj', 'BWlv', 'BWl', 'BWlA', 'BWlB', 'BWlB0', 'BWlS', 'BWlS0', 'TCX', 'TCXm', 'SKUs', 'SKUw', 'TCV', 'TCB', 'TCB0', 'TCBn', 'TCBs', 'TCBw', 'SKUq', 'TCF2', 'TCJ2', 'VPK', 'SKU2', 'SKUL2', 'SKC2', 'SSL0', 'SSL', 'FR', 'KE', 'KEm', 'FH', 'FHp', 'KS', 'KAS', 'KJS', 'SL', 'STX', 'VW', 'HW', 'HWc', 'V0', 'M1', 'M2', 'UC', 'PS', 'JD', 'PH', 'PC', 'UH', 'UHH', 'UHL', 'UHB', 'UHO', 'UP', 'SB0', 'SC', 'SC1', 'FB0', 'FC', 'SA', 'UBS', 'UBN', 'UBSS', 'USL', 'SP', 'SP2', 'SP3', 'SP4', 'SP5', 'DD', 'DJ', 'DPL', 'JK', 'J2', 'JA', 'DDK', 'DDL', 'DJL')
GUARDS = dict(UFX={'w0', 'stw', 'stf', 'rt', 'scn', 'scf', 'ufx'}, UFXm={'w0', 'stw', 'stf', 'rt', 'scn', 'scf', 'ufm'}, KE2={'w0', 'stw', 'stf', 'wsc', 'ke2'}, PKE={'w0', 'stw', 'stf', 'rt', 'scn', 'scf', 'pke'}, PCM={'w0', 'stw', 'stf', 'rt', 'scn', 'scf', 'pcm'}, PCf={'w0', 'stw', 'stf', 'pcm'}, PKM={'w0', 'stw', 'stf', 'rt', 'scn', 'scf', 'pkm'}, SCM={'w0', 'stw', 'stf', 'rt', 'scn', 'scf', 'scm'}, SCf={'w0', 'stw', 'stf', 'scm'},
              AAS={'w0', 'stw', 'stf', 'rt', 'aas', 'scn'}, AAm={'w0', 'stw', 'stf', 'rt', 'aas'}, AASl={'w0L', 'stw', 'stf', 'rt', 'aas', 'scn'}, AASA={'w0L', 'w0A', 'stw', 'stf', 'rt', 'aas', 'scn'},
              NLS={'w0', 'stw', 'stf', 'rt', 'nls', 'scn'}, NLSm={'w0', 'stw', 'stf', 'rt', 'nls'}, NLSf={'w0', 'stw', 'rt', 'nls'}, AASN={'w0L', 'w0A', 'nsl', 'stw', 'stf', 'rt', 'aas', 'scn'}, NLSN={'w0L', 'w0A', 'nsl', 'stw', 'stf', 'rt', 'nls'}, ADNN={'w0L', 'w0A', 'nsl', 'stw', 'stf', 'adn'}, NLSA={'w0L', 'w0A', 'stw', 'stf', 'rt', 'nls'}, ADNA={'w0L', 'w0A', 'stw', 'stf', 'adn'}, ADN={'w0', 'stw', 'stf', 'adn'}, ADM={'w0', 'stw', 'stf', 'adm'}, NAC={'w0', 'nac'},
              TCX={'sk', 'skU', 'skL', 'tcb', 'skX'}, TCXm={'sk', 'skU', 'skL', 'tcb'}, SKUs={'X', 'sk', 'skU', 'skL'}, SKUw={'nS', 'sS', 'sk', 'skU', 'skL'}, TCV={'X', 'nS', 'sS'}, TCB={'X', 'nS', 'sS', 'sk', 'skU', 'skL', 'tcb'}, TCB0={'X', 'nS', 'sS', 'sk', 'skU', 'tcb'},
              TCBn={'X', 'nS', 'sS', 'sk', 'skU', 'skL', 'tcb'}, TCBs={'X', 'sk', 'skU', 'skL', 'tcb'}, TCBw={'nS', 'sS', 'sk', 'skU', 'skL', 'tcb'},
              SKUq={'X', 'nS', 'sS', 'sk', 'skU', 'skQ'}, TCF2={'w0', 'tcf'}, BWv={'w0', 'bwv'}, BW1={'w0', 'bwv', 'bw1'}, BW2={'w0', 'bwv', 'bw2'}, BW={'w0', 'bwv', 'bw'}, BWa={'w0', 'bwv', 'bwa'}, STW={'w0', 'stw', 'stf', 'stc'}, STWf={'w0', 'stw', 'stc'}, STWv={'w0', 'stw', 'stf'}, STWm={'w0', 'stw', 'stf', 'stm'}, BWj={'w0', 'bwv', 'bwj'}, BWlv={'w0L', 'bwv'}, BWl={'w0L', 'bwv', 'bw'}, BWlA={'w0L', 'w0A', 'bwv', 'bw'}, BWlB={'w0L', 'w0A', 'w0B', 'bwv', 'bw'}, BWlB0={'w0L', 'w0B', 'bwv', 'bw'}, BWlS={'w0L', 'w0A', 'w0B', 'bwv', 'bw', 'bwS'}, BWlS0={'w0L', 'w0B', 'bwv', 'bw', 'bwS'}, TCJ2={'w0', 'tcj'}, VPK={'X', 'nS', 'sS', 'kE'}, SKU2={'X', 'nS', 'sS', 'sk', 'skU'}, SKUL2={'X', 'nS', 'sS', 'sk', 'skU', 'skL'}, SKC2={'X', 'nS', 'sS', 'sk', 'skC'}, SSL0={'nK', 'sS', 'nSS', 'nd'}, SSL={'H', 'nK', 'sS', 'nSS'}, FR={'w0', 'fr'}, KE={'H', 'X', 'nS', 'nK', 'sS'}, KEm={'H', 'X', 'nS', 'yK', 'sS'}, FH={'w0', 'fh'}, FHp={'w0', 'fhp'}, KS={'H', 'X', 'jK2', 'sS'}, KAS={'H', 'X', 'jKa', 'sS'}, KJS={'H', 'X', 'jKj', 'sS'}, SL={'H', 'X', 'sS'},
              STX={'X', 'stx'}, VW={'w0', 'cgA'}, HW={'H', 'w0', 'cgA'}, HWc={'H', 'w0'}, DDL={'H', 'X', 'jL', 'pP'}, DJL={'H', 'X', 'jL'}, DDK={'H', 'X', 'jK', 'pP'}, JK={'H', 'X', 'jK'}, J2={'H', 'X', 'j2'}, JA={'H', 'X', 'jA'}, DD={'H', 'X', 'jJ', 'pP'}, DJ={'H', 'X', 'jJ'}, DPL={'H', 'X', 'pP'}, SP5={'H', 'Ttt'}, SP4={'H', 'T'}, SP3={'H', 'D'}, SP2={'H', 'E'}, SP={'H', 'F'}, USL={'H', 'A'}, UBSS={'H', 'Z'}, UBS={'H', 'V'}, UBN={'H', 'W'}, SA={'H', 'G', 'I', 'N'}, SB0={'H', 'G', 'I'}, SC={'H', 'G', 'I', 'K'}, SC1={'H', 'G', 'I', 'M'}, FB0={'H', 'I'}, FC={'H', 'I', 'K'}, UP={'H', 'Y'}, UHH={'H', 'R'}, UHL={'H', 'S'}, UHB={'H', 'B'}, UHO={'H', 'O'}, UH={'H', 'Q'}, V0={'H'}, M1={'H', 'L'}, M2={'L', 'U'}, UC={'H', 'C'}, PS={'P'}, JD={'J'}, PH={'H', 'X'}, PC={'H', 'C', 'X'})

for _c in list(GUARDS):
    if _c not in ('UFX', 'UFXm', 'KE2', 'PKE', 'PCM', 'PCf', 'PKM', 'SCM', 'SCf', 'AASN', 'NLSN', 'ADNN', 'NLSA', 'ADNA', 'NLSf', 'AAS', 'AAm', 'AASl', 'AASA', 'NLS', 'NLSm', 'ADN', 'ADM', 'NAC', 'VW', 'HW', 'HWc', 'FH', 'FHp', 'TCF2', 'TCJ2', 'TCBn', 'TCX', 'TCXm', 'BWv', 'BW1', 'BW2', 'BW', 'BWa', 'STW', 'STWf', 'STWv', 'STWm', 'BWj', 'BWlv', 'BWl', 'BWlA', 'BWlB', 'BWlB0', 'BWlS', 'BWlS0'): GUARDS[_c] = GUARDS[_c] | {'NF'}

GUARDS.update(RFX={'w0', 'rfx', 'rfP', 'rfT'}, RFXn={'w0', 'rfx', 'rfP'}, RFnP={'w0', 'rfx', 'rfT'},
              RDX={'w0', 'H', 'rd3', 'rdn', 'rdx'}, RDXa={'w0', 'H', 'rd3', 'rdn', 'rda'},
              NFN={'w0L', 'w0A', 'nsl', 'NF'}, NFA={'w0L', 'w0A', 'NF'}, RDA={'w0L', 'w0A', 'nsl', 'H', 'rd3', 'rdn', 'rdA'},
              RDXN={'w0L', 'w0A', 'nsl', 'H', 'rd3', 'rdn', 'rdx'}, FXA={'w0L', 'w0A', 'nsl', 'H', 'rd3', 'rdn', 'rdF'})
GUARDS.update(RTC={'w0', 'H', 'rd3', 'rdn', 'rdc', 'rdT'}, RDAc={'w0', 'H', 'rd3', 'rdn', 'rdc', 'rdA'})
GUARDS.update(EVv={'w0', 'evv'}, EVR={'w0', 'evr'}, EVF={'w0', 'evf'}, EVT={'w0', 'evt'}, EVM={'w0', 'evm'}, EVF2={'w0', 'evf2'},
              MXC={'w0', 'nsl', 'H', 'rd3', 'rdn', 'rdc', 'mxc'}, AMX={'w0', 'nsl', 'H', 'rd3', 'rdn', 'rdc', 'amx'})
# redundant (implied) guards: N4 rows >= N5 rows >= F^T rows, so an atom cut of F^T is one of N5, and one of N5 is one of N4;
# hence RN4 SAT => RN5 SAT => RTCn SAT, and the implied guards rdT / rN5 are added to help the solver (semantics unchanged).
GUARDS.update(RN5={'w0', 'nsl', 'H', 'rd3', 'rdn', 'rdc', 'rN5', 'rdT'}, RN4={'w0', 'nsl', 'H', 'rd3', 'rdn', 'rdc', 'rN4', 'rN5', 'rdT'}, RN4b={'w0', 'nsl', 'H', 'rd3', 'rdn', 'rdc', 'rN4'}, RTCn={'w0', 'nsl', 'H', 'rd3', 'rdn', 'rdc', 'rdT'})

def encode(L, need, nge=None, drop=frozenset()):
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    S = Solver(name=os.environ['KS_SOLVER']) if os.environ.get('KS_SOLVER') else Cadical153(); V = {}   # brief 35: KS_SOLVER=<pysat name> picks the solver
    def v(*k):
        if k not in V: V[k] = len(V) + 1
        return V[k]
    add = S.add_clause
    low = [x for x in range(n) if h[x] <= 2]; hi = [y for y in range(n) if h[y] > 2]; h3 = [y for y in range(n) if h[y] == 3]
    atoms = [x for x in range(n) if h[x] == 1]; two = [x for x in range(n) if h[x] == 2]
    g = {k: v('guard', k) for k in 'HLUCPJXQRSBOYGIKMNVWZAFEDT'}; g['Ttt'] = v('guard', 'Ttt'); g['jJ'] = v('guard', 'jJ'); g['pP'] = v('guard', 'pP')
    for k_ in ('jK', 'j2', 'jA', 'jL', 'jK2', 'jKa', 'jKj', 'sS', 'stx', 'w0', 'cgA', 'NF', 'fh', 'fhp', 'nS', 'nK', 'yK', 'fr', 'nSS', 'nd', 'kE', 'sk', 'skU', 'skL', 'skC', 'tcf', 'tcj', 'tcb', 'skQ', 'skX', 'bwv', 'bw1', 'bw2', 'bw', 'bwa', 'stw', 'stf', 'stc', 'stm', 'bwj', 'w0L', 'w0A', 'w0B', 'bwS', 'rt', 'aas', 'scn', 'nls', 'adn', 'adm', 'nac', 'nsl', 'scf', 'scm', 'pcm', 'pkm', 'pke', 'wsc', 'ke2', 'ufx', 'ufm', 'rfx', 'rfP', 'rfT', 'rd3', 'rdn', 'rdx', 'rda', 'rdA', 'rdF', 'rdc', 'rdT', 'rN5', 'rN4', 'evv', 'evr', 'evf', 'evt', 'evm', 'evf2', 'mxc', 'amx'): g[k_] = v('guard', k_)
    T = v('true'); add([T])
    def b(x, y, u):
        if h[x] > 2: return T
        if u == bot: return T
        return v('b', x, y, u)
    for x in low:                                               # principal ideals, monotone
        for y in range(n):
            for u in range(n):
                if u == bot: continue
                for u2 in L.covers_dn[u]:
                    if u2 != bot: add([-b(x, y, u), b(x, y, u2)])
                for y2 in L.covers_up[y]: add([-b(x, y, u), b(x, y2, u)])
                for x2 in L.covers_up[x]:
                    if h[x2] <= 2: add([-b(x, y, u), b(x2, y, u)])
            for u, u2 in itertools.combinations(range(1, n), 2):
                if not le[u][u2] and not le[u2][u]: add([-b(x, y, u), -b(x, y, u2), b(x, y, L.join[u][u2])])
    def eqv(x, y, p):                                           # F(x,y) = p
        k = ('eq', x, y, p)
        if k not in V:
            e = v(*k); ups = [b(x, y, p2) for p2 in L.covers_up[p]]
            add([-e, b(x, y, p)]); [add([-e, -w]) for w in ups]; add([e, -b(x, y, p)] + ups)
        return V[k]
    def Z(y): return v('Z', y)
    for y in range(n):                                          # Z(y) <-> no atom below phi(y)
        add([v('Z', y)] + [b(bot, y, a) for a in atoms])
        for a in atoms: add([-v('Z', y), -b(bot, y, a)])
        if y != bot and 'noAbot' not in drop: add([-b(bot, y, y)])   # a(bot) = bot
        if h[y] > 2: add([-Z(y)])                               # ZT
    add([Z(y) for y in two])                                    # n1
    col = {}
    for c in atoms:                                             # colours
        col[c] = v('col', c); ws = [eqv(bot, w, c) for w in range(n)]
        add([-col[c], Z(c)]); add([-col[c]] + ws); [add([col[c], -Z(c), -w]) for w in ws]
    for z in (low if 'noUnb' not in drop else []): add([-Z(z)] + [col[c] for c in atoms if not le[c][z]])      # unbounded
    pj = {}
    for m in two:
        pj[m] = v('pj', m); ws = []
        for c, c2 in itertools.combinations([a for a in atoms if le[a][m]], 2):
            w = v('pjw', m, c, c2); ws.append(w); add([-w, col[c]]); add([-w, col[c2]]); add([pj[m], -Z(m), -col[c], -col[c2]])
        add([-pj[m], Z(m)]); add([-pj[m]] + ws)
    if 'noPJ' not in drop: add(list(pj.values()) or [-T])       # some pair-join
    NJ = h[top]
    def D(x, j, u):
        if j == 0 or u == bot: return T
        return v('D', x, j, u)
    def e(x, j, z):
        k = ('e', x, j, z)
        if k not in V:
            w = v(*k); ups = [D(x, j, z2) for z2 in L.covers_up[z]]
            add([-w, D(x, j, z)]); [add([-w, -q]) for q in ups]; add([w, -D(x, j, z)] + ups)
        return V[k]
    for x in low:
        for j in range(NJ):
            for u in range(1, n):
                for u2 in L.covers_dn[u]:
                    if u2 != bot: add([-D(x, j + 1, u), D(x, j + 1, u2)])
            for z in range(n):
                ez = e(x, j, z)
                for u in range(1, n): add([-ez, -b(x, z, u), D(x, j + 1, u)]); add([-ez, b(x, z, u), -D(x, j + 1, u)])
    def lowv(x, j):
        k = ('low', x, j)
        if k not in V:
            w = v(*k); ds = [D(x, j, u) for u in h3]; [add([-w, -q]) for q in ds]; add([w] + ds)
        return V[k]
    def lands(x): return lowv(x, NJ)
    def first(x, j):
        k = ('first', x, j)
        if k not in V:
            w = v(*k)
            if j == 0: add([-w])
            else: add([-w, lowv(x, j)]); add([-w, -lowv(x, j - 1)]); add([w, -lowv(x, j), lowv(x, j - 1)])
        return V[k]
    def LD(x, u):                                               # x lands and u <= lambda(x)
        k = ('LD', x, u)
        if k not in V:
            w = v(*k); add([-w, lands(x)])
            for j in range(1, NJ + 1):
                f = first(x, j); add([-f, -D(x, j, u), w]); add([-f, D(x, j, u), -w])
        return V[k]
    def lam(x, p):                                              # lambda(x) = p
        k = ('lam', x, p)
        if k not in V:
            w = v(*k); ups = [LD(x, p2) for p2 in L.covers_up[p]]
            add([-w, LD(x, p)]); [add([-w, -q]) for q in ups]; add([w, -LD(x, p)] + ups)
        return V[k]
    def pre(x, j): return T if j == 0 else -lowv(x, j - 1)     # j <= i(x)
    def KK(x, d):                                               # colour d below lambda(x)
        k = ('K', x, d)
        if k not in V:
            w = v(*k); add([-w, col[d]]); add([-w, LD(x, d)]); add([w, -col[d], -LD(x, d)])
        return V[k]
    def notle(x, y, m): return [b(x, y, u) for u in range(n) if not le[u][m]]        # F(x,y) not <= m
    for c in atoms:                                             # colour rows: land, Tb, ColourGain
        add([-col[c], lands(c)])
        ib = [-v('inBad', c)]
        for c2 in atoms:
            if c2 != c: add([v('inBad', c), -v('bad', min(c, c2), max(c, c2))])
        for c2 in atoms: add([v('inBadK', c), -v('inBad', c2), -KK(c2, c)])
        for y in (hi if 'noTb' not in drop else []):
            if 'TbFr' in drop:
                add([-col[c], -v('belowFr', c)] + notle(c, y, c))
                if 'TbFrB' in drop: add([-col[c], -v('inBad', c)] + notle(c, y, c))
            elif 'TbBadK' in drop: add([-col[c], -v('inBad', c)] + notle(c, y, c)); add([-col[c], -v('inBadK', c)] + notle(c, y, c))
            else: add([-col[c]] + (ib if 'TbBad' in drop else []) + notle(c, y, c))
        if 'noCG' not in drop: add([-col[c]] + (ib if 'CGBad' in drop else []) + [KK(c, d) for d in atoms if d != c])
    for m in two: add([-pj[m], lands(m)])                       # pair-join rows land
    for q in (atoms if 'noNF' not in drop else []):             # NoFix
        for p in range(n):
            if h[p] <= 2: add([-g['NF'], -Z(q), -lam(q, p), Z(p), -eqv(bot, p, q)])
    def dp(m, cond):                                            # cond -> m lands and lambda(m) not <= m
        add(cond + [lands(m)]); add(cond + [LD(m, u) for u in range(n) if not le[u][m]])
    # W+ (guard X)
    for x in low:
        add([-g['X'], -Z(x), lands(x)])
        if x != bot:
            for y in hi: add([-g['X'], -Z(x)] + ([pj[x]] if x in pj else []) + notle(x, y, x))
        add([-g['X'], -Z(x)] + ([pj[x]] if x in pj else []) + [KK(x, d) for d in atoms if not le[d][x]])
    # hint fails (guard H)
    sel = []; bad = {}
    for c, c2 in itertools.combinations(atoms, 2):
        s = v('sel', c, c2); sel.append(s); add([-s, col[c]]); add([-s, col[c2]])
        for d in atoms: add([-s, -KK(c, d), -KK(c2, d)])
        bad[c, c2] = v('bad', c, c2)                            # forced: bad pair -> bad
        add([bad[c, c2], -col[c], -col[c2]] + [v('both', c, c2, d) for d in atoms])
        for d in atoms: add([-v('both', c, c2, d), KK(c, d)]); add([-v('both', c, c2, d), KK(c2, d)])
    add([-g['H']] + sel)
    # DpL (guard L), DpUp (guard U), PairSelf (guard P)
    for m in two:
        for c in atoms: add([-g['L'], -Z(m), -col[c], -lam(c, m), -lands(m)] + [LD(m, u) for u in range(n) if not le[u][m]])
        for t in atoms:
            if le[t][m]:
                for c in atoms: dp(m, [-g['U'], -pj[m], -col[c], -lam(c, t)])
        dp(m, [-g['P'], -pj[m]])
    def Mv(c, c2, j, k, u):                                     # u <= d_j(c) meet d_k(c')
        kk = ('M', c, c2, j, k, u)
        if kk not in V:
            w = v(*kk); add([-w, D(c, j, u)]); add([-w, D(c2, k, u)]); add([w, -D(c, j, u), -D(c2, k, u)])
        return V[kk]
    # UC (guard C): ucd(z) forced true when z = d_j(c) meet d_k(c'), j <= i(c), k <= i(c'), (c, c') bad
    if 'C' in need:
        for (c, c2), bb in bad.items():
            for j in range(NJ + 1):
                for k in range(NJ + 1):
                    M = lambda u, c=c, c2=c2, j=j, k=k: Mv(c, c2, j, k, u)
                    for z in two:
                        add([v('ucd', z), -bb, -pre(c, j), -pre(c2, k), -M(z)] + [M(z2) for z2 in L.covers_up[z]])
        for z in two: dp(z, [-g['C'], -v('ucd', z), -pj[z]])
    if 'Q' in need:                                             # UH: high-high corners and bad-colour landings
        for (c, c2), bb in bad.items():
            for j in range(NJ):
                for k in range(NJ):
                    for z in two:
                        add([v('uhd', z), -bb, -pre(c, j + 1), -pre(c2, k + 1), -Mv(c, c2, j, k, z)] + [Mv(c, c2, j, k, z2) for z2 in L.covers_up[z]])
            for z in two:
                for x in (c, c2): add([v('uhd', z), -bb, -lam(x, z)])
        for z in two: dp(z, [-g['Q'], -v('uhd', z), -pj[z]])
    def selfw(x_):                                               # row x lands at some p with x <= p (exact)
        kk = ('selfw', x_)
        if kk not in V:
            w = v(*kk); ls = [lam(x_, p_) for p_ in low if le[x_][p_]]; add([-w] + ls); [add([w, -l_]) for l_ in ls]
        return V[kk]
    if 'noSelfBad' in drop:                                      # no colour of a bad pair lies below its own landing
        for c in atoms: add([-v('inBad', c), -selfw(c)])
    if 'selfBad' in drop:                                        # some actually-bad pair has a self-colour member
        sbs = []
        for c, c2 in itertools.combinations(atoms, 2):
            for x_ in (c, c2):
                w = v('sbsel', c, c2, x_); sbs.append(w); add([-w, col[c]]); add([-w, col[c2]]); add([-w, selfw(x_)])
                for d_ in atoms: add([-w, -KK(c, d_), -KK(c2, d_)])
        add(sbs)
    if 'cyc2' in drop:                                           # some 2-cycle of atom landings; it is a selected pair
        cy = []
        for c, c2 in itertools.combinations(atoms, 2):
            w = v('cyc', c, c2); cy.append(w); add([-w, col[c]]); add([-w, col[c2]]); add([-w, lam(c, c2)]); add([-w, lam(c2, c)])
            add([-w, v('sel', c, c2)])
        add(cy)
    if 'cyc3' in drop:                                           # some 3-cycle c1 -> c2 -> c3 -> c1 of atom landings; (c1, c2) selected
        cy = []
        for c1, c2, c3 in itertools.permutations(atoms, 3):
            w = v('cyc3', c1, c2, c3); cy.append(w)
            for x in (c1, c2, c3): add([-w, col[x]])
            add([-w, lam(c1, c2)]); add([-w, lam(c2, c3)]); add([-w, lam(c3, c1)]); add([-w, v('sel', min(c1, c2), max(c1, c2))])
        add(cy)
    if need & (set('GIKM') | {'sk'}):                            # §312: colour digraph, closed sets, sinks
        def hv4(c, c2, j, k):
            kk = ('hv', c, c2, j, k)
            if kk not in V:
                w = v(*kk); ms = [Mv(c, c2, j, k, u) for u in h3]; add([-w] + ms); [add([w, -m_]) for m_ in ms]
            return V[kk]
        def force_frontier(lit, c, c2, name):                    # lit -> name(z) for every frontier pair-join z of (c, c2)
            for j in range(NJ):
                for k in range(NJ):
                    if j >= 1 and k >= 1:
                        for z in two:
                            isz = [-Mv(c, c2, j, k, z)] + [Mv(c, c2, j, k, z2) for z2 in L.covers_up[z]]
                            add([v(name, z), -lit, -pre(c, j + 1), -pre(c2, k + 1), -hv4(c, c2, j - 1, k), -hv4(c, c2, j, k - 1)] + isz)
            for z in two:
                for x in (c, c2): add([v(name, z), -lit, -lam(x, z)])
        inS = {c: v('inS', c) for c in atoms}
        for c in atoms:
            add([-inS[c], col[c]])
            for e_ in atoms: add([-inS[c], -KK(c, e_), inS[e_]])          # forward-closed
        TT = len(atoms)
        def R(a_, b_, t):                                        # b_ reachable from a_ in <= t steps of K (sound both ways)
            k_ = ('R', a_, b_, t)
            if k_ not in V:
                w = v(*k_)
                if t == 0: add([w] if a_ == b_ else [-w])
                else:
                    aux = [R(a_, b_, t - 1)]
                    for e_ in atoms:
                        x_ = v('Rx', a_, b_, t, e_); aux.append(x_); add([-x_, R(a_, e_, t - 1)]); add([-x_, KK(e_, b_)])
                        add([w, -R(a_, e_, t - 1), -KK(e_, b_)])
                    add([-w] + aux); add([w, -R(a_, b_, t - 1)])
            return V[k_]
        for a_ in atoms:                                         # guard G: S strongly connected (so a sink component)
            for b_ in atoms:
                if a_ != b_: add([-g['G'], -inS[a_], -inS[b_], R(a_, b_, TT)])
        bins = []
        for c, c2 in itertools.combinations(atoms, 2):
            bi = v('bin', c, c2); bins.append(bi)                # an actually-bad pair inside S
            add([-bi, inS[c]]); add([-bi, inS[c2]]); add([-bi, col[c]]); add([-bi, col[c2]])
            for d_ in atoms: add([-bi, -KK(c, d_), -KK(c2, d_)])
            bf = v('badIn', c, c2); add([bf, -v('bad', c, c2), -inS[c], -inS[c2]])   # forced: bad and inside S
            force_frontier(bf, c, c2, 'frS'); force_frontier(bi, c, c2, 'frB')
            if 'sk' in need:                                     # §326: K-edge bad pair inside S (forced)
                kb = v('kbIn', c, c2)
                add([kb, -v('bad', c, c2), -inS[c], -inS[c2], -KK(c, c2)]); add([kb, -v('bad', c, c2), -inS[c], -inS[c2], -KK(c2, c)])
                if need & {'skU', 'skL'}: force_frontier(kb, c, c2, 'frK')
                zj = L.join[c][c2]
                if 'skC' in need and h[zj] == 2: dp(zj, [-g['skC'], -kb, -Z(zj)])
        add([-g['I']] + bins)
        if 'sk' in need:
            add([-g['sk']] + [inS[c] for c in atoms])            # S nonempty
            for z in two:
                if need & {'skU', 'skL'}: dp(z, [-g['skU'], -v('frK', z), -pj[z]])
                if 'skL' in need:
                    for w_ in two: dp(w_, [-g['skL'], -v('frK', z), -pj[z], -lam(z, w_), -pj[w_]])
                if 'skQ' in need:                                # §327: lambda(z) = w a PJ => lambda(w) != w
                    for w_ in two: add([-g['skQ'], -v('frK', z), -pj[z], -lam(z, w_), -pj[w_], -lam(w_, w_)])
            if 'skQ' in need:
                for z in two: dp(z, [-g['skQ'], -v('frK', z), -pj[z]])
            if 'skX' in need:                                    # §328: frontier PJs are not Cert1 rows
                for z in two:
                    for p_ in low: add([-g['skX'], -v('frK', z), -pj[z], -lam(z, p_), Z(p_)] + [b(bot, p_, u) for u in range(n) if not le[u][z]])
            if 'tcb' in need:                                    # §327: S consists of selected 2-cycles
                assert 'cyc2' in drop, 'TCB* need the flag cyc2'
                for e_ in atoms: add([-g['tcb'], -inS[e_]] + [v('cyc', min(e_, f_), max(e_, f_)) for f_ in atoms if f_ != e_])
    if need & {'tcf', 'tcj'}:                                    # §326: TwoCycleFC on the selected 2-cycle (flag cyc2)
        assert 'cyc2' in drop, 'TCF2 / TCJ2 need the flag cyc2'
        def hvt(c, c2, j, k):
            kk = ('hv', c, c2, j, k)
            if kk not in V:
                w = v(*kk); ms = [Mv(c, c2, j, k, u) for u in h3]; add([-w] + ms); [add([w, -m_]) for m_ in ms]
            return V[kk]
        def notcert1(z, cond):                                   # cond -> z is not a Cert1 row
            for p_ in low: add(cond + [-Z(z), -lam(z, p_), Z(p_)] + [b(bot, p_, u) for u in range(n) if not le[u][z]])
        for c, c2 in itertools.combinations(atoms, 2):
            cy = v('cyc', c, c2)
            if 'tcf' in need:
                for j in range(1, NJ):
                    for k in range(1, NJ):
                        for z in low:
                            if z == bot: continue
                            isz = [-Mv(c, c2, j, k, z)] + [Mv(c, c2, j, k, z2) for z2 in L.covers_up[z]]
                            notcert1(z, [-g['tcf'], -cy, -pre(c, j + 1), -pre(c2, k + 1), -hvt(c, c2, j - 1, k), -hvt(c, c2, j, k - 1)] + isz)
            zj = L.join[c][c2]
            if 'tcj' in need and h[zj] <= 2: notcert1(zj, [-g['tcj'], -cy])
    if need & {'bwv', 'stw'}:                                    # §329 (worker): BCert / STC, second encoding
        sels = []
        for c, d in itertools.combinations(atoms, 2):
            s_ = v('bws', c, d); sels.append(s_); add([-s_, Z(c)]); add([-s_, Z(d)]); add([-s_, lam(c, d)]); add([-s_, lam(d, c)])
            J_ = L.join[c][d]
            for j in range(NJ):
                for k in range(NJ):
                    pre_ = [-s_, -first(c, j + 1), -first(d, k + 1)]
                    add(pre_ + [-g['bw1'], Mv(c, d, j, k, J_)]); add(pre_ + [-g['bw2'], -Mv(c, d, j, k, J_)])
                    for z in low:
                        if z == bot: continue
                        isB = [-Mv(c, d, j, k, z)] + [Mv(c, d, j, k, z2) for z2 in L.covers_up[z]]
                        for p_ in low:
                            nc = [-Z(z), -lam(z, p_), Z(p_)] + [b(bot, p_, u) for u in range(n) if not le[u][z]]
                            add(pre_ + [-g['bw']] + isB + nc)
                            if h[z] == 1: add(pre_ + [-g['bwa']] + isB + nc)
                        for y in hi: add(pre_ + [-g['w0B']] + isB + notle(z, y, z))   # §330: Tb at B
                        for p2 in two: dp(p2, pre_ + [-g['bwS']] + isB + [-lam(z, p2), -Z(p2)])   # §330: lambda(B) in Z does not self-land
            if h[J_] <= 2:                                       # mutant BWj: the join c v d is not Cert1
                for p_ in low: add([-g['bwj'], -s_, -Z(J_), -lam(J_, p_), Z(p_)] + [b(bot, p_, u) for u in range(n) if not le[u][J_]])
        add([-g['bwv']] + sels)
        tS = {c: v('tS', c) for c in atoms}
        add([-g['stw']] + list(tS.values()))
        for c in atoms:
            add([-g['stw'], -tS[c], col[c]])
            for e_ in atoms:
                if e_ != c: add([-g['stw'], -tS[c], -KK(c, e_), tS[e_]])
            for p_ in low: add([-g['stf'], -tS[c], -lam(c, p_), Z(p_), -eqv(bot, p_, c)])
        for c, d in itertools.combinations(atoms, 2): add([-g['stc'], -tS[c], -tS[d], -lam(c, d), -lam(d, c)])
        nsl = []                                                 # mutant STWm: some member of S lies on no 2-cycle inside S
        for e_ in atoms:
            w_ = v('stns', e_); nsl.append(w_); add([-w_, tS[e_]])
            for f_ in atoms:
                if f_ != e_: add([-w_, -tS[f_], -lam(e_, f_), -lam(f_, e_)])
        add([-g['stm']] + nsl)
        # §332 (worker): root of S, strong connectivity by ranked back-reachability, AllAtomSink / NoLineSink / AtomDown
        rts = [v('rsel', c) for c in atoms]; add([-g['rt']] + rts)
        for c in atoms:
            add([-v('rsel', c), tS[c]])
            for p_ in low:
                if h[p_] != 2: add([-g['aas'], -v('rsel', c), -lam(c, p_)]); add([-g['nls'], -tS[c], -lam(c, p_)])
            add([-g['aas'], -v('rsel', c), lands(c)]); add([-g['nls'], -tS[c], lands(c)])
        TT_ = len(atoms)
        for e_ in atoms:                                         # rk(e, t): some root reachable from e in <= t K-steps
            add([-v('rk', e_, 0), v('rsel', e_)])
            for t_ in range(TT_):
                aux = []
                for f_ in atoms:
                    if f_ != e_:
                        w_ = v('rkx', e_, f_, t_); aux.append(w_); add([-w_, KK(e_, f_)]); add([-w_, v('rk', f_, t_)])
                add([-v('rk', e_, t_ + 1), v('rk', e_, t_)] + aux)
            add([-g['scn'], -tS[e_], v('rk', e_, TT_)])
        for c, c2 in itertools.combinations(atoms, 2): add([-g['scn'], -v('rsel', c), -v('rsel', c2)])
        for e_ in atoms:                                         # §333 fr(e, t): e reachable from the root in <= t K-steps
            add([-v('fr', e_, 0), v('rsel', e_)])
            for t_ in range(TT_):
                aux = []
                for f_ in atoms:
                    if f_ != e_:
                        w_ = v('frx', e_, f_, t_); aux.append(w_); add([-w_, KK(f_, e_)]); add([-w_, v('fr', f_, t_)])
                add([-v('fr', e_, t_ + 1), v('fr', e_, t_)] + aux)
            add([-g['scf'], -tS[e_], v('fr', e_, TT_)])
        mss = [v('msel', z) for z in range(n)]; add([-g['scm']] + mss)   # §333: z = meet of U_c over S, z not Cert1
        for z in range(n):
            ms_ = v('msel', z)
            for c in atoms:
                for j in range(NJ):
                    add([-ms_, -tS[c], -first(c, j + 1), D(c, j, z)])     # z <= U_c
            for z2 in L.covers_up[z]:                                      # no upper cover is a lower bound
                ws = []
                for c in atoms:
                    w_ = v('msw', z, z2, c); ws.append(w_); add([-w_, tS[c]]); add([-w_, lands(c)])
                    for j in range(NJ): add([-w_, -first(c, j + 1), -D(c, j, z2)])
                add([-ms_] + ws)
            if h[z] <= 2 and z != bot:
                for p_ in low: add([-g['scm'], -ms_, -Z(z), -lam(z, p_), Z(p_)] + [b(bot, p_, u) for u in range(n) if not le[u][z]])
        if need & {'pcm', 'pkm', 'pke', 'ufx', 'ufm'}:                                # §333 PairCert: u <= U_c variables, pair meets not Cert1
            def Uc(c, u):
                kk = ('Uc', c, u)
                if kk not in V:
                    w_ = v(*kk)
                    for j in range(NJ): add([-first(c, j + 1), -w_, D(c, j, u)]); add([-first(c, j + 1), w_, -D(c, j, u)])
                return V[kk]
            def Pm(c, c2, u):
                kk = ('Pm', c, c2, u)
                if kk not in V:
                    w_ = v(*kk); add([-w_, Uc(c, u)]); add([-w_, Uc(c2, u)]); add([w_, -Uc(c, u), -Uc(c2, u)])
                return V[kk]
            for c, c2 in itertools.combinations(atoms, 2):
                for z in low:
                    if z == bot: continue
                    isM = [-tS[c], -tS[c2], -Pm(c, c2, z)] + [Pm(c, c2, z2) for z2 in L.covers_up[z]]
                    for p_ in low:
                        nc = [-Z(z), -lam(z, p_), Z(p_)] + [b(bot, p_, u) for u in range(n) if not le[u][z]]
                        add([-g['pcm']] + isM + nc)
                        add([-g['pkm'], -KK(c, c2)] + isM + nc); add([-g['pkm'], -KK(c2, c)] + isM + nc)
                        for a_, b_ in ((c, c2), (c2, c)): add([-v('pkes', a_, b_)] + isM + nc)
            pke = []
            for a_ in atoms:
                for b_ in atoms:
                    if a_ != b_: w_ = v('pkes', a_, b_); pke.append(w_); add([-w_, tS[a_]]); add([-w_, tS[b_]]); add([-w_, KK(a_, b_)])
            add([-g['pke']] + pke)
            if need & {'ufx', 'ufm'}:                            # §334 UFix: no mu-fixed atom below U_c (all c in S | some c in S)
                ufs = []
                for c in atoms:
                    w_ = v('ufs', c); ufs.append(w_); add([-w_, tS[c]])
                    for q_ in atoms:
                        for p_ in low:
                            nc = [-Z(q_), -lam(q_, p_), Z(p_)] + [b(bot, p_, u) for u in range(n) if not le[u][q_]]
                            add([-g['ufx'], -tS[c], -Uc(c, q_)] + nc); add([-w_, -Uc(c, q_)] + nc)
                add([-g['ufm']] + ufs)
        if need & {'wsc', 'ke2'}:                                # §334 second encoding of KEdgeCert
            A_ = list(atoms); r2 = {c: v('r2sel', c) for c in A_}; add([-g['wsc']] + list(r2.values()))
            for c in A_: add([-r2[c], tS[c]])
            def RW(k, x, y):                                     # path x -> y with intermediates among A_[:k] (sound direction)
                if x == y: return T
                kk = ('RW', k, x, y)
                if kk not in V:
                    w_ = v(*kk)
                    if k == 0: add([-w_, KK(x, y)])
                    else:
                        a_ = A_[k - 1]; x_ = v('RWx', k, x, y)
                        add([-w_, RW(k - 1, x, y), x_]); add([-x_, RW(k - 1, x, a_)]); add([-x_, RW(k - 1, a_, y)])
                return V[kk]
            for e_ in A_:
                for r_ in A_:
                    if e_ != r_: add([-g['wsc'], -tS[e_], -r2[r_], RW(len(A_), e_, r_)]); add([-g['wsc'], -tS[e_], -r2[r_], RW(len(A_), r_, e_)])
            for a_ in A_:
                for b_ in A_:
                    if a_ == b_: continue
                    for z in low:
                        if z == bot: continue
                        eq_ = v('ke2eq', a_, b_, z)                  # forced: z = U_a meet U_b (a, b in S)
                        for j in range(NJ):
                            for k in range(NJ):
                                add([eq_, -tS[a_], -tS[b_], -first(a_, j + 1), -first(b_, k + 1), -Mv(a_, b_, j, k, z)] + [Mv(a_, b_, j, k, z2) for z2 in L.covers_up[z]])
                        for p_ in low:
                            add([-g['ke2'], -eq_, -KK(a_, b_), -Z(z), -lam(z, p_), Z(p_)] + [b(bot, p_, u) for u in range(n) if not le[u][z]])
        ads = []; adm = []
        for c in atoms:
            for e_ in atoms:
                if e_ == c: continue
                w_ = v('adsel', c, e_); ads.append(w_); add([-w_, tS[c]]); add([-w_, lam(c, e_)]); add([-w_, lands(e_)])
                for p_ in low:
                    if h[p_] != 2: add([-w_, -lam(e_, p_)])
                w2 = v('admsel', c, e_); adm.append(w2); add([-w2, tS[c]]); add([-w2, KK(c, e_)]); add([-w2, lands(c)]); add([-w2, lands(e_)])
                for p_ in low:
                    if h[p_] != 2: add([-w2, -lam(c, p_)])
                    if h[p_] != 1: add([-w2, -lam(e_, p_)])
        add([-g['adn']] + ads); add([-g['adm']] + adm)
    for m_ in two: dp(m_, [-g['nsl'], -Z(m_)])                  # §332: no line of Z self-lands
    if 'nac' in need:                                            # §332 (worker): an atom set closed under lambda with no 2-cycle inside
        aC = {e_: v('aC', e_) for e_ in atoms}; add([-g['nac']] + list(aC.values()))
        for e_ in atoms:
            add([-g['nac'], -aC[e_], Z(e_)]); aux = []
            for f_ in atoms:
                if f_ != e_:
                    w_ = v('aCx', e_, f_); aux.append(w_); add([-w_, aC[f_]]); add([-w_, lam(e_, f_)])
            add([-g['nac'], -aC[e_]] + aux)
        for e_, f_ in itertools.combinations(atoms, 2): add([-g['nac'], -aC[e_], -aC[f_], -lam(e_, f_), -lam(f_, e_)])
    if 'kE' in need:                                             # §326: some K-edge bad pair
        kes = []
        for c, c2 in itertools.combinations(atoms, 2):
            w_ = v('kesel', c, c2); kes.append(w_); add([-w_, col[c]]); add([-w_, col[c2]]); add([-w_, KK(c, c2), KK(c2, c)])
            for d_ in atoms: add([-w_, -KK(c, d_), -KK(c2, d_)])
        add([-g['kE']] + kes)
        if 'Sge4' in drop:                                       # |S| >= 4 (room in sink size)
            for T_ in itertools.combinations(atoms, max(len(atoms) - 3, 0)): add(list(inS[a_] for a_ in T_) or [-T])
        for z in two:
            dp(z, [-g['K'], -v('frS', z), -pj[z]]); dp(z, [-g['M'], -v('frB', z), -pj[z]])
        if 'N' in need:                                          # SinkAll: every sink at once
            snk = {}
            for a_ in atoms:                                     # snk(a) <-> a is a colour in a sink component (exact)
                w = v('snk', a_); snk[a_] = w; add([-w, col[a_]])
                for e_ in atoms:
                    if e_ != a_: add([-w, -R(a_, e_, TT), R(e_, a_, TT)])
                aux = []
                for e_ in atoms:
                    if e_ != a_:
                        x_ = v('snkx', a_, e_); aux.append(x_); add([-x_, R(a_, e_, TT)]); add([-x_, -R(e_, a_, TT)])
                add([w, -col[a_]] + aux)
            same = lambda a_, b_: v('same', a_, b_)
            for a_ in atoms:                                     # same(a, b) <-> a in a sink and b reachable from a
                for b_ in atoms:
                    w = same(a_, b_); add([-w, snk[a_]]); add([-w, R(a_, b_, TT)]); add([w, -snk[a_], -R(a_, b_, TT)])
            for c, c2 in itertools.combinations(atoms, 2):      # bad pair inside some sink -> its frontier flagged
                fa = v('badSink', c, c2); add([fa, -v('bad', c, c2), -same(c, c2)])
                force_frontier(fa, c, c2, 'frA')
            for c in atoms:                                      # c in a sink with no bad pair -> D_p at lambda(c)
                hb = []
                for a_, b_ in itertools.combinations(atoms, 2):
                    x_ = v('hb', c, a_, b_); hb.append(x_)
                    add([-x_, same(c, a_)]); add([-x_, same(c, b_)]); add([-x_, col[a_]]); add([-x_, col[b_]])
                    for d_ in atoms: add([-x_, -KK(a_, d_), -KK(b_, d_)])
                for m_ in two: add([v('lamA', m_), -snk[c], -lam(c, m_)] + hb)
            for z in two:
                dp(z, [-g['N'], -v('frA', z), -pj[z]]); dp(z, [-g['N'], -v('lamA', z), -pj[z]])
    if 'Y' in need:                                              # UP: frontier D_p for the SELECTED bad pair(s) only
        def hv3(c, c2, j, k):
            kk = ('hv', c, c2, j, k)
            if kk not in V:
                w = v(*kk); ms = [Mv(c, c2, j, k, u) for u in h3]; add([-w] + ms); [add([w, -m_]) for m_ in ms]
            return V[kk]
        for c, c2 in itertools.combinations(atoms, 2):
            ss_ = v('sel', c, c2)
            for j in range(NJ):
                for k in range(NJ):
                    for z in two:
                        if j >= 1 and k >= 1:
                            isz = [-Mv(c, c2, j, k, z)] + [Mv(c, c2, j, k, z2) for z2 in L.covers_up[z]]
                            add([v('upd', z), -ss_, -pre(c, j + 1), -pre(c2, k + 1), -hv3(c, c2, j - 1, k), -hv3(c, c2, j, k - 1)] + isz)
            for z in two:
                for x in (c, c2): add([v('upd', z), -ss_, -lam(x, z)])
        for z in two: dp(z, [-g['Y'], -v('upd', z), -pj[z]])
    if need & set('RSBOVWZAFEDT') or 'Ttt' in need:                                     # UH sub-families
        def selfc(x_):                                           # x lands at some p with x <= p (exact)
            kk = ('selfc', x_)
            if kk not in V:
                w = v(*kk); ls = [lam(x_, p_) for p_ in low if le[x_][p_]]; add([-w] + ls); [add([w, -l_]) for l_ in ls]
            return V[kk]
        def hv(c, c2, j, k):                                     # d_j(c) meet d_k(c') is high
            kk = ('hv', c, c2, j, k)
            if kk not in V:
                w = v(*kk); ms = [Mv(c, c2, j, k, u) for u in h3]; add([-w] + ms); [add([w, -m_]) for m_ in ms]
            return V[kk]
        for (c, c2), bb in bad.items():
            for j in range(NJ):
                for k in range(NJ):
                    for z in two:
                        isz = [-Mv(c, c2, j, k, z)] + [Mv(c, c2, j, k, z2) for z2 in L.covers_up[z]]
                        add([v('hhd', z), -bb, -pre(c, j + 1), -pre(c2, k + 1)] + isz)
                        if j >= 1 and k >= 1:
                            add([v('bnd', z), -bb, -pre(c, j + 1), -pre(c2, k + 1), -hv(c, c2, j - 1, k), -hv(c, c2, j, k - 1)] + isz)
                            if 'Z' in need:
                                for x_ in (c, c2):
                                    add([v('bndS', z), -bb, -selfc(x_), -pre(c, j + 1), -pre(c2, k + 1), -hv(c, c2, j - 1, k), -hv(c, c2, j, k - 1)] + isz)
            if 'T' in need or 'Ttt' in need:                         # SP4/SP5: star of a selected bad self-colour x
                for x_ in (c, c2):
                    for j in range(1, NJ):
                        for k in range(1, NJ):
                            for z in two:
                                isz = [-Mv(c, c2, j, k, z)] + [Mv(c, c2, j, k, z2) for z2 in L.covers_up[z]]
                                add([v('stard', z), -bb, -v('starsel', x_), -pre(c, j + 1), -pre(c2, k + 1), -hv(c, c2, j - 1, k), -hv(c, c2, j, k - 1)] + isz)
                    for z in two:                            # star self-landings: x and its bad partners that are self-colours
                        for y_ in (c, c2):
                            if le[y_][z]: add([v('starL', z), -bb, -v('starsel', x_), -lam(y_, z)])
            if need & set('FED'):                                    # SP / SP2 / SP3: a selected actually-bad pair with self-colour x
                for x_ in (c, c2):
                    w = v('spsel', c, c2, x_); add([-w, col[c]]); add([-w, col[c2]]); add([-w, selfc(x_)])
                    for d_ in atoms: add([-w, -KK(c, d_), -KK(c2, d_)])
                    for j in range(1, NJ):
                        for k in range(1, NJ):
                            for z in two:
                                isz = [-Mv(c, c2, j, k, z)] + [Mv(c, c2, j, k, z2) for z2 in L.covers_up[z]]
                                add([v('spd', z), -w, -pre(c, j + 1), -pre(c2, k + 1), -hv(c, c2, j - 1, k), -hv(c, c2, j, k - 1)] + isz)
                    for z in two:
                        add([v('spd', z), -w, -lam(x_, z)])
                        for y_ in (c, c2): add([v('spd2', z), -w, -lam(y_, z)])
            for z in two:
                for x in (c, c2):
                    add([v('bld', z), -bb, -lam(x, z)])
                    add([v('bldS' if le[x][z] else 'bldN', z), -bb, -lam(x, z)])     # self-colour landing (x <= lambda(x)) or not
        for z in two:
            dp(z, [-g['R'], -v('hhd', z), -pj[z]]); dp(z, [-g['S'], -v('bld', z), -pj[z]])
            dp(z, [-g['B'], -v('bnd', z), -pj[z]]); dp(z, [-g['B'], -v('bld', z), -pj[z]]); dp(z, [-g['O'], -v('bnd', z), -pj[z]])
            dp(z, [-g['V'], -v('bnd', z), -pj[z]]); dp(z, [-g['V'], -v('bldS', z), -pj[z]])
            if 'F' in need: dp(z, [-g['F'], -v('spd', z), -pj[z]])
            if 'E' in need: dp(z, [-g['E'], -v('spd', z), -pj[z]]); dp(z, [-g['E'], -v('spd2', z), -pj[z]])
            if 'D' in need: dp(z, [-g['D'], -v('spd', z), -pj[z]]); dp(z, [-g['D'], -v('bldS', z), -pj[z]])
            if 'T' in need: dp(z, [-g['T'], -v('stard', z), -pj[z]]); dp(z, [-g['T'], -v('bldS', z), -pj[z]])
            if 'Ttt' in need: dp(z, [-g['Ttt'], -v('stard', z), -pj[z]]); dp(z, [-g['Ttt'], -v('starL', z), -pj[z]])
            dp(z, [-g['Z'], -v('bndS', z), -pj[z]]); dp(z, [-g['Z'], -v('bldS', z), -pj[z]]); dp(z, [-g['A'], -v('bldS', z), -pj[z]])
            dp(z, [-g['W'], -v('bnd', z), -pj[z]]); dp(z, [-g['W'], -v('bldN', z), -pj[z]])
    if 'TbFr' in drop:                                           # belowFr(t) forced: t below a frontier corner of a bad pair
        def hv2(c, c2, j, k):
            kk = ('hv', c, c2, j, k)
            if kk not in V:
                w = v(*kk); ms = [Mv(c, c2, j, k, u) for u in h3]; add([-w] + ms); [add([w, -m_]) for m_ in ms]
            return V[kk]
        for (c, c2), bb in bad.items():
            for j in range(NJ + 1):
                for k in range(NJ + 1):
                    for z in low:
                        if z == bot: continue
                        isz = [-Mv(c, c2, j, k, z)] + [Mv(c, c2, j, k, z2) for z2 in L.covers_up[z]]
                        par = ([-hv2(c, c2, j - 1, k)] if j >= 1 else []) + ([-hv2(c, c2, j, k - 1)] if k >= 1 else [])
                        for t in atoms:
                            if le[t][z]: add([v('belowFr', t), -bb, -pre(c, j), -pre(c2, k)] + par + isz)
    # JoinDp (guard J): ub(e) -> e above every colour-row landing; bJ(m) forced unless some ub(e) with m not <= e
    if 'T' in need or 'Ttt' in need:                             # starsel(x): x a self-colour in some actually-bad pair
        sts = []
        for x_ in atoms:
            w = v('starsel', x_); sts.append(w); add([-w, selfc(x_)])
            ws = []
            for c, c2 in itertools.combinations(atoms, 2):
                if x_ in (c, c2):
                    y = v('starw', x_, c, c2); ws.append(y); add([-y, col[c]]); add([-y, col[c2]])
                    for d_ in atoms: add([-y, -KK(c, d_), -KK(c2, d_)])
            add([-w] + ws)
        add([-g['T']] + sts); add([-g['Ttt']] + sts)
    if 'D' in need:
        add([-g['D']] + [v('spsel', c, c2, x_) for c, c2 in itertools.combinations(atoms, 2) for x_ in (c, c2)])
    if 'E' in need:
        add([-g['E']] + [v('spsel', c, c2, x_) for c, c2 in itertools.combinations(atoms, 2) for x_ in (c, c2)])
    if 'F' in need:
        add([-g['F']] + [v('spsel', c, c2, x_) for c, c2 in itertools.combinations(atoms, 2) for x_ in (c, c2)])
    if need & {'jJ', 'jK', 'j2', 'jA', 'jL'}:                           # DD (J) and sub-families: D_p at every bad-pair join of height 2 in Z
        for c, c2 in itertools.combinations(atoms, 2):
            z = L.join[c][c2]
            if h[z] == 2: dp(z, [-g['jJ'], -v('bad', c, c2), -Z(z)])
            if h[z] == 2 and 'jK' in need:                       # JK: joins of bad pairs joined by a K-edge
                dp(z, [-g['jK'], -v('bad', c, c2), -Z(z), -KK(c, c2)]); dp(z, [-g['jK'], -v('bad', c, c2), -Z(z), -KK(c2, c)])
            if h[z] == 2 and 'jL' in need:                       # DJL: bad-pair joins that are the landing of some colour
                for x_ in atoms: dp(z, [-g['jL'], -v('bad', c, c2), -Z(z), -col[x_], -lam(x_, z)])
            if h[z] == 2 and 'j2' in need:                       # J2: joins of 2-cycles
                dp(z, [-g['j2'], -v('bad', c, c2), -Z(z), -lam(c, c2), -lam(c2, c)])
            if h[z] == 2 and 'jA' in need:                       # JA: joins of bad pairs with atom landings
                for a_ in atoms:
                    for b_ in atoms: dp(z, [-g['jA'], -v('bad', c, c2), -Z(z), -lam(c, a_), -lam(c2, b_)])
    if 'pP' in need or 'noPLS' in drop:                          # DD (P): PLS-configured landings (and the noPLS world)
        hc = {}
        for t in atoms:                                          # hc(t): t = phi(X) for some high X (sound)
            hc[t] = v('hcphi', t); add([-hc[t]] + [eqv(bot, X_, t) for X_ in hi])
        for c0 in atoms:
            for m_ in two:
                if not le[c0][m_]: continue
                vi = []
                for t in atoms:
                    if t != c0 and le[t][m_]:
                        w = v('plsv', c0, m_, t); vi.append(w); add([-w, hc[t]]); add([-w, -LD(t, c0)])
                add([v('plsF', c0, m_), -col[c0], -lam(c0, m_), -Z(m_)] + vi)
                dp(m_, [-g['pP'], -v('plsF', c0, m_)])
                if 'noPLS' in drop: add([-v('plsF', c0, m_)])
    if need & {'jK2', 'jKa', 'jKj'}:                             # KS / KAS / KJS join halves
        for c, c2 in itertools.combinations(atoms, 2):
            z = L.join[c][c2]
            if h[z] != 2: continue
            dp(z, [-g['jK2'], -v('bad', c, c2), -Z(z), -KK(c, c2)]); dp(z, [-g['jK2'], -v('bad', c, c2), -Z(z), -KK(c2, c)])
            for g_ in ('jKa', 'jKj'):
                dp(z, [-g[g_], -v('bad', c, c2), -Z(z), -lam(c, c2)]); dp(z, [-g[g_], -v('bad', c, c2), -Z(z), -lam(c2, c)])
            dp(z, [-g['jKj'], -v('bad', c, c2), -Z(z), -lam(c, z)]); dp(z, [-g['jKj'], -v('bad', c, c2), -Z(z), -lam(c2, z)])
    if need & {'sS', 'stx'}:                                     # star configurations
        hcs = {}
        for t in atoms:                                          # hcs(t) <-> t = phi(X) for some high X (two-sided)
            hcs[t] = v('hcs', t); es = [eqv(bot, X_, t) for X_ in hi]; add([-hcs[t]] + es); [add([hcs[t], -e_]) for e_ in es]
        for m_ in two:
            am = [q for q in atoms if le[q][m_]]
            sw = []
            for t in am:                                         # sound witness that m_ is not a star: t outside S, no q of S below lambda(t)
                w = v('sw', m_, t); sw.append(w); add([-w, hcs[t]]); add([-w, -lam(t, m_)])
                for q in am: add([-w, -lam(q, m_), -LD(t, q)])
            for q0 in am: add([v('starF', m_), -Z(m_), -lam(q0, m_)] + sw)    # forced: star(m_) -> starF
            dp(m_, [-g['sS'], -v('starF', m_)])
            ss_ = v('ssel', m_); add([-ss_, Z(m_)]); add([-ss_] + [lam(q, m_) for q in am])    # selected exact star (STX)
            for t in am:
                ys = []
                for q in am:
                    y_ = v('sy', m_, t, q); ys.append(y_); add([-y_, lam(q, m_)]); add([-y_, LD(t, q)])
                add([-ss_, -hcs[t], lam(t, m_)] + ys)
            dp(m_, [-ss_])
        add([-g['stx']] + [v('ssel', m_) for m_ in two])
        if 'noStar' in drop: [add([-v('starF', m_)]) for m_ in two]
        for m_ in two: add([-g['nS'], -v('starF', m_)])               # guard nS: no star configuration (witness required)
        for m_ in two:                                              # guard nSS: no star at the landing of a self-colour (§321)
            for c_ in atoms:
                if le[c_][m_]: add([-g['nSS'], -v('starF', m_), -col[c_], -lam(c_, m_)])
        nds = []                                                    # guard nd: some node (a colour c <= lambda(c) in Z) — §322
        for m_ in two:
            for c_ in atoms:
                if le[c_][m_]:
                    w_ = v('ndsel', c_, m_); nds.append(w_); add([-w_, col[c_]]); add([-w_, lam(c_, m_)]); add([-w_, Z(m_)])
        add([-g['nd']] + nds)
    if need & {'nK', 'yK'}:                                      # nK: no K-edge bad pair; yK: some bad pair that is not a K-edge
        nk = []
        for c, c2 in itertools.combinations(atoms, 2):
            add([-g['nK'], -v('bad', c, c2), -KK(c, c2)]); add([-g['nK'], -v('bad', c, c2), -KK(c2, c)])
            w = v('nksel', c, c2); nk.append(w); add([-w, col[c]]); add([-w, col[c2]]); add([-w, -KK(c, c2)]); add([-w, -KK(c2, c)])
            for d in atoms: add([-w, -KK(c, d), -KK(c2, d)])
        add([-g['yK']] + nk)
    for x in low:                                                # W0 (lands + Tb at every row of Z) and CG everywhere
        add([-g['w0'], -Z(x), lands(x)]); add([-g['w0L'], -Z(x), lands(x)])
        if h[x] == 1:
            for y in hi: add([-g['w0A'], -Z(x)] + notle(x, y, x))
        if x != bot:
            for y in hi: add([-g['w0'], -Z(x)] + notle(x, y, x))
        add([-g['cgA'], -Z(x)] + [KK(x, d) for d in atoms if not le[d][x]])
    if need & {'fh', 'fhp', 'fr'}:                                     # FixHint: mu-fixed atoms (two-sided) and a selected bad pair
        fx = {}
        for q in atoms:
            fx[q] = v('fx', q); ps = []
            for p_ in low:
                w = v('fxp', q, p_); ps.append(w); add([-w, lam(q, p_)]); add([-w, -Z(p_)]); add([-w, eqv(bot, p_, q)])
                add([fx[q], -Z(q), -lam(q, p_), Z(p_), -eqv(bot, p_, q)])
            add([-fx[q], Z(q)]); add([-fx[q]] + ps)
        fs = []; fps = []
        for c, c2 in itertools.combinations(atoms, 2):
            w = v('fhsel', c, c2); fs.append(w); wp = v('fhpsel', c, c2); fps.append(wp)
            for w_ in (w, wp):
                add([-w_, col[c]]); add([-w_, col[c2]])
                for d in atoms: add([-w_, -KK(c, d), -KK(c2, d)])
            for q in atoms: add([-w, -fx[q], -LD(c, q)]); add([-w, -fx[q], -LD(c2, q)])
            add([-wp, -fx[c]]); add([-wp, -fx[c2]])
        add([-g['fh']] + fs); add([-g['fhp']] + fps)
        if 'fr' in need:                                         # FixReach: selected bad pair, forced K-closure of {c, c'} free of fixed atoms
            frs = []
            for c, c2 in itertools.combinations(atoms, 2):
                w = v('frsel', c, c2); frs.append(w); add([-w, col[c]]); add([-w, col[c2]])
                for d in atoms: add([-w, -KK(c, d), -KK(c2, d)])
                cl = {e: v('frcl', c, c2, e) for e in atoms}
                add([-w, cl[c]]); add([-w, cl[c2]])
                for e in atoms:
                    add([-cl[e], -fx[e]])
                    for e2 in atoms: add([-cl[e], -KK(e, e2), cl[e2]])
            add([-g['fr']] + frs)
    if 'J' in need:
        for e_ in range(n):
            for c in atoms:
                for u in range(n):
                    if not le[u][e_]: add([-v('ub', e_), -col[c], -LD(c, u)])
        for m in two:
            add([v('bJ', m)] + [v('ub', e_) for e_ in range(n) if not le[m][e_]])
            dp(m, [-g['J'], -v('bJ', m), -pj[m]])

    hiW = [w_ for w_ in hi if w_ != top]
    if need & {'rfx', 'rfP', 'rfT'}:                             # brief 34 ReflectPhi: selected high w < top, selected atom q of Z
        ws = {w_: v('rws', w_) for w_ in hiW}; qs = {q_: v('rqs', q_) for q_ in atoms}
        add([-g['rfx']] + list(ws.values())); add([-g['rfx']] + list(qs.values()))
        for a_, b_ in itertools.combinations(hiW, 2): add([-ws[a_], -ws[b_]])
        for a_, b_ in itertools.combinations(atoms, 2): add([-qs[a_], -qs[b_]])
        for q_ in atoms:
            add([-qs[q_], Z(q_)])
            for w_ in hiW:
                if not le[q_][w_]: add([-qs[q_], -ws[w_]])
        def mw(u):                                               # u <= selected w
            if u == bot: return T
            k = ('rmw', u)
            if k not in V:
                x_ = v(*k)
                for w_ in hiW: add([-ws[w_], x_ if le[u][w_] else -x_])
            return V[k]
        def rr(y, u):                                            # u <= F(q_sel, y)
            if u == bot: return T
            k = ('rr', y, u)
            if k not in V:
                x_ = v(*k)
                for q_ in atoms: add([-qs[q_], -b(q_, y, u), x_]); add([-qs[q_], b(q_, y, u), -x_])
            return V[k]
        def Dw(j, u):                                            # u <= j-th element of the descent of row q in F_w, from w
            if u == bot: return T
            if j == 0: return mw(u)
            return v('rDw', j, u)
        def ew(j, z):                                            # that element is z
            k = ('rew', j, z)
            if k not in V:
                x_ = v(*k); ups = [Dw(j, z2) for z2 in L.covers_up[z]]
                add([-x_, Dw(j, z)]); [add([-x_, -q]) for q in ups]; add([x_, -Dw(j, z)] + ups)
            return V[k]
        for j in range(NJ):
            for u in range(n):
                if u == bot: continue
                add([-Dw(j + 1, u), mw(u)])
                for z in range(n):
                    ez = ew(j, z); add([-ez, -rr(z, u), -mw(u), Dw(j + 1, u)]); add([-ez, -Dw(j + 1, u), rr(z, u)])
        def loww(j):
            k = ('rlow', j)
            if k not in V:
                x_ = v(*k); ds = [Dw(j, u) for u in h3]; [add([-x_, -q]) for q in ds]; add([x_] + ds)
            return V[k]
        add([-g['rfx'], loww(NJ)])                               # the restricted row lands
        fw = {p_: v('rfw', p_) for p_ in low}                    # phi(p) meet w = q_sel
        for j in range(1, NJ + 1):
            for p_ in low:
                add([-g['rfx'], loww(j - 1), -loww(j), -ew(j, p_), fw[p_]])
        for p_ in low:
            for u in range(n):
                if u == bot: continue
                if h[u] >= 2: add([-fw[p_], -mw(u), -b(bot, p_, u)])
                else: add([-fw[p_], -mw(u), qs[u], -b(bot, p_, u)])
            for q_ in atoms: add([-fw[p_], -qs[q_], b(bot, p_, q_)])
        for q_ in atoms:                                         # q_sel is not mu-fixed in F
            for p_ in low: add([-g['rfx'], -qs[q_], -lam(q_, p_), Z(p_), -eqv(bot, p_, q_)])
        for u in range(n):                                       # rfP: phi(top) <= w
            if u != bot: add([-g['rfP'], -b(bot, top, u), mw(u)])
        for w_ in hiW:                                           # rfT: Tb_w at q_sel
            for y in hi:
                if not le[y][w_]: continue
                for q_ in atoms:
                    if le[q_][w_]: add([-g['rfT'], -ws[w_], -qs[q_]] + [b(q_, y, u) for u in range(n) if le[u][w_] and h[u] <= 2 and u not in (bot, q_)])
    if need & {'rd3', 'rdn', 'rdx', 'rda', 'rdA', 'rdF', 'rdc', 'rdT', 'rN5', 'rN4'}:
        _e2 = {}; _s4 = {}
        def nenv(x_, y, u):                                      # u not <= env(x, y): some j < NJ, y <= u_j(x), u not <= u_{j+1}(x)
            qs_ = []
            for j in range(NJ):
                q_ = v('rq', x_, j, y, u); qs_.append(q_); add([-q_, D(x_, j, y)]); add([-q_, -D(x_, j + 1, u)])
            return qs_
        def e2(m_, y, u):                                        # line m of Z with u not <= env(m, y)
            if (m_, y, u) not in _e2:
                _e2[m_, y, u] = x_ = v('re2', m_, y, u); add([-x_, Z(m_)]); add([-x_] + nenv(m_, y, u))
            return _e2[m_, y, u]
        def s4(c_, y, u):                                        # c has no line of Z above and u not <= env(c, y)
            if (c_, y, u) not in _s4:
                _s4[c_, y, u] = x_ = v('rs4', c_, y, u); add([-x_, nl(c_)]); add([-x_] + nenv(c_, y, u))
            return _s4[c_, y, u]
        pcs = []; _t2 = {}; _s2 = {}; _nl = {}
        def nl(c_):                                              # brief 35: no line of Z above atom c
            if c_ not in _nl:
                _nl[c_] = v('rnl', c_)
                for m_ in two:
                    if le[c_][m_]: add([-_nl[c_], -Z(m_)])
            return _nl[c_]
        def t2(m_, y, u):                                        # line m of Z with u not <= F(m, y)
            if (m_, y, u) not in _t2:
                _t2[m_, y, u] = x_ = v('rt2', m_, y, u); add([-x_, Z(m_)]); add([-x_, -b(m_, y, u)])
            return _t2[m_, y, u]
        def s2(c_, y, u):                                        # c has no line of Z above and u not <= F(c, y)
            if (c_, y, u) not in _s2:
                _s2[c_, y, u] = x_ = v('rs2', c_, y, u); add([-x_, nl(c_)]); add([-x_, -b(c_, y, u)])
            return _s2[c_, y, u]
        nf = {}
        for x_ in atoms:                                         # nf(x): row x is not mu-fixed (sound direction)
            nf[x_] = v('rnf', x_)
            for p_ in low: add([-nf[x_], -lam(x_, p_), Z(p_), -eqv(bot, p_, x_)])                     # brief 34 ReducePhi: non-base and no Tb-clean cut
        for c, c2 in itertools.combinations(atoms, 2):           # rd3: >= 3 colours (beside the selected bad pair)
            add([-g['rd3'], -v('sel', c, c2)] + [col[e_] for e_ in atoms if e_ not in (c, c2)])
        add([-g['rdn']] + ([D(bot, 2, a_) for a_ in atoms] if NJ >= 2 else []))   # rdn: N >= 2 (t_2 != bot)
        if not hiW: add([-g['rdx']]); add([-g['rda']]); add([-g['rdA']]); add([-g['rdF']]); add([-g['rdc']]); add([-g['rdT']]); add([-g['rN5']]); add([-g['rN4']])
        for w_ in hiW:
            notP = [b(bot, top, u) for u in range(n) if not le[u][w_]]
            tvs = []
            for x_ in low:
                if x_ == bot or not le[x_][w_]: continue
                for y in hi:
                    if not le[y][w_]: continue
                    t_ = v('rtv', w_, x_, y); tvs.append(t_); add([-t_, Z(x_)])
                    for u in range(n):
                        if le[u][w_] and h[u] <= 3 and not le[u][x_]: add([-t_, -b(x_, y, u)])
            acs = []
            for q_ in atoms:
                if not le[q_][w_]: continue
                a_ = v('rac', w_, q_); acs.append(a_); add([-a_, Z(q_)]); add([-a_] + [b(q_, top, u) for u in range(n) if not le[u][w_]])
            add([-g['rdx']] + notP + tvs); add([-g['rda']] + notP + tvs + acs)
            tva = []; tvf = []                                   # rdA: some ATOM row of Z below w fails Tb_w
            for x_ in atoms:
                if not le[x_][w_]: continue
                for y in hi:
                    if not le[y][w_]: continue
                    t_ = v('rta', w_, x_, y); tva.append(t_); add([-t_, Z(x_)]); tvf.append(v('rtf', w_, x_, y)); add([-tvf[-1], t_]); add([-tvf[-1], nf[x_]])
                    for u in range(n):
                        if le[u][w_] and h[u] <= 2 and u not in (bot, x_): add([-t_, -b(x_, y, u)])
            add([-g['rdA']] + notP + tva); add([-g['rdF']] + notP + tvf)
            pcw = v('rpc', w_); pcs.append(pcw)                     # rdc: phi(top) <= w
            for u in range(n):
                if not le[u][w_]: add([-pcw, -b(bot, top, u)])
            tts = []                                              # rdT: some atom c of Z below w, high y <= w, F^T(c,y) ^ w <= c
            for c_ in atoms:
                if not le[c_][w_]: continue
                lines_ = [m_ for m_ in two if le[c_][m_]]
                for y in hi:
                    if not le[y][w_]: continue
                    t_ = v('rtt', w_, c_, y); tts.append(t_); add([-t_, Z(c_)])
                    for u in range(n):
                        if le[u][w_] and h[u] <= 2 and u not in (bot, c_): add([-t_] + [t2(m_, y, u) for m_ in lines_] + [s2(c_, y, u)])
            add([-g['rdT']] + notP + tts)
            t5s = []; t4s = []                                    # rN5 / rN4: some atom c of Z below w, high y <= w, N(c,y) ^ w <= c
            for c_ in atoms:
                if not le[c_][w_]: continue
                lines_ = [m_ for m_ in two if le[c_][m_]]
                for y in hi:
                    if not le[y][w_]: continue
                    if 'rN5' in need:
                        t_ = v('rt5', w_, c_, y); t5s.append(t_); add([-t_, Z(c_)])
                        for u in range(n):
                            if le[u][w_] and h[u] <= 2 and u not in (bot, c_): add([-t_] + [e2(m_, y, u) for m_ in lines_] + [s2(c_, y, u)])
                    if 'rN4' in need:
                        t_ = v('rt4', w_, c_, y); t4s.append(t_); add([-t_, Z(c_)])
                        for u in range(n):
                            if le[u][w_] and h[u] <= 2 and u not in (bot, c_): add([-t_] + [e2(m_, y, u) for m_ in lines_] + [s4(c_, y, u)])
            add([-g['rN5']] + notP + t5s); add([-g['rN4']] + notP + t4s)
        add([-g['rdc']] + pcs)
    if need & {'evv', 'evr', 'evf', 'evt', 'evm', 'evf2', 'mxc', 'amx'}:          # brief run 36
        hiW_ = [w_ for w_ in hi if w_ != top]
        _q = {}
        def nenv_(x_, y, u):                                     # some j: y <= u_j(x) and u not <= u_{j+1}(x)  (=> u not <= E_x(y))
            qs_ = []
            for j in range(NJ):
                q_ = v('evq', x_, j, y, u); qs_.append(q_); add([-q_, D(x_, j, y)]); add([-q_, -D(x_, j + 1, u)])
            return qs_
        _nl2 = {}
        def nl_(c_):                                             # no line of Z above c
            if c_ not in _nl2:
                _nl2[c_] = v('evnl', c_)
                for m_ in two:
                    if le[c_][m_]: add([-_nl2[c_], -Z(m_)])
            return _nl2[c_]
        _c = {}
        def cache(k, mk):
            if k not in _c: _c[k] = mk()
            return _c[k]
        def eN(m_, y, u):                                        # line m of Z, u not <= E_m(y)
            def mk():
                x_ = v('eve', m_, y, u); add([-x_, Z(m_)]); add([-x_] + nenv_(m_, y, u)); return x_
            return cache(('eN', m_, y, u), mk)
        def sN(c_, y, u):                                        # c line-free, u not <= E_c(y)
            def mk():
                x_ = v('evs', c_, y, u); add([-x_, nl_(c_)]); add([-x_] + nenv_(c_, y, u)); return x_
            return cache(('sN', c_, y, u), mk)
        def eT(m_, y, u):                                        # line m of Z, u not <= F(m, y)
            def mk():
                x_ = v('evet', m_, y, u); add([-x_, Z(m_)]); add([-x_, -b(m_, y, u)]); return x_
            return cache(('eT', m_, y, u), mk)
        def sT(c_, y, u):                                        # c line-free, u not <= F(c, y)
            def mk():
                x_ = v('evst', c_, y, u); add([-x_, nl_(c_)]); add([-x_, -b(c_, y, u)]); return x_
            return cache(('sT', c_, y, u), mk)
        def pc_(w_):                                             # phi(top) <= w
            def mk():
                x_ = v('evpc', w_)
                for u in range(n):
                    if not le[u][w_]: add([-x_, -b(bot, top, u)])
                return x_
            return cache(('pc', w_), mk)
        def viol_(kind, w_, c_, y):                              # (c, y) is a violator of kind N / T / F at the cut w
            def mk():
                x_ = v('evt', kind, w_, c_, y); add([-x_, Z(c_)]); add([-x_, pc_(w_)])
                lines_ = [m_ for m_ in two if le[c_][m_]]
                for u in range(n):
                    if le[u][w_] and h[u] <= 2 and u not in (bot, c_):
                        if kind == 'N': add([-x_] + [eN(m_, y, u) for m_ in lines_] + [sN(c_, y, u)])
                        elif kind == 'T': add([-x_] + [eT(m_, y, u) for m_ in lines_] + [sT(c_, y, u)])
                        else: add([-x_, -b(c_, y, u)])
                return x_
            return cache(('viol', kind, w_, c_, y), mk)
        def two_(c_):                                            # >= 2 lines of Z above c
            def mk():
                x_ = v('ev2', c_); ps = []
                for m1, m2 in itertools.combinations([m_ for m_ in two if le[c_][m_]], 2):
                    p_ = v('ev2p', c_, m1, m2); ps.append(p_); add([-p_, Z(m1)]); add([-p_, Z(m2)])
                add([-x_] + ps); return x_
            return cache(('two', c_), mk)
        def nfix_(c_):                                           # c not mu-fixed (sound direction)
            def mk():
                x_ = v('evnf', c_)
                for p_ in low: add([-x_, -lam(c_, p_), Z(p_), -eqv(bot, p_, c_)])
                return x_
            return cache(('nf', c_), mk)
        def resid_(w_, c_):                                      # c has a line of Z above; no line m of Z above c dips:
            def mk():                                            # lambda(m) meet w <= c with lambda(m) not a line of Z above c
                x_ = v('evr', w_, c_); lines_ = [m_ for m_ in two if le[c_][m_]]
                add([-x_] + [Z(m_) for m_ in lines_])
                for m_ in lines_:
                    nd = [LD(m_, u) for u in range(n) if le[u][w_] and h[u] <= 2 and u not in (bot, c_)]
                    ql = []
                    for m2 in lines_:
                        if m2 != m_:
                            q_ = v('evrl', m_, m2); ql.append(q_); add([-q_, lam(m_, m2)]); add([-q_, Z(m2)])
                    add([-x_, -Z(m_)] + nd + ql)
                return x_
            return cache(('resid', w_, c_), mk)
        sels = {k: [] for k in ('evv', 'evr', 'evf', 'evt', 'evm', 'evf2')}; selw = {}
        for w_ in hiW_:
            for c_ in atoms:
                if not le[c_][w_]: continue
                for y in hi:
                    if not le[y][w_]: continue
                    if 'evv' in need:
                        s_ = v('evsel', 'evv', w_, c_, y); sels['evv'].append(s_); add([-s_, viol_('N', w_, c_, y)]); add([-s_, two_(c_)])
                    if 'evr' in need:
                        s_ = v('evsel', 'evr', w_, c_, y); sels['evr'].append(s_); add([-s_, viol_('N', w_, c_, y)]); add([-s_, resid_(w_, c_)])
                    if 'evf' in need:
                        s_ = v('evsel', 'evf', w_, c_, y); sels['evf'].append(s_); add([-s_, viol_('N', w_, c_, y)]); add([-s_, nfix_(c_)])
                    if 'evt' in need:
                        s_ = v('evsel', 'evt', w_, c_, y); sels['evt'].append(s_); add([-s_, viol_('T', w_, c_, y)]); add([-s_, two_(c_)]); add([-s_, nfix_(c_)])
                    if 'evf2' in need:
                        s_ = v('evsel', 'evf2', w_, c_, y); sels['evf2'].append(s_); selw.setdefault(w_, []).append(s_)
                        add([-s_, viol_('N', w_, c_, y)]); add([-s_, two_(c_)]); add([-s_, resid_(w_, c_)]); add([-s_, nfix_(c_)])
                    if 'evm' in need:
                        s_ = v('evsel', 'evm', w_, c_, y); sels['evm'].append(s_); add([-s_, viol_('F', w_, c_, y)]); add([-s_, nfix_(c_)])
        for k, l_ in sels.items():
            if k in need: add([-g[k]] + l_)
        for w_ in hiW_:                                          # per-cut selectors (split runs)
            if 'evf2' in need: add([-v('evf2w', w_)] + selw.get(w_, []))
        if need & {'mxc', 'amx'}:                                 # maximal candidate cuts = high coatoms above phi(top)
            coat = [w_ for w_ in hiW_ if not any(w2 != w_ and w2 != top and le[w_][w2] for w2 in range(n))]
            am = []
            for w_ in coat:
                vs = [viol_('N', w_, c_, y) for c_ in atoms if le[c_][w_] for y in hi if le[y][w_]]
                notP = [b(bot, top, u) for u in range(n) if not le[u][w_]]
                add([-g['mxc']] + notP + vs)                      # every maximal cut (above phi(top)) has a violator
                a_ = v('evam', w_); am.append(a_); add([-a_] + vs)
            add([-g['amx']] + am)
    if nge is not None: add([D(bot, nge, a) for a in atoms] if nge <= NJ else [-T])   # N >= nge: t_nge != bot
    def readF(model):
        Ms = set(l for l in model if l > 0)
        def val(x, y):
            if h[x] > 2: return top
            ins = [u for u in range(n) if u == bot or V[('b', x, y, u)] in Ms]
            return max(ins, key=lambda u: h[u])
        return [[val(x, y) for y in range(n)] for x in range(n)]
    return S, g, readF

def main():
    a = sys.argv[1:]
    if a[0] == 'replay':
        Ms = json.load(open(a[1])); Ms = Ms if isinstance(Ms, list) else [Ms]; cnt = collections.Counter()
        for m in Ms:
            F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
            colv, info = check(ss.Lat(m['sets']), F); cnt[colv[a[2]]] += 1
            print(f"  |L| {len(m['sets'])}: {a[2]} = {colv[a[2]]}  all {colv}  info {info}")
        print('replay', a[1], a[2], dict(cnt)); return
    COLS = a[0].split(','); args = a[1:]; part = None; tag = ''
    if 'part' in args: i = args.index('part'); part = (int(args[i + 1]), int(args[i + 2])); args = args[:i] + args[i + 3:]
    if 'tag' in args: i = args.index('tag'); tag = args[i + 1]; args = args[:i] + args[i + 2:]
    maxn = None; nge = None
    DROPS = ('noStar', 'noNF', 'noCG', 'noTb', 'noUnb', 'noAbot', 'TbBad', 'CGBad', 'TbBadK', 'TbFr', 'TbFrB', 'cyc2', 'cyc3', 'Sge4', 'noSelfBad', 'selfBad', 'noPLS', 'noPJ'); drop = frozenset(x for x in args if x in DROPS); args = [x for x in args if x not in DROPS]
    if 'Nge' in args: i = args.index('Nge'); nge = int(args[i + 1]); args = args[:i] + args[i + 2:]
    if 'maxn' in args: i = args.index('maxn'); maxn = int(args[i + 1]); args = args[:i] + args[i + 2:]
    assert all(c in COLS_ALL for c in COLS), COLS
    assert args[0] != 'planted' or len(args) == 6, ('unknown arguments', args)
    print(f'evf36 (brief run 36: EVv SAT = W0 + some envN violator at a candidate cut under >= 2 lines of Z; EVR SAT = some envN violator under lines of Z none of whose landings dips (lambda(m) ^ w <= c, lambda(m) not a line above c) [LineDip fails]; EVF SAT = some envN violator NOT mu-fixed [EnvViolFix fails]; EVT SAT = some F^T violator under >= 2 lines NOT mu-fixed [mutant]; EVM SAT = some F violator NOT mu-fixed [VFc, calibration]; MXC SAT = RN4 world and every maximal candidate cut has an envN violator [MaxCut fails]; AMX SAT = RN4 world and some maximal candidate cut has one [AllMax fails, mutant]) + ks35 (ks_probe34 + brief run 35 patches: RN5 RN4 RTCn RTC RDAc; RN5 SAT = W0+NSL non-base model with a candidate cut and NO candidate cut that is an atom cut of N5 = T o nrm (RN4: of N4, line-free atoms enveloped too; RTCn: of F^T); RTC SAT = W0 non-base model with a candidate cut and NO candidate cut that is an atom cut of F^T; RDAc SAT = same with F in place of F^T) {COLS} corpus {args} part {part} maxn {maxn} N>={nge} drop {sorted(drop)} | per lattice: exists F | SAT = the column has a model:', flush=True)
    for c in COLS: print(f'  {c}: guards {sorted(GUARDS[c])}', flush=True)
    tot = {c: collections.Counter() for c in COLS}; dump = collections.defaultdict(list); br = collections.Counter()
    for li, L in enumerate(lattices(args)):
        if part and li % part[1] != part[0]: continue
        if L.rank[L.top] < 3 or (maxn and L.n > maxn): continue
        need = set().union(*(GUARDS[c] for c in COLS)) | ({'sS'} if 'noStar' in drop else set()); t0 = time.time()
        S, g, readF = encode(L, need, nge, drop); te = time.time() - t0; row = []
        for c in COLS:
            t1 = time.time(); r = S.solve(assumptions=[g[k] for k in GUARDS[c]]); dt = time.time() - t1
            if r:
                F = readF(S.get_model()); colv, info = check(L, F, drop)
                assert colv[c] and (nge is None or info['N'] >= nge), ('SAT/replay mismatch', c, colv, info)
                tot[c]['SAT'] += 1; dump[c].append(dict(sets=L.S, F=F, lattice=li, info=repr(info)))
                row.append(f"{c}:SAT({dt:.0f}s N{info['N']} hd{info['hd']} |C(m)|{info['Cm']} viol{info['viol']} in{info['violIn']})")
            else:
                tot[c]['UNSAT'] += 1; row.append(f'{c}:unsat({dt:.0f}s)')
        S.delete()
        print(f'  #{li} n={L.n} H={L.height} enc {te:.0f}s ' + ' '.join(row), flush=True)
    print('TOTAL', COLS, args, part, {c: dict(tot[c]) for c in COLS}, flush=True)
    for c, ms in dump.items():
        json.dump(ms, open(f'ks_{c}_{"_".join(args)}{"_" + "_".join(sorted(drop)) if drop else ""}{"_Nge" + str(nge) if nge else ""}{"_maxn" + str(maxn) if maxn else ""}{"_p" + str(part[0]) if part else ""}{tag}.json', 'w'))

if __name__ == '__main__':
    main()
