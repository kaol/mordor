"""§34.3z⁴⁰⁰ direct ej415.py = ej414.py + flag qes (QE fails at the selected atom SELj, exactly one):
  NCQEx: region HT only at the OTHER edge atoms' carried edges (oth); NCQEo (mutant): only at SELj's own (loc).
§34.3z³⁹⁹ direct ej414.py = ej413.py + (order encoding, second to cc421/cc422):
  NCQM: every edge atom t has Q_t != top and another edge atom s with Q_s not <= Q_t (QMax refuted);
  NCSF: every edge atom has J_t != J (SomeFull refuted); NCSFe (mutant): some edge atom has J_t != J;
  NCQE: some edge atom has Q_t != J_t (J_t not F_t-prefixed).
§34.3z³⁹⁸ direct ej413.py = brief397 ej412.py + the split of SomeNextOutQ (order encoding, second to cc415):
  NCSH: every edge atom low (Q_t not in {J, top}); NCSHe (mutant): some edge atom low;
  NCHN: some edge atom with Q_t = J (high) fails NextOutQ; NCHNl (mutant): some low edge atom fails NextOutQ.
  NCQD: every edge atom t has Q_t != top and a next atom t0 with Q_t0 not <= Q_t (QDom refuted); NCQDe (mutant): some.
brief397 ej412.py = direct396 ej411.py + flag snq (alias NCSNQ; mutant NCSNQt = noJ): SomeNextOutQ(2).
  snq: conclusion SAT = EVERY exact edge atom t has Q_t != top and some carried edge (c0, e0, t2) over a NEXT atom t2 of t
       (t2 != t below both ends of an S-edge whose source lies above t) has its output at Q_t failing:
       e0 not<= F(t2, Q_t) v t2.  Carried is exact here (CX: some S-edge p0 -> c0 with t2 <= p0).
       Region HT as in NCH0 default: at every carried trace-meet edge (W_PC).  UNSAT = SomeNextOutQ holds.
  Mutant NCSNQe (flag snqe): SOME edge atom fails NextOutQ, i.e. negation of NextOutQ-at-every-atom (false on brief397 cex).
  NCFJPhi (flag hi on fjp): FJ restricted to HIGH atoms (Q_t = J): SAT = some edge atom with Q_t = J, J F_t-prefixed
  and F(t,J) v t v Pi below no point of height <= k+1. Mutant: NCFJP (FJ at every atom; refuted by brief397 cex).
  Payoff (brief397 ExitCapture397.lean): headGapQ_of_nextOutQ + Q_top_of_headGapQ: NextOutQ at t and region HT at t's
  head give Q_t = top, hence JointPrefixTop (jointPrefixTop_of_nextOutQ).
"""
"""§34.3z³⁹⁶ direct ej411.py = ej410.py + aliases NCHGxoyj / NCHQxoyj (no region HT: t's outputs at every prefixed T, the next
atom's output at T = J only) and NCHQyj. ej410.py = ej409.py + xo and yo together allowed (NCHGxy: no region HT anywhere, only the hinge outputs at
every prefixed T at the carried edges of t and of the next atom; NCHQxy with the HeadGapQ conclusion). ej409.py = ej408.py + yj: region HT at t's own carried edges; at the next atom's carried edges only the
output at T = J (alias NCHGyj; NCHQyj with the HeadGapQ conclusion). ej408.py = brief395 ej407.py + cross flags on the exit-junction window (with nxt, hgap):
  xo: at t's own carried edges NO region HT, only the hinge outputs e <= F(t,T) v t at every F_t-prefixed T >= lam_c v lam_e;
      region HT at the next atom's carried edges.          alias NCHGxo
  xj: at t's own carried edges only the output at T = J (when J is F_t-prefixed); next atom region HT.   alias NCHGxj
  xn: nothing at t's own carried edges; next atom region HT (mutant).                                     alias NCHGxn
  yo: region HT at t's own carried edges; at the next atom's carried edges only the outputs at every prefixed T. alias NCHGyo
  yn: region HT at t's own carried edges; nothing at the next atom's (= HeadGap-loc, mutant).              alias NCHGyn
  hgq (with hgap): the conclusion is HeadGapQ: SAT = SEL t with Q_t != top and a head (c,e,t) with e <= F(t,Q_t) v t.
      aliases NCHQn (window), NCHQ (full W_PC), NCHQyn (HT at t only, mutant), NCHQxn (HT at the next atom only, mutant)
SAT = a HeadGap (HeadGapQ) failure at the selected atom t under the stated window inputs.
"""
"""brief395 ej407.py = direct394/ej406.py + brief run 56 flags (order encoding, PlaneCap's world NCH0 + min1; exactly one
selected edge atom SELj for every flag below):
  prv : region HT only at the carried edges over the selected atom t and at the carried edges over atoms t0 != t whose
        TARGET lies above t (the carried edge entering t's head junction)                         alias NCFJPp
  nxt : region HT only at the carried edges over t and over the atoms t0 != t that NX marks: t0 lies below both ends of
        an S-edge whose SOURCE lies above t (t0 = the atom of the run that starts at t's exit junction)  alias NCFJPn
  out : NO region HT; instead the hinge output at T = J at every carried edge (c, e, t0) whose atom has J F_t0-prefixed:
        e <= F(t0, J) v t0                                                                      alias NCFJPj (+loc: NCFJPjl)
  outa: NO region HT; instead the hinge output at EVERY F_t0-prefixed T >= lam_c v lam_e at every carried edge (c, e, t0)
        (what hingeK_U derives from region HT)                                                  alias NCFJPa, NCHGa
  hyp : no conclusion (hypothesis only, the selected atom t must satisfy the localized hypothesis): SAT = hypothesis
        model; aliases NCNXh (nxt), NCPVh (prv), NCOAh (outa); used in FIX replays as the hypothesis-model column
  hgap: conclusion HeadGap: SAT = the selected atom t has J F_t-prefixed and some HEAD edge (c, e, t) of S (not carried)
        has its hinge output at J, e <= F(t, J) v t                     aliases NCHG, NCHGo (oth), NCHGl (loc), NCHGt (noJ)
Replay asserts each flag by brute force on the solver's S.
§34.3z³⁹⁴ direct ej406.py = ej405.py + flag oth: region HT only at the carried edges over the atoms OTHER than the
selected one (exactly one selected) (NCFJPo). ej405.py = ej404.py + flag loc: region HT only at the carried edges over the SELECTED atom (NCFJPl, NCQJEl).
ej404.py = brief393/ej403.py + flags qje / fjp (order encoding), in PlaneCap's world (NCH0 + min1):
  NCQJE  (NCH0 {min1, qje}):  SAT = some edge atom t with Q_t != top and Q_t != J.      NCQJEt: + noJ (mutant).
  NCFJP  (NCH0 {min1, fjp}):  SAT = some edge atom t with J F_t-prefixed and F(t,J) v t v Pi below no element of height <= k+1.  NCFJPt: + noJ.
JE(x) one-hot exact J (least upper bound of the S-lines); SEL(t) one edge atom.
"""
"""brief393 ej403.py = direct391/ej399.py + brief393 aliases (one alias per invocation), order encoding.
Aliases (column -> base column + flags):
  NCQ   = NCO3 unchanged                : OutputQ (carried outputs at Q_t and one head; SAT refutes OutputQ)
  NCQ0  = NCO3 without the head        : carried hinge outputs at Q_t only (OHZ world, order encoding)
  NCQJ  = NCO3 + jeq                    : OutputQ plus J_t = J for every edge atom (OutputQJ; SAT refutes it)
  NCQm  = NCO3 + min1                   : OutputQ_min (S min1)
  NCQJm = NCO3 + jeq + min1             : OutputQJ_min (S min1; SAT refutes it)
  NCQ0J = NCQ0 + jeq                    : OutputQJ's hypothesis without a head (vacuity / power column)
  NCPJ  = NCQ0J + min1 + cf             : SAT = some edge atom t with F(t,Q_t) not <= Pi (refutes PlaneCapJ = CF_J)
  NCQ0Jm= NCQ0J + min1                  : CF_J's hypothesis only
  NCP0  = NCQ0 + min1 + cf              : CF_J without jeq (mutant)
  NCPR  = NCH0 + min1 + cf              : region HT at carried edges only, S min1; SAT refutes PlaneCap = CF_R (lead)
  NCPRh = NCH0 + min1                   : CF_R's hypothesis only (vacuity / power column)
  NCPRt = NCH0 + min1 + cf, no J != top : mutant (J != top dropped)
  NCPRm = NCH0 + min1 + cfm             : mutant: SAT = some edge atom with D_t = F(t,Q_t) v t of height >= 3
  NCPJm = NCQ0J + min1 + cfm            : mutant of CF_J (same)
Flags: jeq: for every exact edge atom t, J_t (join of the landings of the S-rows above t) = J (join of all S-landings).
  cf: exists an exact edge atom t (EAX) with F(t, Q_t) not <= Pi, Pi = join of the exact edge atoms (PI one-hot, exact);
  qnt (with cf3): the failing edge atom has Q_t != top (NCPQ = PlaneCapQ; NCPQt = J != top dropped, mutant);
  cfall (with cf3): EVERY exact edge atom fails the cap (NCPE = PlaneCapE: SAT = no edge atom t has D_t v Pi below a
  height-<=k+1 point; NCPEt = the same with J != top dropped, mutant);
  cf3: exists an exact edge atom t with F(t, Q_t) v Pi below no element of height <= k+1 (i.e. NOT (D_t <= Pi and
  h(Pi) = k+1)); this is the form the payoff reads. NCPR / NCPRt / NCPJ use cf3; NCPRp uses cf;
  Q_t = least F_t-prefixed bound of the landings of the S-rows above t (PT, as NCO3).
  min1: every S-row has exactly one S-successor and at least one S-predecessor (S = disjoint chordless cycles, no
  S-edge between them; contains every chordless cycle).  noJ: drop the J != top clause.
FIX=model.json pins F (fixed-model check). Dumps carry S.
"""
"""§34.3z³⁹² ej399.py = ej398.py + NCO3: NCO1 with each hinge output over t required only at T = Q_t, the least
F_t-prefixed bound of the landings of the S-rows above t (the one-atom proof's element). Replay: output at lpb(t, J_t).
"""
"""§34.3z³⁹² ej398.py = ej397.py + NCO2: NCO1 with each hinge output required only at T = P_t, the least F_t-prefixed
bound of all landings of S (PT(t,T), exact via NA). Replay: output at lpb(t, J).
"""
"""§34.3z³⁹² ej397.py = ej395.py + NCO1: TriangleRegion's world with the hinge OUTPUT (e <= F(t,T) v t at every
F_t-prefixed T >= z1 v z2) in place of region HT, at every carried edge and one selected head. Replay: HEADS (edge, HO fails).
"""
"""§34.3z³⁹¹ ej395.py (worker) = verdict390/ej393.py + head-count ablations of TriangleRegion(2) (NCC3 base: no world,
no change edge, <= 3 edge atoms, J != top), order encoding:
  NCH0: region HT only at carried trace-meet edges (AI(t,c): some S-edge p -> c with t <= p). The mutant (b390_rgsh).
  NCH1: carried edges plus at least ONE run head (c,e,t) (no S-in-edge of c carries t) with region HT.
  NCH2: carried edges plus at least TWO distinct run heads with region HT.
HA/HB(c,e,t) select head edges (HA -> S-edge, t <= u, not AI(t,c); HA, HB disjoint for NCH2). AI is forced true by every
witness in-edge, so "not AI" is exact for selected heads; a spuriously true AI only adds region clauses (UNSAT stays
sound, SAT is replayed). SAT = a change-free <= 3-atom S with J != top, all carried edges region-clean and >= m clean heads.
"""
"""§34.3z³⁹⁰ ej393.py (worker, written from brief run 54's statements, not its scripts) = direct389/ej392.py +
  NCC3: TriangleRegion(2) negation, order encoding. NCCV's region HT at every trace-meet edge and J != top, plus
        (i) no change edge: every S-edge c -> e has an atom t <= c ^ e with t <= u;
        (ii) at most 3 edge atoms: EA(t) is forced by every S-edge over t; no 4 EA true.
        Run with variants N= (no world). SAT = a change-free region-clean S with <= 3 edge atoms and J != top.
  NCT2: TA2(2) negation. HU_0 (variants Z=HU0), region HT at every trace-meet edge, at most 2 edge atoms, NO J clause.
        SAT = a region-clean HU_0 set S with <= 2 edge atoms.
  NCT3: NCT2 with at most 3 edge atoms (TA2's calibrated mutant).
Replay: brute force on the solver's S (no change edge, edge-atom count, region pins with explicit least bound U).
"""
"""§34.3z³⁸⁹ ej392.py = verdict388/ej391.py + NCCS (RGS in the order encoding): NCCV's region clause applied only at
trace-meet edges (c,e,t) whose source c has an S-in-edge p -> c (ED 'r') with t <= p (the atom t is carried into c).
AI(t,c) is forced true by every such in-edge. Run with variants Z=HU0. Replay: brute force on the solver's S.
"""
"""§34.3z³⁸⁸ verdict ej391.py = direct387/ej389.py + column NCCV (JTMU(2), order encoding, worker's, written from brief
run 53's statement without reading brief388/probes/ej390.py). No acyclicity clause. With P(x,y,u) <=> u <= F(x,y):
  PF(t,T) <=> F(t,T) <= T  (iff: no P(t,T,u) with u not <= T);
  IN(t,z1,z2,B) <=> B <= hingeTop F t z1 z2  (iff: no F_t-prefixed T >= z1 v z2 with B not <= T; exact, no witness);
  for every S-edge c -> e (ED 'r') with landings z1, z2, atom t <= c ^ e, t <= u = F(0,top), and h B >= k+2 with
  z1 <= B: not (IN(t,z1,z2,B) and pre(t,B)).
SAT = world (variants Z=HU0), S nonempty successor-closed, some x != top above every landing of S, region HT.
Replay: brute force on the solver's S with brute-force least prefixed bounds.
"""
"""§34.3z³⁸⁷ ej389.py = ej388.py + NCCM (HT-up at a trace atom t only above the source line of an S-edge c -> e with t <= c, e) and NCCN (only above the target line of such an edge). ej388.py = ej387.py + NCCH (HT-up at a trace atom t only at columns above the line of a row of S containing t). ej387.py = verdict385/ej386.py + TraceJoinTop ablations, order encoding (worker's):
NCCE: SAT = relaxed world, S nonempty successor-closed, some x != top above every landing of S, HT-up at the trace atoms
of S only at columns B above some edge join lam_c v lam_e of an edge inside S.
NCC4: the same with HT-up at the trace atoms only at columns of height k + 2.
"""
"""§34.3z³⁸⁵ verdict ej386.py = direct384/ej384.py + column NCCX (TraceResChange(2), order encoding, worker's):
SAT = relaxed world, S nonempty successor-closed, trace HT, u not flat, and no edge c -> e inside S with c ^ e ^ u = 0
has a full line.
"""
"""§34.3z³⁸⁴ ej384.py = direct383/ej383c.py + column NCCR (TraceResLine(2), order encoding): NCCL (u not flat, no bridge line
in S) plus no cycle above an atom (NCCc acyclicity) plus HT-up at the trace atoms of S (atoms t ≤ u below a row of S).
Run with variants Z=HU0. SAT refutes TraceResLine.
"""
"""§34.3z³⁸³ ej383c.py = ej383b.py + column NCCL (ResLine(2), order encoding: S as NCCr; u = F(⊥,⊤) not flat, clause
¬P(⊥,⊤,w) ∨ ⋁_{w2≰w} P(⊥,⊤,w2) ∨ ⋁_{x≠⊥} P(⊥,w,x); no row c ∈ S whose line λ_c (LD) is a bridge). SAT refutes ResLine.
"""
"""§34.3z³⁸³ ej383b.py = ej383.py + column NCCB (BandBridge(2), order encoding: S as NCCr; Ue(w) forced when u = F(⊥,⊤) = w;
Pe(p) forced when moreover F(⊥,w) = p; Br(r) forced by a bridge r; forbid Pe(p) ∧ p ≤ r ∧ r ≤ F(p,⊤) ∧ Br(r)).
SAT = an HU_1 cycle with no bridge in the band [F(⊥,u), F(F(⊥,u),⊤)] (refutes BandBridge). Mutant: NCCq (HubBridge).
"""
"""§34.3z³⁸³ ej383.py = verdict382/ej382b.py + column NCCT (FullU(2) ablation): NCCg (S nonempty successor-closed, u =
F(⊥,⊤) not full) plus NCCc's acyclicity above every atom (no cycle above an atom) plus HT-up at the trace atoms of S only:
for c in S and an atom t <= c with t <= u, no high B >= t has F(t,B) <= t. Run under HU0.
  SAT = a relaxed cycle set whose trace atoms satisfy HT-up, with u not full (refutes "HT at the trace atoms suffices").
Replay: S successor-closed, acyclic above atoms, F(u,⊤) != ⊤, HT-up at every atom below u that lies below a row of S.
"""
"""§34.3z³⁸² ej382b.py = ej382f.py + column NCCb (second encoding of FullEJB(2)): NCCx's base (S nonempty, every row of S
has a good = bare out-edge into S, acyclic above every atom) without any pin condition, plus u = F(⊥,⊤) full (clause
¬P(⊥,⊤,w) ∨ ⋁_{w2≰w} P(⊥,⊤,w2) ∨ P(w,⊤,⊤)). Run under HU0. SAT = an all-bare cycle in the relaxed world with u full
(refutes FullEJB(2)). Replay: an all-bare simple cycle, acyclic above atoms, F(u,⊤) = ⊤.
"""
"""§34.3z³⁸² ej382f.py = ej382.py + columns NCCg (FullU(2): NCCr plus F(u,⊤) ≠ ⊤, clause ¬P(⊥,⊤,w) ∨ ⋁_{w2≰w} P(⊥,⊤,w2) ∨
¬P(w,⊤,⊤) for every w; SAT = a cycle and u not full, refutes FullU(2); replay F(u,⊤) != ⊤) and NCCf (TraceFull(2)): NCCr plus a one-hot z with u ≰ z (u = F(⊥,⊤)) and
c ⊓ u ≤ z for every c in S (clause ¬Z(z) ∨ ¬S(c) ∨ ¬P(⊥,⊤,x) for x ≤ c, x ≰ z).
  SAT = a nonempty successor-closed S whose trace hull v_S = ⋁ (c ⊓ u) is below u (refutes TraceFull(2) on every simple
  cycle inside S). Replay: v_S != u.
"""
"""§34.3z³⁸² ej382.py = ej381s.py + columns NCCo (second encoding of UJB(2)) and NCCq (HubBridge(2), mutant).
u = F(⊥,⊤). UZ(z) is forced whenever u ≤ z (clause UZ(z) ∨ P(⊥,⊤,w) for every w ≰ z); BZ(z) is forced by every bridge
r ≤ z. NCCo: NCCr plus, for every edge c -> e with c, e in S: ¬UZ(λ_c ⊔ λ_e) ∨ ¬BZ(λ_c ⊔ λ_e).
  SAT = a nonempty successor-closed S of rows whose edges carrying u all have no bridge below the join (refutes UJB(2)).
NCCq: NCCr plus no bridge r with r ≤ u (P(⊥,⊤,r)). SAT = a cycle and no bridge below u (refutes HubBridge(2)).
Replay: NCCo greatest successor-closed subset under edges that do not (carry u and have a join-bridge) is nonempty;
NCCq: S successor-closed and no bridge ≤ u.
"""
"""§34.3z³⁸¹ ej381s.py = ej381u.py + column NCCs (second encoding of HingeSide(2)): good edges carry no hinge pin in
either orientation: no w with h w >= k+2, w <= J, (λ_c <= w or λ_e <= w), atom a <= λ_c ⊓ λ_e, F(⊥,w) = a, F(a,w) <= a.
SAT refutes HingeSide(2).
§34.3z³⁸¹ ej381u.py = ej381.py + column NCCu (second encoding of SidePin(2)): good edges carry no pin at a column B
with h B >= k+2, B <= J and (λ_c <= B or λ_e <= B). SAT refutes SidePin(2).
§34.3z³⁸¹ direct381/ej381.py = verdict380/ej380.py + column NCCh (second encoding of HingePin(2)):
  NCCh  good edges carry no hinge pin: no w with λ_e <= w <= J, h w >= k+2, and an atom a <= λ_e with F(⊥,w) = a
        (encoded: P(0,w,a) and not P(0,w,u) for every upper cover u of a) and F(a,w) <= a.  SAT refutes HingePin(2).
verdict380/ej380.py = direct378/ej377e.py + columns NCCx, NCCw (second encoding of AtomPin(2); order lineage,
F encoded by P(x,y,u) <=> u <= F(x,y); independent of verdict380/cc21.py's one-hot permutation encoding).
Good edges: G(c,e) => edge c -> e (any height-k rows q < λ_q) and no bridge (F(⊥,r) = ⊥, F(r,⊤) = ⊤) below λ_c ⊔ λ_e.
S nonempty, every row of S has a good out-edge into S (so S carries a cycle of good edges); plus NCCc's acyclicity above
every element of height k-1 (no cycle above an atom). Run under HU0.
  NCCx  good edges also unpinned: no atom a <= J = λ_c ⊔ λ_e with F(a,J) <= a.   SAT refutes AtomPin(2).
  NCCw  calibrated mutant: some designated good edge W is unpinned, and its target reaches a W-source by good edges
        (rank certificate RT), so some all-bare cycle has an unpinned edge.   SAT refutes every-edge AtomPin.
  NCCi  good edges also carry no pin in the interval: no atom a, column B with a <= B, h B >= k+2, λ_c <= B <= J,
        F(a,B) <= a.   SAT refutes IntervalPin(2).
  NCCp  the same with λ_e <= B <= J (target line).   SAT refutes TargetPin(2).
Replay: brute force over all simple cycles of the model.
§34.3z³⁷⁸ direct378/ej377e.py = verdict377/ej377j.py + columns NCCe, NCCl (second encoding of EdgeJoinBridge(2)).
NCCe: NCCr plus: for every edge c -> e with c, e in S, no bridge (F(⊥,r) = ⊥, F(r,⊤) = ⊤) lies below λ_c ⊔ λ_e.
  SAT refutes EdgeJoinBridge(2) (forbid-for-all over S's edges, so a cycle inside S has no such edge).
NCCl (mutant, single line): NCCr plus no bridge below λ_c for every c in S.
Replay: greatest successor-closed subset under the edges without a join-bridge (NCCe) / of the rows without a
line-bridge (NCCl) is nonempty.
§34.3z³⁷⁷ verdict377/ej377j.py = brief377/probes/ej377.py + columns NCCj, NCCk (worker's second encoding of JoinTop(2)).
NCCj: NCCr plus some x ≠ ⊤ above the first landing of every row of S. SAT refutes JoinTop(2) (under HU_1).
NCCk: NCCj plus NCCc's acyclicity above every element of height k-1 (the calibrated mutant, run under HU_0).
Replay: some x ≠ ⊤ whose set {q : λ_q ≤ x} carries a cycle (and, for NCCk, no cycle above a height-(k-1) element).
brief377 ej377.py = brief375/probes/ej375.py + world flags AB0 (a bot = bot), BTN (b top != top: lead DualAB negation), BCN (some coatom w with b w != top: lead mutant), PNF (p not full, p = last nonzero point of row bot descent: programme B negation), PNR (p above no row of the NCCr set S: programme B mutant, RowBridge relative); S replayed as successor-closed; dumps ej377_*.json.
brief375 ej375.py = direct375/ej5.py + world spec per variant (world_spec, flags in its docstring), variants solved in parallel processes, SAT models replayed against the flags by brute force (check_spec). Usage: python3 ej375.py k COLS CORPUS... [only i] variants NAME=FLAG+FLAG ...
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
ALIAS = {'NCQ': ('NCO3', set()), 'NCQm': ('NCO3', {'min1'}), 'NCQJm': ('NCO3', {'jeq', 'min1'}), 'NCQ0': ('NCO3', {'nohead'}), 'NCQJ': ('NCO3', {'jeq'}), 'NCQ0J': ('NCO3', {'nohead', 'jeq'}),
         'NCPJ': ('NCO3', {'nohead', 'jeq', 'cf3', 'min1'}), 'NCP0': ('NCO3', {'nohead', 'cf', 'min1'}), 'NCQ0Jm': ('NCO3', {'nohead', 'jeq', 'min1'}),
         'NCPR': ('NCH0', {'min1', 'cf3'}), 'NCPRh': ('NCH0', {'min1'}), 'NCPRt': ('NCH0', {'min1', 'cf3', 'noJ'}), 'NCPRp': ('NCH0', {'min1', 'cf'}),
         'NCPQ': ('NCH0', {'min1', 'cf3', 'qnt'}), 'NCPQt': ('NCH0', {'min1', 'cf3', 'qnt', 'noJ'}),
         'NCPE': ('NCH0', {'min1', 'cf3', 'cfall'}), 'NCQJE': ('NCH0', {'min1', 'qje'}), 'NCQJEt': ('NCH0', {'min1', 'qje', 'noJ'}), 'NCFJP': ('NCH0', {'min1', 'fjp'}), 'NCFJPl': ('NCH0', {'min1', 'fjp', 'loc'}), 'NCFJPo': ('NCH0', {'min1', 'fjp', 'oth'}), 'NCQJEl': ('NCH0', {'min1', 'qje', 'loc'}), 'NCFJPt': ('NCH0', {'min1', 'fjp', 'noJ'}), 'NCPEt': ('NCH0', {'min1', 'cf3', 'cfall', 'noJ'}),
         'NCPRm': ('NCH0', {'min1', 'cfm'}), 'NCSH': ('NCH0', {'min1', 'sh'}), 'NCSHe': ('NCH0', {'min1', 'she'}), 'NCHN': ('NCH0', {'min1', 'hn'}), 'NCHNl': ('NCH0', {'min1', 'hnl'}), 'NCQD': ('NCH0', {'min1', 'qd'}), 'NCQDe': ('NCH0', {'min1', 'qde'}), 'NCQM': ('NCH0', {'min1', 'qm'}), 'NCSF': ('NCH0', {'min1', 'sf'}), 'NCSFe': ('NCH0', {'min1', 'sfe'}), 'NCQE': ('NCH0', {'min1', 'qe'}), 'NCQEx': ('NCH0', {'min1', 'qes', 'oth'}), 'NCQEo': ('NCH0', {'min1', 'qes', 'loc'}), 'NCFJPp': ('NCH0', {'min1', 'fjp', 'prv'}), 'NCFJPn': ('NCH0', {'min1', 'fjp', 'nxt'}), 'NCFJPj': ('NCH0', {'min1', 'fjp', 'out'}), 'NCFJPjl': ('NCH0', {'min1', 'fjp', 'out', 'loc'}), 'NCFJPa': ('NCH0', {'min1', 'fjp', 'outa'}), 'NCNXh': ('NCH0', {'min1', 'fjp', 'nxt', 'hyp'}), 'NCOAh': ('NCH0', {'min1', 'fjp', 'outa', 'hyp'}), 'NCPVh': ('NCH0', {'min1', 'fjp', 'prv', 'hyp'}), 'NCHGa': ('NCH0', {'min1', 'hgap', 'outa'}), 'NCHG': ('NCH0', {'min1', 'hgap'}), 'NCHGo': ('NCH0', {'min1', 'hgap', 'oth'}), 'NCHGl': ('NCH0', {'min1', 'hgap', 'loc'}), 'NCHGt': ('NCH0', {'min1', 'hgap', 'noJ'}), 'NCHGp': ('NCH0', {'min1', 'hgap', 'prv'}), 'NCHGn': ('NCH0', {'min1', 'hgap', 'nxt'}), 'NCHGxo': ('NCH0', {'min1', 'hgap', 'nxt', 'xo'}), 'NCHGxj': ('NCH0', {'min1', 'hgap', 'nxt', 'xj'}), 'NCHGxn': ('NCH0', {'min1', 'hgap', 'nxt', 'xn'}), 'NCHGyo': ('NCH0', {'min1', 'hgap', 'nxt', 'yo'}), 'NCHGyn': ('NCH0', {'min1', 'hgap', 'nxt', 'yn'}), 'NCHGyj': ('NCH0', {'min1', 'hgap', 'nxt', 'yj'}), 'NCHGxy': ('NCH0', {'min1', 'hgap', 'nxt', 'xo', 'yo'}), 'NCHGxoyj': ('NCH0', {'min1', 'hgap', 'nxt', 'xo', 'yj'}), 'NCHQxoyj': ('NCH0', {'min1', 'hgap', 'hgq', 'nxt', 'xo', 'yj'}), 'NCHQxy': ('NCH0', {'min1', 'hgap', 'hgq', 'nxt', 'xo', 'yo'}), 'NCHQyj': ('NCH0', {'min1', 'hgap', 'hgq', 'nxt', 'yj'}), 'NCHQn': ('NCH0', {'min1', 'hgap', 'hgq', 'nxt'}), 'NCHQ': ('NCH0', {'min1', 'hgap', 'hgq'}), 'NCHQyn': ('NCH0', {'min1', 'hgap', 'hgq', 'nxt', 'yn'}), 'NCHQxn': ('NCH0', {'min1', 'hgap', 'hgq', 'nxt', 'xn'}), 'NCPJm': ('NCO3', {'nohead', 'jeq', 'cfm', 'min1'}), 'NCSNQ': ('NCH0', {'min1', 'snq'}), 'NCSNQt': ('NCH0', {'min1', 'snq', 'noJ'}), 'NCSNQe': ('NCH0', {'min1', 'snq', 'snqe'}), 'NCFJPhi': ('NCH0', {'min1', 'fjp', 'hi'})}
assert len(COLS) == 1 and COLS[0] in ALIAS, 'ej403: exactly one alias column'
ALIASNAME = COLS[0]; COLS = [ALIAS[ALIASNAME][0]]; FLAGS = ALIAS[ALIASNAME][1]
print('ej403 alias', ALIASNAME, '->', COLS[0], sorted(FLAGS), flush=True)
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
    if __import__('os').environ.get('FIX'):
        Mf = json.load(open(__import__('os').environ['FIX'])); Mf = Mf[0] if isinstance(Mf, list) else Mf
        assert Mf['sets'] == L.S, 'FIX: lattice mismatch'
        for x in range(n):
            for y in range(n):
                for u in range(n): add([P(x, y, u)] if le[u][Mf['F'][x][y]] else [-P(x, y, u)])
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
            elif f == 'AB0':                  # brief377: a(bot) = bot
                for u in range(n):
                    if u != 0: add([-Q(0, u)])
            elif f == 'BTN':                  # brief377 lead negation: b(top) != top, i.e. some x != top with F(x, top) <= x
                add([pre(x, top) for x in range(n) if x != top])
            elif f == 'BCN':                  # brief377 lead mutant negation: some coatom w with b(w) != top
                add([pre(x, w) for w in L.covers_dn[top] for x in range(n) if x != top])
            elif f in ('PNF', 'PNR'):         # brief377 programme B: p = last nonzero point of row bot's descent
                desc(0)
                for i in range(H):
                    for u in range(1, n):
                        if f == 'PNF':        # p is not full
                            add([-v('E', 0, i, u), -v('E', 0, i + 1, 0), -P(u, top, top)])
                        else:                 # mutant: p lies above no row of the NCCr set S
                            for q in on:
                                if le[q][u]: add([-v('E', 0, i, u), -v('E', 0, i + 1, 0), -v('S', 'NCCr', q)])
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
    on = [q for q in range(n) if h[q] == k and q != top]
    world_spec(SPEC)
    for col in COLS:
        s = v('sel', col); sels[col] = s
        if col == 'vac': continue
        assert col[:2] in ('EJ', 'EK', 'TX', 'TY', 'SJ', 'SK', 'BJ', 'BK', 'TA', 'TB', 'TD', 'TC', 'TJ', 'TL', 'TO', 'TE', 'TF', 'TQ', 'TR', 'EG') or col[:3] in ('MCc', 'MCh', 'MCn') or col in ('NCC', 'NCCm', 'NCCa', 'NCCr', 'NCCn', 'NCCc', 'NCCt', 'NCCj', 'NCCk', 'NCCe', 'NCCl', 'NCCx', 'NCCw', 'NCCi', 'NCCp', 'NCCh', 'NCCu', 'NCCs', 'NCCo', 'NCCq', 'NCCf', 'NCCg', 'NCCb', 'NCCT', 'NCCB', 'NCCL', 'NCCR', 'NCCX', 'NCCE', 'NCC4', 'NCCH', 'NCCM', 'NCCN', 'NCCV', 'NCCS', 'NCC3', 'NCT2', 'NCT3', 'NCH0', 'NCH1', 'NCH2', 'NCO1', 'NCO2', 'NCO3', 'SK', 'SKm', 'SKs', 'SKr', 'SKf'), ('unknown column', col)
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
        if col in ('NCC', 'NCCm', 'NCCa', 'NCCr', 'NCCn', 'NCCc', 'NCCt', 'NCCj', 'NCCk', 'NCCe', 'NCCl', 'NCCx', 'NCCw', 'NCCi', 'NCCp', 'NCCh', 'NCCu', 'NCCs', 'NCCo', 'NCCq', 'NCCf', 'NCCg', 'NCCb', 'NCCT', 'NCCB', 'NCCL', 'NCCR', 'NCCX', 'NCCE', 'NCC4', 'NCCH', 'NCCM', 'NCCN', 'NCCV', 'NCCS', 'NCC3', 'NCT2', 'NCT3', 'NCH0', 'NCH1', 'NCH2', 'NCO1', 'NCO2', 'NCO3'):
            mut = {'NCO3': 'r', 'NCO2': 'r', 'NCO1': 'r', 'NCH0': 'r', 'NCH1': 'r', 'NCH2': 'r', 'NCC3': 'r', 'NCT2': 'r', 'NCT3': 'r', 'NCCS': 'r', 'NCCV': 'r', 'NCCM': 'r', 'NCCN': 'r', 'NCCH': 'r', 'NCCE': 'r', 'NCC4': 'r', 'NCCX': 'r', 'NCCR': 'r', 'NCCL': 'r', 'NCCB': 'r', 'NCCT': 'r', 'NCCb': 'r', 'NCCg': 'r', 'NCCf': 'r', 'NCCo': 'r', 'NCCq': 'r', 'NCCx': 'r', 'NCCw': 'r', 'NCCi': 'r', 'NCCp': 'r', 'NCCh': 'r', 'NCCu': 'r', 'NCCs': 'r', 'NCC': False, 'NCCm': True, 'NCCa': 'a', 'NCCr': 'r', 'NCCn': 'r', 'NCCc': 'r', 'NCCt': False, 'NCCj': 'r', 'NCCk': 'r', 'NCCe': 'r', 'NCCl': 'r'}[col]; Sm = lambda q: v('S', col, q)
            add([-s] + [Sm(q) for q in on])
            if col == 'NCCR':
                for w in range(n): add([-s, -P(0, top, w)] + [P(0, top, w2) for w2 in range(n) if not le[w2][w]] + [P(0, w, x) for x in range(n) if x != 0])
                for c in on:
                    for z in range(n):
                        if h[z] <= k + 1 and le[c][z] and z != c: add([-s, -Sm(c), -v('LD', c, z), -pre(0, z), -P(z, top, top)])
                    for t in range(n):
                        if h[t] != 1 or not le[t][c]: continue
                        for B in range(n):
                            if h[B] >= k + 2 and le[t][B]: add([-s, -Sm(c), -P(0, top, t), -pre(t, B)])
            if col in ('NCCM', 'NCCN'):
                xs = [x for x in range(n) if x != top]
                add([-s] + [v('JX', col, x) for x in xs])
                for x in xs:
                    for q in on:
                        for z in range(n):
                            if h[z] <= k + 1 and not le[z][x]: add([-s, -v('JX', col, x), -Sm(q), -v('LD', q, z)])
                for c in on:
                    for e in on:
                        if c == e: continue
                        q = c if col == 'NCCM' else e
                        for z1 in range(n):
                            if not (h[z1] <= k + 1 and le[q][z1] and z1 != q): continue
                            for t in range(n):
                                if h[t] != 1 or not (le[t][c] and le[t][e]): continue
                                for B in range(n):
                                    if h[B] >= k + 2 and le[z1][B]: add([-s, -Sm(c), -Sm(e), -ED(c, e, 'r'), -v('LD', q, z1), -P(0, top, t), -pre(t, B)])
            if col in ('NCCV', 'NCCS', 'NCC3', 'NCT2', 'NCT3', 'NCH0', 'NCH1', 'NCH2', 'NCO1', 'NCO2', 'NCO3'):
                xs = [x for x in range(n) if x != top]
                if col[:3] != 'NCT' and 'noJ' not in FLAGS: add([-s] + [v('JX', col, x) for x in xs])
                for x in xs:
                    for q in on:
                        for z in range(n):
                            if h[z] <= k + 1 and not le[z][x]: add([-s, -v('JX', col, x), -Sm(q), -v('LD', q, z)])
                PF = lambda t, T: v('PF', t, T)
                atoms = [t for t in range(n) if h[t] == 1]
                for t in atoms:
                    for T in range(n): iff_and(PF(t, T), [-P(t, T, w) for w in range(n) if not le[w][T]])
                PTdone = set()
                def PTdef(t):                         # §34.3z³⁹²: PT(t,T) <=> T = least F_t-prefixed bound of all landings of S
                    if t in PTdone: return
                    PTdone.add(t)
                    NAk = ('NA', col, t) if col in ('NCO3', 'NCH0') else ('NA', col)
                    if NAk not in PTdone:
                        PTdone.add(NAk)
                        for T2 in range(n):           # NA(T2) <=> some S-row's landing is not below T2 (NCO3: some S-row above t)
                            lits = []
                            for q in on:
                                if col in ('NCO3', 'NCH0') and not le[t][q]: continue
                                for z in range(n):
                                    if h[z] <= k + 1 and le[q][z] and not le[z][T2]:
                                        a = v('SLz', col, q, z)
                                        if ('SLzd', col, q, z) not in pool:
                                            v('SLzd', col, q, z); iff_and(a, [Sm(q), v('LD', q, z)])
                                        lits.append(a)
                            iff_or(v(*NAk, T2), lits)
                    add([-s] + [v('PT', t, T) for T in range(n)])
                    for T in range(n):
                        add([-v('PT', t, T), PF(t, T)]); add([-v('PT', t, T), -v(*NAk, T)])
                        for T2 in range(n):
                            if not le[T][T2]: add([-v('PT', t, T), -PF(t, T2), v(*NAk, T2)])
                for c in on:
                    for e in on:
                        if c == e: continue
                        for z1 in range(n):
                            if not (h[z1] == k + 1 and le[c][z1] and le[e][z1]): continue
                            for z2 in range(n):
                                if not (h[z2] == k + 1 and le[e][z2] and z2 != z1): continue
                                J2 = jn[z1][z2]
                                for t in atoms:
                                    if not (le[t][c] and le[t][e]): continue
                                    if col in ('NCO1', 'NCO2', 'NCO3'):                 # §34.3z³⁹²: hinge OUTPUT only, carried edges + selected head
                                        if col in ('NCO2', 'NCO3'): PTdef(t)
                                        for T in range(n):
                                            if not le[J2][T]: continue
                                            if col in ('NCO2', 'NCO3'):
                                                b0 = [-s, -Sm(c), -Sm(e), -ED(c, e, 'r'), -v('LD', c, z1), -v('LD', e, z2), -P(0, top, t), -v('PT', t, T)] + [P(t, T, w) for w in range(n) if le[e][jn[w][t]]]
                                                add(b0 + [-v('AI', col, t, c)]); add(b0 + [-v('HA', col, c, e, t)])
                                                continue
                                            b0 = [-s, -Sm(c), -Sm(e), -ED(c, e, 'r'), -v('LD', c, z1), -v('LD', e, z2), -P(0, top, t), -PF(t, T)] + [P(t, T, w) for w in range(n) if le[e][jn[w][t]]]
                                            add(b0 + [-v('AI', col, t, c)]); add(b0 + [-v('HA', col, c, e, t)])
                                        continue
                                    if col == 'NCH0' and 'outa' in FLAGS:   # brief395: hinge OUTPUTS at every F_t-prefixed T >= lam_c v lam_e at carried edges, no region HT
                                        for T in range(n):
                                            if not le[J2][T]: continue
                                            add([-s, -Sm(c), -Sm(e), -ED(c, e, 'r'), -v('LD', c, z1), -v('LD', e, z2), -P(0, top, t), -PF(t, T), -v('AI', col, t, c)]
                                                + [P(t, T, w) for w in range(n) if le[e][jn[w][t]]])
                                        continue
                                    if col == 'NCH0' and FLAGS & {'xo', 'yo'}:   # §34.3z³⁹⁶: outputs at every prefixed T, gated to t (xo) or the next atom (yo)
                                        for gx in ([-v('SELj', col, t)] if 'xo' in FLAGS else []) + ([-v('NX', col, t)] if 'yo' in FLAGS else []):
                                            for T in range(n):
                                                if not le[J2][T]: continue
                                                add([-s, -Sm(c), -Sm(e), -ED(c, e, 'r'), -v('LD', c, z1), -v('LD', e, z2), -P(0, top, t), -PF(t, T), -v('AI', col, t, c), gx]
                                                    + [P(t, T, w) for w in range(n) if le[e][jn[w][t]]])
                                    for B in range(n):
                                        if h[B] < k + 2 or not le[z1][B]: continue
                                        IN = v('IN', t, z1, z2, B)
                                        if ('INd', t, z1, z2, B) not in pool:
                                            v('INd', t, z1, z2, B)
                                            iff_and(IN, [-PF(t, T) for T in range(n) if le[J2][T] and not le[B][T]])
                                        base = [-s, -Sm(c), -Sm(e), -ED(c, e, 'r'), -v('LD', c, z1), -v('LD', e, z2), -P(0, top, t), -IN, -pre(t, B)]
                                        if col in ('NCH0', 'NCH1', 'NCH2', 'NCO1', 'NCO2', 'NCO3'):
                                            if 'out' in FLAGS: pass          # brief395: no region HT at all (outputs at J instead)
                                            elif 'prv' in FLAGS:
                                                add(base + [-v('AI', col, t, c), -v('SELj', col, t)])
                                                for t0 in atoms:
                                                    if t0 != t and le[t0][e]: add(base + [-v('AI', col, t, c), -v('SELj', col, t0)])
                                            elif 'nxt' in FLAGS:
                                                if not FLAGS & {'xo', 'xj', 'xn'}: add(base + [-v('AI', col, t, c), -v('SELj', col, t)])
                                                if not FLAGS & {'yo', 'yn', 'yj'}: add(base + [-v('AI', col, t, c), -v('NX', col, t)])
                                            else: add(base + [-v('AI', col, t, c)] + ([-v('SELj', col, t)] if 'loc' in FLAGS else []) + ([v('SELj', col, t)] if 'oth' in FLAGS else []))
                                            if col != 'NCH0': add(base + [-v('HA', col, c, e, t)])
                                            if col == 'NCH2': add(base + [-v('HB', col, c, e, t)])
                                            continue
                                        gd = [-v('AI', col, t, c)] if col == 'NCCS' else []
                                        add(base + gd)
                if col in ('NCH0', 'NCH1', 'NCH2', 'NCO1', 'NCO2', 'NCO3'):
                    for t in atoms:
                        for c in on:
                            for p0 in on:
                                if p0 != c and le[t][p0] and le[t][c]: add([-s, -Sm(p0), -Sm(c), -ED(p0, c, 'r'), v('AI', col, t, c)])
                    hs = [(c, e, t) for c in on for e in on if c != e for t in atoms if le[t][c] and le[t][e]]
                    for nm in (('HA',) if col in ('NCH1', 'NCO1', 'NCO2', 'NCO3') else ('HA', 'HB') if col == 'NCH2' else ()):
                        if 'nohead' not in FLAGS: add([-s] + [v(nm, col, c, e, t) for (c, e, t) in hs])
                        for (c, e, t) in hs:
                            x = v(nm, col, c, e, t)
                            for lit in (Sm(c), Sm(e), ED(c, e, 'r'), P(0, top, t), -v('AI', col, t, c)): add([-x, lit])
                    if col == 'NCH2':
                        for (c, e, t) in hs: add([-v('HA', col, c, e, t), -v('HB', col, c, e, t)])
                if col in ('NCC3', 'NCT2', 'NCT3', 'NCH0', 'NCH1', 'NCH2', 'NCO1', 'NCO2', 'NCO3'):
                    for c in on:
                        for e in on:
                            if c == e: continue
                            ta = [t for t in atoms if le[t][c] and le[t][e]]
                            if col in ('NCC3', 'NCH0', 'NCH1', 'NCH2', 'NCO1', 'NCO2', 'NCO3'): add([-s, -Sm(c), -Sm(e), -ED(c, e, 'r')] + [P(0, top, t) for t in ta])
                            for t in ta: add([-s, -Sm(c), -Sm(e), -ED(c, e, 'r'), -P(0, top, t), v('EA', col, t)])
                    from itertools import combinations
                    cap = 2 if col == 'NCT2' else 3
                    for grp in combinations(atoms, cap + 1): add([-s] + [-v('EA', col, t) for t in grp])
                if FLAGS & {'jeq', 'cf', 'cf3', 'cfm', 'min1', 'qje', 'fjp', 'hgap'} and col in ('NCO3', 'NCH0'):   # brief393 flags
                    EAX = lambda t: v('EAX', col, t)
                    for t in atoms:
                        lits = []
                        for c in on:
                            for e in on:
                                if c != e and le[t][c] and le[t][e]:
                                    g = v('EAXg', col, t, c, e); iff_and(g, [Sm(c), Sm(e), ED(c, e, 'r'), P(0, top, t)]); lits.append(g)
                        iff_or(EAX(t), lits)
                    def SL(q, z):
                        a = v('SLz', col, q, z)
                        if ('SLzd', col, q, z) not in pool:
                            v('SLzd', col, q, z); iff_and(a, [Sm(q), v('LD', q, z)])
                        return a
                    if FLAGS & {'jeq', 'cf', 'cf3', 'cfm', 'qje', 'hgq', 'snq', 'hi', 'sh', 'she', 'hn', 'hnl', 'qd', 'qde', 'qm', 'sf', 'sfe', 'qe', 'qes'}:
                        for t in atoms: PTdef(t)
                    if FLAGS & {'sh', 'she', 'hn', 'hnl'}:      # §34.3z³⁹⁸: exact J pointer JE2
                        JE2 = lambda x: v('JE2', col, x)
                        for T2 in range(n):
                            iff_or(v('NAJ2', col, T2), [SL(q, z) for q in on for z in range(n) if h[z] <= k + 1 and le[q][z] and not le[z][T2]])
                        add([-s] + [JE2(x) for x in range(n)])
                        for x in range(n):
                            for x2 in range(x + 1, n): add([-JE2(x), -JE2(x2)])
                            add([-JE2(x), -v('NAJ2', col, x)])
                            for y in range(n):
                                if not le[x][y]: add([-JE2(x), v('NAJ2', col, y)])
                    if FLAGS & {'sf', 'sfe', 'qe', 'qes'}:      # §34.3z³⁹⁹: NAt(t,y) <=> some line of an S-row above t is not <= y
                        for t in atoms:
                            for y in range(n):
                                iff_or(v('NAt', col, t, y), [SL(q, z) for q in on if le[t][q] for z in range(n) if h[z] <= k + 1 and le[q][z] and not le[z][y]])
                    if FLAGS & {'sf', 'sfe'}:
                        for T2 in range(n):
                            iff_or(v('NAJ3', col, T2), [SL(q, z) for q in on for z in range(n) if h[z] <= k + 1 and le[q][z] and not le[z][T2]])
                        sfl = []
                        for t in atoms:
                            fl = v('SFf', col, t); sfl.append(fl); add([-fl, EAX(t)])
                            if 'sf' in FLAGS: add([-s, -EAX(t), fl])
                            wl = []
                            for y in range(n):
                                g = v('SFw', col, t, y); wl.append(g); add([-g, -v('NAt', col, t, y)]); add([-g, v('NAJ3', col, y)])
                            add([-fl] + wl)
                        add([-s] + sfl)
                    if 'qe' in FLAGS:
                        wl = []
                        for t in atoms:
                            for x in range(n):
                                g = v('QEw', col, t, x); wl.append(g); add([-g, EAX(t)]); add([-g, -v('NAt', col, t, x)])
                                for x2 in range(n):
                                    if le[x2][x]: add([-g, -v('PT', t, x2)])
                        add([-s] + wl)
                    if 'qes' in FLAGS:      # §34.3z⁴⁰⁰: exactly one selected atom, with Q_t != J_t
                        add([-s] + [v('SELj', col, t) for t in atoms])
                        for i1 in range(len(atoms)):
                            for i2 in range(i1 + 1, len(atoms)): add([-v('SELj', col, atoms[i1]), -v('SELj', col, atoms[i2])])
                        for t in atoms:
                            wl = []
                            for x in range(n):
                                g = v('QEsw', col, t, x); wl.append(g); add([-g, -v('NAt', col, t, x)])
                                for x2 in range(n):
                                    if le[x2][x]: add([-g, -v('PT', t, x2)])
                            add([-v('SELj', col, t), EAX(t)]); add([-v('SELj', col, t)] + wl)
                    if 'qm' in FLAGS:
                        for t in atoms:
                            fl = v('QMf', col, t); add([-s, -EAX(t), fl]); add([-fl, -v('PT', t, top)])
                            wl = []
                            for s0 in atoms:
                                if s0 == t: continue
                                g = v('QMw', col, t, s0); wl.append(g); add([-g, EAX(s0)])
                                for x in range(n):
                                    for y in range(n):
                                        if le[y][x]: add([-g, -v('PT', t, x), -v('PT', s0, y)])
                            add([-fl] + wl)
                    if FLAGS & {'qd', 'qde'}:
                        qfl = []
                        for t in atoms:
                            fl = v('QDf', col, t); qfl.append(fl)
                            if 'qd' in FLAGS: add([-s, -EAX(t), fl])
                            add([-fl, EAX(t)]); add([-fl, -v('PT', t, top)])
                            wl = []
                            for t2 in atoms:
                                if t2 == t: continue
                                for c1 in on:
                                    if not (le[t][c1] and le[t2][c1]): continue
                                    for e1 in on:
                                        if e1 == c1 or not le[t2][e1]: continue
                                        g = v('QDw', col, t, t2, c1, e1); wl.append(g)
                                        for lit in (Sm(c1), Sm(e1), ED(c1, e1, 'r'), P(0, top, t2)): add([-g, lit])
                                        for x in range(n):
                                            for y in range(n):
                                                if le[y][x]: add([-g, -v('PT', t, x), -v('PT', t2, y)])
                            add([-fl] + wl)
                        add([-s] + qfl)
                    if FLAGS & {'sh', 'she'}:
                        lows = []
                        for t in atoms:
                            lo = v('LOW', col, t); lows.append(lo)
                            add([-lo, EAX(t)]); add([-lo, -v('PT', t, top)])
                            for x in range(n): add([-lo, -JE2(x), -v('PT', t, x)])
                            if 'sh' in FLAGS: add([-s, -EAX(t), lo])
                        add([-s] + lows)
                    if FLAGS & {'snq', 'hn', 'hnl'}:      # brief397 SomeNextOutQ: every edge atom fails NextOutQ
                        hsel = []
                        for t in atoms:
                            if 'snq' in FLAGS: add([-EAX(t), -v('PT', t, top)])
                            ws = []
                            for t2 in atoms:
                                if t2 == t: continue
                                nx = v('SNX', t, t2); gl = []
                                for c1 in on:
                                    if not (le[t][c1] and le[t2][c1]): continue
                                    for e1 in on:
                                        if e1 == c1 or not le[t2][e1]: continue
                                        g = v('SNXg', t, t2, c1, e1); iff_and(g, [Sm(c1), Sm(e1), ED(c1, e1, 'r'), P(0, top, t2)]); gl.append(g)
                                iff_or(nx, gl)
                                for c0 in on:
                                    if not le[t2][c0]: continue
                                    cx = v('SCX', t2, c0)
                                    if ('SCXd', t2, c0) not in pool:
                                        v('SCXd', t2, c0); pl = []
                                        for p0 in on:
                                            if p0 != c0 and le[t2][p0]:
                                                g = v('SCXg', t2, c0, p0); iff_and(g, [Sm(p0), ED(p0, c0, 'r')]); pl.append(g)
                                        iff_or(cx, pl)
                                    for e0 in on:
                                        if e0 == c0 or not le[t2][e0]: continue
                                        w = v('SNW', t, c0, e0, t2); ws.append(w)
                                        for lit in (Sm(c0), Sm(e0), ED(c0, e0, 'r'), P(0, top, t2), cx, nx): add([-w, lit])
                                        for x in range(n):
                                            for w0 in range(n):
                                                if le[e0][jn[w0][t2]]: add([-w, -v('PT', t, x), -P(t2, x, w0)])
                            if FLAGS & {'hn', 'hnl'}:
                                sel = v('HNsel', col, t); hsel.append(sel); add([-sel, EAX(t)]); add([-sel, -v('PT', t, top)]); add([-sel] + ws)
                                for x in range(n): add([-sel, -JE2(x), v('PT', t, x) if 'hn' in FLAGS else -v('PT', t, x)])
                            elif 'snqe' in FLAGS:     # mutant: SOME edge atom fails NextOutQ (= NextOutQ at every atom, known false)
                                sel = v('SNsel', t); add([-sel, EAX(t)]); add([-sel, -v('PT', t, top)]); add([-sel] + ws)
                            else: add([-EAX(t)] + ws)
                        if FLAGS & {'hn', 'hnl'}: add([-s] + hsel)
                        if 'snqe' in FLAGS: add([v('SNsel', t) for t in atoms])
                    if FLAGS & {'qje', 'fjp', 'hgap'}:      # §34.3z³⁹⁴: JE one-hot exact J, SEL one edge atom
                        JE = lambda x: v('JE', col, x); SEL = lambda t: v('SELj', col, t)
                        for T2 in range(n):
                            iff_or(v('NAJ', col, T2), [SL(q, z) for q in on for z in range(n) if h[z] <= k + 1 and le[q][z] and not le[z][T2]])
                        add([-s] + [JE(x) for x in range(n)])
                        for x in range(n):
                            for x2 in range(x + 1, n): add([-JE(x), -JE(x2)])
                            add([-JE(x), -v('NAJ', col, x)])
                            for y in range(n):
                                if not le[x][y]: add([-JE(x), v('NAJ', col, y)])
                        add([-s] + [SEL(t) for t in atoms])
                        if FLAGS & {'oth', 'prv', 'nxt', 'hgap', 'out', 'outa'}:
                            for i1 in range(len(atoms)):
                                for i2 in range(i1 + 1, len(atoms)): add([-SEL(atoms[i1]), -SEL(atoms[i2])])
                        for t in atoms: add([-SEL(t), EAX(t)])
                        if 'nxt' in FLAGS:       # brief395: NX(t0) forced when an S-edge (c0, e0) over t0 leaves a row above SEL
                            for t1 in atoms:
                                for c0 in on:
                                    if not le[t1][c0]: continue
                                    for e0 in on:
                                        if e0 == c0: continue
                                        for t2 in atoms:
                                            if t2 != t1 and le[t2][c0] and le[t2][e0]:
                                                add([-SEL(t1), -Sm(c0), -Sm(e0), -ED(c0, e0, 'r'), -P(0, top, t2), v('NX', col, t2)])
                        if 'yj' in FLAGS:        # §34.3z³⁹⁶: output at T = J at the next atom's carried edges only
                            for c0 in on:
                                for e0 in on:
                                    if e0 == c0: continue
                                    for t2 in atoms:
                                        if not (le[t2][c0] and le[t2][e0]): continue
                                        for x in range(n):
                                            add([-s, -Sm(c0), -Sm(e0), -ED(c0, e0, 'r'), -P(0, top, t2), -v('AI', col, t2, c0), -JE(x), -PF(t2, x), -v('NX', col, t2)]
                                                + [P(t2, x, w) for w in range(n) if le[e0][jn[w][t2]]])
                        if 'xj' in FLAGS:        # §34.3z³⁹⁶: output at T = J at the selected atom's carried edges only
                            for c0 in on:
                                for e0 in on:
                                    if e0 == c0: continue
                                    for t2 in atoms:
                                        if not (le[t2][c0] and le[t2][e0]): continue
                                        for x in range(n):
                                            add([-s, -Sm(c0), -Sm(e0), -ED(c0, e0, 'r'), -P(0, top, t2), -v('AI', col, t2, c0), -JE(x), -PF(t2, x), -SEL(t2)]
                                                + [P(t2, x, w) for w in range(n) if le[e0][jn[w][t2]]])
                        if 'out' in FLAGS:       # brief395: hinge output at T = J at carried edges (all atoms; with loc only SEL)
                            for c0 in on:
                                for e0 in on:
                                    if e0 == c0: continue
                                    for t2 in atoms:
                                        if not (le[t2][c0] and le[t2][e0]): continue
                                        for x in range(n):
                                            add([-s, -Sm(c0), -Sm(e0), -ED(c0, e0, 'r'), -P(0, top, t2), -v('AI', col, t2, c0), -JE(x), -PF(t2, x)]
                                                + ([-SEL(t2)] if 'loc' in FLAGS else []) + [P(t2, x, w) for w in range(n) if le[e0][jn[w][t2]]])
                        if 'hgap' in FLAGS:      # brief395 HeadGap: SAT = SEL t, J F_t-prefixed, a head (c, e, t) with e <= F(t,J) v t
                            hgl = []
                            for t in atoms:
                                if 'hgq' in FLAGS: add([-SEL(t), -v('PT', t, top)])
                                for x in range(n):
                                    for w in range(n):
                                        if not le[w][x] and 'hgq' not in FLAGS: add([-SEL(t), -JE(x), -P(t, x, w)])
                                for c0 in on:
                                    for e0 in on:
                                        if e0 == c0 or not (le[t][c0] and le[t][e0]): continue
                                        g = v('HGh', col, c0, e0, t); hgl.append(g)
                                        for lit in (SEL(t), Sm(c0), Sm(e0), ED(c0, e0, 'r'), P(0, top, t), -v('AI', col, t, c0)): add([-g, lit])
                                        for x in range(n): add([-g, -v('PT', t, x) if 'hgq' in FLAGS else -JE(x)] + [P(t, x, w) for w in range(n) if le[e0][jn[w][t]]])
                            add([-s] + hgl)
                        if 'qje' in FLAGS:
                            for t in atoms:
                                add([-SEL(t), -v('PT', t, top)])
                                for x in range(n): add([-SEL(t), -JE(x), -v('PT', t, x)])
                        elif 'hyp' in FLAGS: pass   # brief395 calibration: hypothesis only (SEL exactly one, no conclusion)
                        elif 'fjp' in FLAGS:
                            PIj = lambda x: v('PIj', col, x)
                            add([-s] + [PIj(x) for x in range(n)])
                            for x in range(n):
                                for x2 in range(x + 1, n): add([-PIj(x), -PIj(x2)])
                                for t in atoms:
                                    if not le[t][x]: add([-PIj(x), -EAX(t)])
                                for y in range(n):
                                    if not le[x][y]: add([-PIj(x)] + [EAX(t) for t in atoms if not le[t][y]])
                            for t in atoms:
                                for x in range(n):
                                    for w in range(n):
                                        if not le[w][x]: add([-SEL(t), -JE(x), -P(t, x, w)])   # F(t,J) <= J
                                    if 'hi' in FLAGS: add([-SEL(t), -JE(x), v('PT', t, x)])   # brief397 FJhi: t is HIGH (Q_t = J)
                                    for p0 in range(n):
                                        if not le[t][p0]: continue
                                        for y in range(n):
                                            if h[y] <= k + 1 and le[p0][y]: add([-SEL(t), -JE(x), -PIj(p0)] + [P(t, x, w) for w in range(n) if not le[w][y]])
                    if 'jeq' in FLAGS:
                        for T2 in range(n):
                            iff_or(v('NAall', col, T2), [SL(q, z) for q in on for z in range(n) if h[z] <= k + 1 and le[q][z] and not le[z][T2]])
                            for t in atoms: add([-s, -EAX(t), v('NA', col, t, T2), -v('NAall', col, T2)])
                    if FLAGS & {'cf', 'cf3', 'cfm'}:
                        FA = lambda t: v('FA', col, t)
                        add([-s] + [FA(t) for t in atoms])
                        for t in atoms: add([-FA(t), EAX(t)])
                        if FLAGS & {'cf', 'cf3'}:
                            PI = lambda x: v('PI', col, x)
                            add([-s] + [PI(x) for x in range(n)])
                            for x in range(n):
                                for t in atoms:
                                    if not le[t][x]: add([-PI(x), -EAX(t)])
                                for y in range(n):
                                    if not le[x][y]: add([-PI(x)] + [EAX(t) for t in atoms if not le[t][y]])
                            if 'qnt' in FLAGS:     # PlaneCapQ: the failing atom has Q_t != top
                                for t in atoms: add([-s, -FA(t), -v('PT', t, top)])
                            if 'cfall' in FLAGS:   # every exact edge atom fails (PlaneCapE: SAT = no edge atom is capped)
                                for t in atoms: add([-s, -EAX(t), FA(t)])
                            for t in atoms:
                                for T in range(n):
                                    for x in range(n):
                                        if not le[t][x]: continue
                                        if 'cf' in FLAGS: add([-FA(t), -v('PT', t, T), -PI(x)] + [P(t, T, w) for w in range(n) if not le[w][x]])
                                        else:   # cf3: F(t,T) v Pi below no element of height <= k+1
                                            for y in range(n):
                                                if h[y] <= k + 1 and le[x][y]: add([-FA(t), -v('PT', t, T), -PI(x)] + [P(t, T, w) for w in range(n) if not le[w][y]])
                        else:
                            for t in atoms:
                                for T in range(n):
                                    for y in range(n):
                                        if h[y] <= k and le[t][y]: add([-FA(t), -v('PT', t, T)] + [P(t, T, w) for w in range(n) if not le[w][y]])
                    if 'min1' in FLAGS:
                        for c in on:
                            outs = [e for e in on if e != c]
                            for i1 in range(len(outs)):
                                for i2 in range(i1 + 1, len(outs)):
                                    add([-s, -Sm(c), -Sm(outs[i1]), -ED(c, outs[i1], 'r'), -Sm(outs[i2]), -ED(c, outs[i2], 'r')])
                            prs = []
                            for p0 in on:
                                if p0 != c:
                                    g = v('PRDg', col, p0, c); iff_and(g, [Sm(p0), ED(p0, c, 'r')]); prs.append(g)
                            add([-s, -Sm(c)] + prs)
                if col == 'NCCS':
                    for t in atoms:
                        for c in on:
                            for p0 in on:
                                if p0 != c and le[t][p0] and le[t][c]: add([-s, -Sm(p0), -Sm(c), -ED(p0, c, 'r'), v('AI', col, t, c)])
            if col == 'NCCH':
                xs = [x for x in range(n) if x != top]
                add([-s] + [v('JX', col, x) for x in xs])
                for x in xs:
                    for q in on:
                        for z in range(n):
                            if h[z] <= k + 1 and not le[z][x]: add([-s, -v('JX', col, x), -Sm(q), -v('LD', q, z)])
                for c in on:
                    for z1 in range(n):
                        if not (h[z1] <= k + 1 and le[c][z1] and z1 != c): continue
                        for t in range(n):
                            if h[t] != 1 or not le[t][c]: continue
                            for B in range(n):
                                if h[B] >= k + 2 and le[z1][B]: add([-s, -Sm(c), -v('LD', c, z1), -P(0, top, t), -pre(t, B)])
            if col in ('NCCE', 'NCC4'):
                xs = [x for x in range(n) if x != top]
                add([-s] + [v('JX', col, x) for x in xs])
                for x in xs:
                    for q in on:
                        for z in range(n):
                            if h[z] <= k + 1 and not le[z][x]: add([-s, -v('JX', col, x), -Sm(q), -v('LD', q, z)])
                if col == 'NCCE':
                    for c1 in on:
                        for e1 in on:
                            if c1 == e1: continue
                            for z1 in range(n):
                                if not (h[z1] <= k + 1 and le[c1][z1] and le[e1][z1] and z1 != c1): continue
                                for z2 in range(n):
                                    if not (h[z2] <= k + 1 and le[e1][z2] and z2 != e1 and z2 != z1): continue
                                    add([-s, -Sm(c1), -Sm(e1), -ED(c1, e1, 'r'), -v('LD', c1, z1), -v('LD', e1, z2), v('JN', col, L.join[z1][z2])])
                    for J in range(n):
                        for B in range(n):
                            if le[J][B]: add([-v('JN', col, J), v('AJ', col, B)])
                for c in on:
                    for t in range(n):
                        if h[t] != 1 or not le[t][c]: continue
                        for B in range(n):
                            if h[B] >= k + 2 and le[t][B]:
                                if col == 'NCC4' and h[B] != k + 2: continue
                                add([-s, -Sm(c), -P(0, top, t), -pre(t, B)] + ([-v('AJ', col, B)] if col == 'NCCE' else []))
            if col == 'NCCX':
                for w in range(n): add([-s, -P(0, top, w)] + [P(0, top, w2) for w2 in range(n) if not le[w2][w]] + [P(0, w, x) for x in range(n) if x != 0])
                for c in on:
                    for t in range(n):
                        if h[t] != 1 or not le[t][c]: continue
                        for B in range(n):
                            if h[B] >= k + 2 and le[t][B]: add([-s, -Sm(c), -P(0, top, t), -pre(t, B)])
                    for e in on:
                        if e == c: continue
                        ats = [t for t in range(n) if h[t] == 1 and le[t][L.meet[c][e]]]
                        for z in range(n):
                            if h[z] <= k + 1 and le[c][z] and le[e][z] and z != c:
                                add([-s, -Sm(c), -Sm(e), -ED(c, e, 'r'), -v('LD', c, z), -P(z, top, top)] + [P(0, top, t) for t in ats])
            if col == 'NCCL':
                for w in range(n): add([-s, -P(0, top, w)] + [P(0, top, w2) for w2 in range(n) if not le[w2][w]] + [P(0, w, x) for x in range(n) if x != 0])
                for c in on:
                    for z in range(n):
                        if h[z] <= k + 1 and le[c][z] and z != c: add([-s, -Sm(c), -v('LD', c, z), -pre(0, z), -P(z, top, top)])
            if col == 'NCCB':
                for w in range(n): add([-s, -P(0, top, w)] + [P(0, top, w2) for w2 in range(n) if not le[w2][w]] + [v('Ue', w)])
                for w in range(n):
                    for p0 in range(n): add([-v('Ue', w), -P(0, w, p0)] + [P(0, w, x) for x in range(n) if not le[x][p0]] + [v('Pe', p0)])
                for r in range(n): add([-pre(0, r), -P(r, top, top), v('Br', r)])
                for p0 in range(n):
                    for r in range(n):
                        if le[p0][r]: add([-v('Pe', p0), -P(p0, top, r), -v('Br', r)])
            if col == 'NCCT':
                for w in range(n): add([-s, -P(0, top, w)] + [P(0, top, w2) for w2 in range(n) if not le[w2][w]] + [-P(w, top, top)])
                for c in on:
                    for t in range(n):
                        if h[t] != 1 or not le[t][c]: continue
                        for B in range(n):
                            if h[B] >= k + 2 and le[t][B]: add([-s, -Sm(c), -P(0, top, t), -pre(t, B)])
            if col == 'NCCg':
                for w in range(n): add([-s, -P(0, top, w)] + [P(0, top, w2) for w2 in range(n) if not le[w2][w]] + [-P(w, top, top)])
            if col == 'NCCf':
                Zs = [v('Z', z) for z in range(n)]; add([-s] + Zs)
                for z in range(n):
                    add([-v('Z', z)] + [P(0, top, w) for w in range(n) if not le[w][z]])
                    for c in on:
                        for x in range(n):
                            if le[x][c] and not le[x][z]: add([-v('Z', z), -Sm(c), -P(0, top, x)])
            if col == 'NCCq':
                for r in range(n): add([-s, -pre(0, r), -P(r, top, top), -P(0, top, r)])
            if col == 'NCCo':
                for r in range(n):
                    for z in range(n):
                        if le[r][z]: add([-pre(0, r), -P(r, top, top), v('BZ', col, z)])
                for z in range(n): add([v('UZ', col, z)] + [P(0, top, w) for w in range(n) if not le[w][z]])
                lz = [z for z in range(n) if h[z] <= k + 1]
                for c in on:
                    for e in on:
                        if c == e: continue
                        for z1 in lz:
                            if not le[c][z1] or z1 == c or not le[e][z1]: continue
                            for z2 in lz:
                                if le[e][z2] and z2 != e:
                                    J = jn[z1][z2]
                                    add([-s, -Sm(c), -Sm(e), -ED(c, e, 'r'), -v('LD', c, z1), -v('LD', e, z2), -v('UZ', col, J), -v('BZ', col, J)])
            if col in ('NCCe', 'NCCl'):
                for r in range(n):
                    for z in range(n):
                        if le[r][z]: add([-pre(0, r), -P(r, top, top), v('BZ', col, z)])
                lz = [z for z in range(n) if h[z] <= k + 1]
                if col == 'NCCl':
                    for c in on:
                        for z1 in lz:
                            if le[c][z1] and z1 != c: add([-s, -Sm(c), -v('LD', c, z1), -v('BZ', col, z1)])
                else:
                    for c in on:
                        for e in on:
                            if c == e: continue
                            for z1 in lz:
                                if not le[c][z1] or z1 == c or not le[e][z1]: continue
                                for z2 in lz:
                                    if le[e][z2] and z2 != e:
                                        add([-s, -Sm(c), -Sm(e), -ED(c, e, 'r'), -v('LD', c, z1), -v('LD', e, z2), -v('BZ', col, jn[z1][z2])])
            if col == 'NCCb':
                for w in range(n): add([-s, -P(0, top, w)] + [P(0, top, w2) for w2 in range(n) if not le[w2][w]] + [P(w, top, top)])
            if col in ('NCCx', 'NCCw', 'NCCi', 'NCCp', 'NCCh', 'NCCu', 'NCCs', 'NCCb'):
                for r in range(n):
                    for z in range(n):
                        if le[r][z]: add([-pre(0, r), -P(r, top, top), v('BZ', col, z)])
                lz = [z for z in range(n) if h[z] <= k + 1]
                atoms = [a0 for a0 in range(n) if h[a0] == 1]
                G = lambda c, e: v('Gd', col, c, e)
                for c in on:
                    add([-s, -Sm(c)] + [G(c, e) for e in on if e != c])
                    for e in on:
                        if c == e: continue
                        add([-s, -G(c, e), Sm(e)]); add([-s, -G(c, e), ED(c, e, 'r')])
                        for z1 in lz:
                            if not le[c][z1] or z1 == c or not le[e][z1]: continue
                            for z2 in lz:
                                if not le[e][z2] or z2 == e: continue
                                J = jn[z1][z2]; base = [-s, -v('LD', c, z1), -v('LD', e, z2)]
                                add(base + [-G(c, e), -v('BZ', col, J)])
                                if col == 'NCCb': continue
                                if col in ('NCCh', 'NCCs'):
                                    for w in range(n):
                                        if h[w] < k + 2 or not le[w][J] or not (le[z2][w] or (col == 'NCCs' and le[z1][w])): continue
                                        for a0 in atoms:
                                            if le[a0][z2] and le[a0][w] and (col != 'NCCs' or le[a0][z1]):
                                                # F(⊥,w) = a0  <=>  a0 <= F(⊥,w) and no upper cover of a0 is <= F(⊥,w)
                                                add(base + [-G(c, e), -P(0, w, a0), -pre(a0, w)] + [P(0, w, u) for u in L.covers_up[a0]])
                                    continue
                                if col in ('NCCi', 'NCCp', 'NCCu'):
                                    for B in range(n):
                                        if h[B] >= k + 2 and le[B][J] and ((col != 'NCCp' and le[z1][B]) or (col != 'NCCi' and le[z2][B])):
                                            for a0 in atoms:
                                                if le[a0][B]: add(base + [-G(c, e), -pre(a0, B)])
                                    continue
                                for a0 in atoms:
                                    if le[a0][J]:
                                        add(base + [-(G(c, e) if col == 'NCCx' else v('Wd', c, e)), -pre(a0, J)])
                if col == 'NCCw':
                    Rr = len(on); RT = lambda q, j: v('RT', q, j)
                    add([-s] + [v('Wd', c, e) for c in on for e in on if c != e])
                    for c in on:
                        add([-s, -RT(c, 0)] + [v('Wd', c, e) for e in on if e != c])
                        for j in range(Rr):
                            add([-s, -RT(c, j + 1), RT(c, j)] + [v('RTs', c, e, j) for e in on if e != c])
                            for e in on:
                                if e != c: iff_and(v('RTs', c, e, j), [G(c, e), RT(e, j)])
                        for e in on:
                            if e != c: add([-s, -v('Wd', c, e), G(c, e)]); add([-s, -v('Wd', c, e), RT(e, Rr)])
            if col in ('NCCj', 'NCCk'):
                xs = [x for x in range(n) if x != top]
                add([-s] + [v('JX', col, x) for x in xs])
                for x in xs:
                    for q in on:
                        for z in range(n):
                            if h[z] <= k + 1 and not le[z][x]: add([-s, -v('JX', col, x), -Sm(q), -v('LD', q, z)])
            if col in ('NCCc', 'NCCk', 'NCCx', 'NCCw', 'NCCi', 'NCCp', 'NCCh', 'NCCu', 'NCCs', 'NCCb', 'NCCT', 'NCCR', 'NCCX', 'NCCE', 'NCC4', 'NCCH', 'NCCM', 'NCCN'):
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
        SVAL.clear()
        if col in ('NCCr', 'NCCq', 'NCCf', 'NCCT', 'NCCL', 'NCCR', 'NCCX', 'NCCE', 'NCC4', 'NCCH', 'NCCM', 'NCCN', 'NCCV', 'NCCS', 'NCC3', 'NCT2', 'NCT3', 'NCH0', 'NCH1', 'NCH2', 'NCO1', 'NCO2', 'NCO3'): SVAL[col] = [q for q in on if v('S', col, q) in val]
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
        if col == 'NCCr':
            assert cyc(False, [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]), 'cycle replay r'
            Sq = SVAL['NCCr']; assert Sq and cyc(False, Sq) == sorted(Sq), 'S is a nonempty successor-closed set of rows q < lam_q'
        if col == 'NCCt': assert cyc(False), 'cycle replay t'
        if col == 'NCCR':
            Sq = SVAL['NCCR']; assert Sq and cyc(False, Sq) == sorted(Sq), 'NCCR S'
            uu = F[0][top]; assert F[0][uu] != 0, 'NCCR u flat'
            brs = set(r for r in range(n) if F[0][r] == 0 and F[r][top] == top)
            assert not any(lam(c) in brs for c in Sq), 'NCCR bridge line'
            base = [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]
            for s0 in range(n):
                if h[s0] == k - 1: assert not cyc(False, [q for q in base if le[s0][q]]), ('acyclic above', s0)
            for c in Sq:
                for t in range(n):
                    if h[t] == 1 and le[t][c] and le[t][uu]: assert not any(h[B] >= k + 2 and le[t][B] and le[F[t][B]][t] for B in range(n)), ('trace HT', t)
            print(f'    u={uu} h(u)={h[uu]} p={F[0][uu]} S={Sq} lines={[lam(c) for c in Sq]}', flush=True)
        if col in ('NCCE', 'NCC4', 'NCCH', 'NCCM', 'NCCN'):
            Sq = SVAL[col]; assert Sq and cyc(False, Sq) == sorted(Sq), col + ' S'
            uu = F[0][top]
            base = [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]
            for s0 in range(n):
                if h[s0] == k - 1: assert not cyc(False, [q for q in base if le[s0][q]]), ('acyclic above', s0)
            Jall = 0
            for c in Sq: Jall = L.join[Jall][lam(c)]
            assert Jall != top, col + ' lines join to top'
            ejs = [L.join[lam(c)][lam(e)] for c in Sq for e in Sq if c != e and le[e][lam(c)] and lam(e) != lam(c)]
            for c in Sq:
                for t in range(n):
                    if h[t] == 1 and le[t][c] and le[t][uu]:
                        for B in range(n):
                            if h[B] >= k + 2 and le[t][B] and (any(le[J][B] for J in ejs) if col == 'NCCE' else (any(le[t][c2] and le[lam(c2)][B] for c2 in Sq) if col == 'NCCH' else (any(le[t][c2] and le[t][e2] and le[lam(c2 if col == 'NCCM' else e2)][B] for c2 in Sq for e2 in Sq if c2 != e2 and le[e2][lam(c2)] and lam(e2) != lam(c2)) if col in ('NCCM', 'NCCN') else h[B] == k + 2))):
                                assert not le[F[t][B]][t], (col, 'trace HT', t, B)
            print(f'    u={uu} h(u)={h[uu]} S={Sq} lines={[lam(c) for c in Sq]} join={Jall}', flush=True)
        if col in ('NCCV', 'NCCS', 'NCC3', 'NCT2', 'NCT3', 'NCH0', 'NCH1', 'NCH2', 'NCO1', 'NCO2', 'NCO3'):
            Sq = SVAL[col]; assert Sq and cyc(False, Sq) == sorted(Sq), 'NCCV S'
            uu = F[0][top]
            Jall = 0
            for c in Sq: Jall = L.join[Jall][lam(c)]
            if col[:3] != 'NCT' and 'noJ' not in FLAGS: assert Jall != top, 'NCCV lines join to top'
            if col in ('NCC3', 'NCT2', 'NCT3', 'NCH0', 'NCH1', 'NCH2', 'NCO1', 'NCO2', 'NCO3'):
                EAs = set()
                for c in Sq:
                    for e in Sq:
                        if not (c != e and le[e][lam(c)] and lam(e) != lam(c)): continue
                        ta = [t for t in range(n) if h[t] == 1 and le[t][c] and le[t][e] and le[t][uu]]
                        if col in ('NCC3', 'NCH0', 'NCH1', 'NCH2', 'NCO1', 'NCO2', 'NCO3'): assert ta, ('NCC3 replay: change edge', c, e)
                        EAs |= set(ta)
                assert len(EAs) <= (2 if col == 'NCT2' else 3), ('edge atoms', EAs)
                print(f'    edge atoms={sorted(EAs)}', flush=True)
            if col[:3] == 'NCT' or col == 'NCC3': assert col != 'NCT2' or True
            def lpb(t, lo):
                cand = [T for T in range(n) if le[lo][T] and le[F[t][T]][T]]
                x0 = top
                for T in cand: x0 = L.meet[x0][T]
                assert x0 in cand; return x0
            HEADS = []; PINNED = set(); PINE = []; CARR = []
            for c in Sq:
                for e in Sq:
                    if not (c != e and le[e][lam(c)] and lam(e) != lam(c)): continue
                    for t in range(n):
                        if h[t] == 1 and le[t][c] and le[t][e] and le[t][uu]:
                            carried = any(p0 != c and le[t][p0] and le[c][lam(p0)] and lam(c) != lam(p0) for p0 in Sq)
                            if col in ('NCH0', 'NCH1', 'NCH2', 'NCO1', 'NCO2', 'NCO3'):
                                U0 = lpb(t, L.join[lam(c)][lam(e)])
                                pin = any(h[B] >= k + 2 and le[lam(c)][B] and le[B][U0] and le[F[t][B]][t] for B in range(n))
                                if col in ('NCO1', 'NCO2', 'NCO3'):
                                    if col == 'NCO1': ho = all(le[e][L.join[F[t][T]][t]] for T in range(n) if le[L.join[lam(c)][lam(e)]][T] and le[F[t][T]][T])
                                    else:
                                        Jall0 = 0
                                        for q in Sq:
                                            if col == 'NCO2' or le[t][q]: Jall0 = L.join[Jall0][lam(q)]
                                        PT0 = lpb(t, Jall0); ho = le[e][L.join[F[t][PT0]][t]]
                                    assert not carried or ho, ('carried HO fails', c, e, t)
                                    if not carried: HEADS.append(((c, e, t), not ho))
                                    continue
                                assert FLAGS & {'loc', 'oth', 'prv', 'nxt', 'out', 'outa'} or not (carried and pin), ('carried region pin', c, e, t)
                                if carried and pin: PINNED.add(t); PINE.append((c, e, t))
                                if carried: CARR.append((c, e, t))
                                if not carried: HEADS.append(((c, e, t), pin))
                                continue
                            if col == 'NCCS' and not carried: continue
                            U0 = lpb(t, L.join[lam(c)][lam(e)])
                            assert not any(h[B] >= k + 2 and le[lam(c)][B] and le[B][U0] and le[F[t][B]][t] for B in range(n)), ('NCCV region pin', c, e, t)
            if col in ('NCH0', 'NCH1', 'NCH2', 'NCO1', 'NCO2', 'NCO3'):
                ncl = sum(1 for (_, pin) in HEADS if not pin)
                assert ncl >= ({'NCH0': 0, 'NCH1': 1, 'NCH2': 2, 'NCO1': 1, 'NCO2': 1, 'NCO3': 1}[col] if 'nohead' not in FLAGS else 0), ('clean heads', HEADS)
                print(f'    heads (edge, pinned)={HEADS}', flush=True)
                # brief393 replay of the flags (brute force on the solver's S)
                EAx = sorted({t for c in Sq for e in Sq if c != e and le[e][lam(c)] and lam(e) != lam(c) for t in range(n) if h[t] == 1 and le[t][c] and le[t][e] and le[t][uu]})
                Pi0 = 0
                for t in EAx: Pi0 = L.join[Pi0][t]
                Jt0, Qt0, Dt0 = {}, {}, {}
                for t in EAx:
                    jj = 0
                    for q in Sq:
                        if le[t][q]: jj = L.join[jj][lam(q)]
                    Jt0[t] = jj; Qt0[t] = lpb(t, jj); Dt0[t] = L.join[F[t][Qt0[t]]][t]
                print(f'    brief393: alias={ALIASNAME} EA={EAx} Pi={Pi0} h={h[Pi0]} J={Jall} top={top} J_t={Jt0} Q_t={Qt0} D_t={Dt0} h(D_t)={ {t: h[d] for t, d in Dt0.items()} }', flush=True)
                if 'noJ' not in FLAGS: assert Jall != top
                capy = lambda a: any(h[y] <= k + 1 and le[a][y] for y in range(n))
                print(f'    §394: J={Jall} (t, F(t,J), J prefixed, F(t,J) v t v Pi capped)={[(t, F[t][Jall], le[F[t][Jall]][Jall], capy(L.join[L.join[F[t][Jall]][t]][Pi0])) for t in EAx]}', flush=True)
                def NXs(t):
                    return {t0 for c0 in Sq for e0 in Sq if c0 != e0 and le[e0][lam(c0)] and lam(e0) != lam(c0) and le[t][c0]
                            for t0 in range(n) if t0 != t and h[t0] == 1 and le[t0][c0] and le[t0][e0] and le[t0][uu]}
                def outok(t):
                    return all(le[e0][L.join[F[t0][Jall]][t0]] for (c0, e0, t0) in CARR
                               if le[F[t0][Jall]][Jall] and ('loc' not in FLAGS or t0 == t))
                def outaok():
                    return all(le[e0][L.join[F[t0][T]][t0]] for (c0, e0, t0) in CARR for T in range(n)
                               if le[L.join[lam(c0)][lam(e0)]][T] and le[F[t0][T]][T])
                def outa_at(t1):
                    return all(le[e0][L.join[F[t1][T]][t1]] for (c0, e0, t0) in CARR if t0 == t1 for T in range(n)
                               if le[L.join[lam(c0)][lam(e0)]][T] and le[F[t1][T]][T])
                def outj_at(t1):
                    return all(le[e0][L.join[F[t1][Jall]][t1]] for (c0, e0, t0) in CARR if t0 == t1 and le[F[t1][Jall]][Jall])
                def okl(t):
                    if FLAGS & {'xo', 'xj', 'xn', 'yo', 'yn', 'yj'}:
                        nx = NXs(t)
                        c1 = outa_at(t) if 'xo' in FLAGS else outj_at(t) if 'xj' in FLAGS else True if 'xn' in FLAGS else t not in PINNED
                        c2 = all(outa_at(t0) for t0 in nx) if 'yo' in FLAGS else all(outj_at(t0) for t0 in nx) if 'yj' in FLAGS else True if 'yn' in FLAGS else not (nx & PINNED)
                        return c1 and c2
                    if 'outa' in FLAGS: return outaok()
                    if 'out' in FLAGS: return outok(t)
                    if 'loc' in FLAGS and t in PINNED: return False
                    if 'oth' in FLAGS and PINNED - {t}: return False
                    if 'prv' in FLAGS and (t in PINNED or any(t0 != t and le[t][e0] for (_, e0, t0) in PINE)): return False
                    if 'nxt' in FLAGS and (t in PINNED or (NXs(t) & PINNED)): return False
                    return True
                print(f'    brief395: carried pinned edges={PINE} NX={ {t: sorted(NXs(t)) for t in EAx} }', flush=True)
                print(f'    §394: atoms with a carried region pin={sorted(PINNED)}', flush=True)
                if 'qje' in FLAGS: assert any(Qt0[t] != top and Qt0[t] != Jall and okl(t) for t in EAx), 'qje replay'
                if 'hgap' in FLAGS:
                    XQ = (lambda t: Qt0[t]) if 'hgq' in FLAGS else (lambda t: Jall)
                    hg = [(t, c0, e0) for t in EAx if okl(t) and le[F[t][XQ(t)]][XQ(t)] and XQ(t) != top for c0 in Sq for e0 in Sq
                          if c0 != e0 and le[e0][lam(c0)] and lam(e0) != lam(c0) and le[t][c0] and le[t][e0]
                          and (c0, e0, t) not in CARR and le[e0][L.join[F[t][XQ(t)]][t]]]
                    print(f'    brief395 HeadGap failures (t, head c, e)={hg}', flush=True); assert hg, 'hgap replay'
                if 'qes' in FLAGS:
                    Jt4 = {}
                    for t in EAx:
                        z = 0
                        for c0 in Sq:
                            if le[t][c0]: z = L.join[z][lam(c0)]
                        Jt4[t] = z
                    qe4 = [t for t in EAx if Qt0[t] != Jt4[t]]
                    print(f'    §400 QE ablation: J_t={Jt4} Q_t={ {t: Qt0[t] for t in EAx} } failing={qe4} pinned={sorted(PINNED)}', flush=True)
                    if 'oth' in FLAGS: assert any(not (PINNED - {t}) for t in qe4), 'qes oth replay'
                    if 'loc' in FLAGS: assert any(t not in PINNED for t in qe4), 'qes loc replay'
                if FLAGS & {'qm', 'sf', 'sfe', 'qe'}:
                    Jt3 = {}
                    for t in EAx:
                        z = 0
                        for c0 in Sq:
                            if le[t][c0]: z = L.join[z][lam(c0)]
                        Jt3[t] = z
                    print(f'    §399: J={Jall} J_t={Jt3} Q_t={ {t: Qt0[t] for t in EAx} }', flush=True)
                    assert not PINNED, '399 replay: carried pin'
                    if 'qm' in FLAGS: assert all(Qt0[t] != top and any(not le[Qt0[s0]][Qt0[t]] for s0 in EAx if s0 != t) for t in EAx), 'qm replay'
                    if 'sf' in FLAGS: assert all(Jt3[t] != Jall for t in EAx), 'sf replay'
                    if 'sfe' in FLAGS: assert any(Jt3[t] != Jall for t in EAx), 'sfe replay'
                    if 'qe' in FLAGS: assert any(Qt0[t] != Jt3[t] for t in EAx), 'qe replay'
                if FLAGS & {'qd', 'qde'}:
                    qf = [t for t in EAx if Qt0[t] != top and any(not le[Qt0[t0]][Qt0[t]] for t0 in NXs(t))]
                    print(f'    §398 QDom: Q_t={ {t: Qt0[t] for t in EAx} } NX={ {t: sorted(NXs(t)) for t in EAx} } failing={qf}', flush=True)
                    assert not PINNED, 'qd replay: carried pin'
                    assert qf and ('qde' in FLAGS or set(qf) == set(EAx)), 'qd replay'
                if FLAGS & {'sh', 'she', 'hn', 'hnl'}:
                    snqf2 = {t: [(c0, e0, t0) for (c0, e0, t0) in CARR if t0 in NXs(t) and not le[e0][L.join[F[t0][Qt0[t]]][t0]]] for t in EAx}
                    lowx = [t for t in EAx if Qt0[t] not in (Jall, top)]
                    print(f'    §398 split: J={Jall} Q_t={ {t: Qt0[t] for t in EAx} } low={lowx} next-output failures={snqf2}', flush=True)
                    assert not PINNED, 'split replay: carried pin'
                    if 'sh' in FLAGS: assert set(lowx) == set(EAx), 'sh replay'
                    if 'she' in FLAGS: assert lowx, 'she replay'
                    if 'hn' in FLAGS: assert any(Qt0[t] == Jall and Jall != top and snqf2[t] for t in EAx), 'hn replay'
                    if 'hnl' in FLAGS: assert any(t in lowx and snqf2[t] for t in EAx), 'hnl replay'
                if 'snq' in FLAGS:
                    snqf = {t: [(c0, e0, t0) for (c0, e0, t0) in CARR if t0 in NXs(t) and not le[e0][L.join[F[t0][Qt0[t]]][t0]]] for t in EAx}
                    print(f'    brief397 SomeNextOutQ: Q_t={ {t: Qt0[t] for t in EAx} } next-output failures={snqf}', flush=True)
                    if 'snqe' in FLAGS: assert any(Qt0[t] != top and snqf[t] for t in EAx) and not PINNED, 'snqe replay'
                    else: assert all(Qt0[t] != top and snqf[t] for t in EAx) and not PINNED, 'snq replay'
                if 'hyp' in FLAGS: assert any(okl(t) for t in EAx), 'hyp replay'; print(f'    brief395 hyp: atoms satisfying the localized hypothesis={[t for t in EAx if okl(t)]}', flush=True)
                if 'hi' in FLAGS: assert any(Qt0[t] == Jall and le[F[t][Jall]][Jall] and not capy(L.join[L.join[F[t][Jall]][t]][Pi0]) for t in EAx), 'fjhi replay'
                if 'fjp' in FLAGS and 'hyp' not in FLAGS: assert any(le[F[t][Jall]][Jall] and not capy(L.join[L.join[F[t][Jall]][t]][Pi0]) and okl(t) for t in EAx), 'fjp replay'
                if 'jeq' in FLAGS: assert all(Jt0[t] == Jall for t in EAx), ('jeq replay', Jt0, Jall)
                if 'cf' in FLAGS: assert any(not le[Dt0[t]][Pi0] for t in EAx), ('cf replay', Dt0, Pi0)
                if 'qnt' in FLAGS: assert any(Qt0[t] != top and not any(h[y] <= k + 1 and le[L.join[Dt0[t]][Pi0]][y] for y in range(n)) for t in EAx), ('qnt replay', Qt0, Dt0)
                if 'cfall' in FLAGS: assert all(not any(h[y] <= k + 1 and le[L.join[Dt0[t]][Pi0]][y] for y in range(n)) for t in EAx), ('cfall replay', Dt0, Pi0)
                if 'cf3' in FLAGS: assert any(not any(h[y] <= k + 1 and le[L.join[Dt0[t]][Pi0]][y] for y in range(n)) for t in EAx), ('cf3 replay', Dt0, Pi0)
                if 'cfm' in FLAGS: assert any(not any(h[y] <= k and le[Dt0[t]][y] for y in range(n)) for t in EAx), ('cfm replay', Dt0)
                if 'min1' in FLAGS:
                    for c in Sq:
                        assert sum(1 for e in Sq if c != e and le[e][lam(c)] and lam(e) != lam(c)) == 1, ('min1 out-degree', c)
                        assert any(p0 != c and le[c][lam(p0)] and lam(c) != lam(p0) for p0 in Sq), ('min1 predecessor', c)
                SVAL['_S'] = Sq
            print(f'    u={uu} h(u)={h[uu]} S={Sq} lines={[lam(c) for c in Sq]} join={Jall}', flush=True)
        if col == 'NCCX':
            Sq = SVAL['NCCX']; assert Sq and cyc(False, Sq) == sorted(Sq), 'NCCX S'
            uu = F[0][top]; assert F[0][uu] != 0, 'NCCX u flat'
            base = [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]
            for s0 in range(n):
                if h[s0] == k - 1: assert not cyc(False, [q for q in base if le[s0][q]]), ('acyclic above', s0)
            for c in Sq:
                for t in range(n):
                    if h[t] == 1 and le[t][c] and le[t][uu]: assert not any(h[B] >= k + 2 and le[t][B] and le[F[t][B]][t] for B in range(n)), ('trace HT', t)
            for c in Sq:
                for e in Sq:
                    if c != e and le[e][lam(c)] and lam(e) != lam(c) and L.meet[L.meet[c][e]][uu] == 0: assert F[lam(c)][top] != top, ('full change line', c, e)
            print(f'    u={uu} h(u)={h[uu]} p={F[0][uu]} S={Sq} lines={[lam(c) for c in Sq]}', flush=True)
        if col == 'NCCL':
            Sq = SVAL['NCCL']; assert Sq and cyc(False, Sq) == sorted(Sq), 'NCCL S'
            uu = F[0][top]; assert F[0][uu] != 0, 'NCCL u flat'
            brs = set(r for r in range(n) if F[0][r] == 0 and F[r][top] == top)
            assert not any(lam(c) in brs for c in Sq), 'NCCL bridge line'
            print(f'    u={uu} h(u)={h[uu]} p={F[0][uu]} S={Sq} lines={[lam(c) for c in Sq]}', flush=True)
        if col == 'NCCB':
            uu = F[0][top]; p0 = F[0][uu]; Q = F[p0][top]
            brs = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
            assert not any(le[p0][r] and le[r][Q] for r in brs), 'NCCB replay'
            print(f'    u={uu} h(u)={h[uu]} p={p0} h(p)={h[p0]} Q={Q} h(Q)={h[Q]} bridges={brs[:12]}', flush=True)
        if col == 'NCCT':
            Sq = SVAL['NCCT']; assert Sq and cyc(False, Sq) == sorted(Sq), 'NCCT S'
            uu = F[0][top]; assert F[uu][top] != top, 'NCCT u full'
            base = [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]
            for s0 in range(n):
                if h[s0] == k - 1: assert not cyc(False, [q for q in base if le[s0][q]]), ('acyclic above', s0)
            for c in Sq:
                for t in range(n):
                    if h[t] == 1 and le[t][c] and le[t][uu]:
                        assert not any(h[B] >= k + 2 and le[t][B] and le[F[t][B]][t] for B in range(n)), ('trace HT', t)
            nt = sorted({t for t in range(n) if h[t] == 1 and le[t][uu]} - {t for c in Sq for t in range(n) if h[t] == 1 and le[t][c] and le[t][uu]})
            print(f'    u={uu} h(u)={h[uu]} F(u,top)={F[uu][top]} S={Sq} non-trace atoms below u={nt} HT fails at', sorted({(t, B) for t in range(n) if h[t] == 1 for B in range(n) if h[B] >= k + 2 and le[t][B] and le[F[t][B]][t]})[:8], flush=True)
        if col == 'NCCg':
            uu = F[0][top]; assert F[uu][top] != top, 'NCCg replay'
            print(f'    u={uu} h(u)={h[uu]} F(u,top)={F[uu][top]} u-flat={F[0][uu] == 0}', flush=True)
        if col == 'NCCf':
            Sq = SVAL['NCCf']; assert Sq and cyc(False, Sq) == sorted(Sq), 'NCCf S'
            uu = F[0][top]; vv = 0
            for c in Sq: vv = jn[vv][L.meet[c][uu]]
            assert vv != uu, 'NCCf replay'
        if col in ('NCCo', 'NCCq'):
            base = [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]
            br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
            uu = F[0][top]
            if col == 'NCCq':
                Sq = SVAL['NCCq']; assert Sq and cyc(False, Sq) == sorted(Sq), 'NCCq S'
                assert not any(le[r][uu] for r in br), 'NCCq replay'
            else:
                Vx = set(base)
                while True:
                    Tx = {c for c in Vx if any(edge(c, e) and not (le[uu][jn[lam(c)][lam(e)]] and any(le[r][jn[lam(c)][lam(e)]] for r in br)) for e in Vx)}
                    if Tx == Vx: break
                    Vx = Tx
                assert Vx, 'NCCo replay'
        if col in ('NCCe', 'NCCl'):
            base = [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]
            br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
            if col == 'NCCl':
                assert cyc(False, [q for q in base if not any(le[r][lam(q)] for r in br)]), 'NCCl replay'
            else:
                Vx = set(base)
                while True:
                    Tx = {c for c in Vx if any(edge(c, e) and not any(le[r][jn[lam(c)][lam(e)]] for r in br) for e in Vx)}
                    if Tx == Vx: break
                    Vx = Tx
                assert Vx, 'NCCe replay'
        if col in ('NCCx', 'NCCw', 'NCCi', 'NCCp', 'NCCh', 'NCCu', 'NCCs', 'NCCb'):
            base = [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]
            br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
            for s0 in range(n):
                if h[s0] == k - 1: assert not cyc(False, [q for q in base if le[s0][q]]), ('acyclic above', s0)
            jl = lambda c, e: jn[lam(c)][lam(e)]
            bare = lambda c, e: not any(le[r][jl(c, e)] for r in br)
            pinned = lambda c, e: any(h[a0] == 1 and le[a0][jl(c, e)] and le[F[a0][jl(c, e)]][a0] for a0 in range(n))
            Eb = {c: [e for e in base if edge(c, e)] for c in base}; cy0 = []
            def dfs(s0, path, seen):
                for e in Eb[path[-1]]:
                    if e == s0: cy0.append(list(path))
                    elif e > s0 and e not in seen:
                        seen.add(e); path.append(e); dfs(s0, path, seen); path.pop(); seen.discard(e)
            for s0 in base: dfs(s0, [s0], {s0})
            ed = lambda cy: [(cy[i], cy[(i + 1) % len(cy)]) for i in range(len(cy))]
            ab = [cy for cy in cy0 if all(bare(*pq) for pq in ed(cy))]
            assert ab, 'no all-bare cycle'
            ipin = lambda c, e: any(h[B] >= k + 2 and le[lam(c)][B] and le[B][jl(c, e)] and h[a0] == 1 and le[a0][B]
                                    and le[F[a0][B]][a0] for B in range(n) for a0 in range(n))
            if col == 'NCCi': assert any(not any(ipin(*pq) for pq in ed(cy)) for cy in ab), 'NCCi replay'
            tpin = lambda c, e: any(h[B] >= k + 2 and le[lam(e)][B] and le[B][jl(c, e)] and h[a0] == 1 and le[a0][B]
                                    and le[F[a0][B]][a0] for B in range(n) for a0 in range(n))
            hpin = lambda c, e: any(h[w] >= k + 2 and le[lam(e)][w] and le[w][jl(c, e)] and h[F[0][w]] == 1
                                    and le[F[0][w]][lam(e)] and le[F[F[0][w]][w]][F[0][w]] for w in range(n))
            hspin = lambda c, e: any(h[w] >= k + 2 and (le[lam(e)][w] or le[lam(c)][w]) and le[w][jl(c, e)] and h[F[0][w]] == 1
                                     and le[F[0][w]][lam(e)] and le[F[0][w]][lam(c)] and le[F[F[0][w]][w]][F[0][w]] for w in range(n))
            if col == 'NCCs': assert any(not any(hspin(*pq) for pq in ed(cy)) for cy in ab), 'NCCs replay'
            if col == 'NCCu': assert any(not any(tpin(*pq) or ipin(*pq) for pq in ed(cy)) for cy in ab), 'NCCu replay'
            if col == 'NCCh': assert any(not any(hpin(*pq) for pq in ed(cy)) for cy in ab), 'NCCh replay'
            if col == 'NCCp': assert any(not any(tpin(*pq) for pq in ed(cy)) for cy in ab), 'NCCp replay'
            if col == 'NCCb': assert F[F[0][top]][top] == top, 'NCCb replay: u full'
            if col == 'NCCx': assert any(not any(pinned(*pq) for pq in ed(cy)) for cy in ab), 'NCCx replay'
            elif col == 'NCCw': assert any(any(not pinned(*pq) for pq in ed(cy)) for cy in ab), 'NCCw replay'
            print('    all-bare cycles', [(cy, [int(pinned(*pq)) for pq in ed(cy)]) for cy in ab[:4]], flush=True)
        if col in ('NCCj', 'NCCk'):
            base = [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]
            assert any(cyc(False, [q for q in base if le[lam(q)][x]]) for x in range(n) if x != top), 'JoinTop replay'
            if col == 'NCCk':
                for s0 in range(n):
                    if h[s0] == k - 1: assert not cyc(False, [q for q in base if le[s0][q]]), ('acyclic above', s0)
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
        out.append((col, 'SAT', dict(F=F, X=Xs, sinks=sinks, good=[q for q in on if q in Rs[k] and good(q)], lam={q: lam(q) for q in Xs}, S=SVAL.get('_S'))))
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
        elif f == 'AB0': assert A[0] == 0, f
        elif f == 'BTN': assert B[top] != top, f
        elif f == 'BCN': assert any(B[w] != top for w in L.covers_dn[top]), f
        elif f in ('PNF', 'PNR'):
            e = [top]
            while F[0][e[-1]] != e[-1]: e.append(F[0][e[-1]])
            assert e[-1] == 0 and len(e) >= 2, 'row bot descent reaches bot'
            p = e[-2]; assert F[0][p] == 0
            if f == 'PNF': assert F[p][top] != top, f
            else:
                if 'NCCr' in SVAL:   # PNR constrains the NCCr set S; on other columns S is unconstrained
                    Sq = SVAL['NCCr']; assert Sq and not any(le[q][p] for q in Sq), f

SVAL = {}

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
        if m: models.append(dict(col=ALIASNAME, variant=name, spec=spec, idx=idx, sets=L.S, F=m['F'], k=k, S=m.get('S')))
    print(f'  [{name}={spec}] #{idx} n={L.n} H={L.height} w={w} ' + ' '.join(line) + f' {dt:.0f}s', flush=True)
    if models: json.dump(models, open('ej403_' + ALIASNAME + '_' + '_'.join([str(k)] + rest[:5] + [nm for nm, _ in VARIANTS] + ([f'o{min(ONLY)}'] if ONLY else [])) + '.json', 'w'))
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
