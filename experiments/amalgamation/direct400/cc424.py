"""§34.3z⁴⁰⁰ direct cc424.py = cc423.py + QEn1: SAT = some edge atom t with Q_t != J_t, region HT only at the carried
edges of t's NEXT atom(s) (QNA forced by an S-edge c0 -> e0 with t <= c0, t0 <= c0 ^ e0); QEp1: only at t's PREVIOUS
atom(s) (S-edge c0 -> e0 with t0 <= c0 ^ e0, t <= e0). cc423.py = cc422.py + QE ablations (SAT = some edge atom t with Q_t != J_t, the region HT kept only):
  QEo: at t's own carried edges (QS(t) one-hot selects t);  QEx: at the OTHER edge atoms' carried edges.
cc422.py = cc421.py + SF: SAT = every edge atom t has J_t != J (SomeFull refuted; J_t = join of
the lines of the S-rows above t); SFe (mutant): some edge atom has J_t != J. FD: SAT = some edge atom with J_t = J and
another edge atom s with Q_s not <= Q_t (FullDom refuted). QE: SAT = some edge atom with Q_t != J_t (J_t not F_t-prefixed). SFn, FDn, QEn: no region HT. cc421.py = cc420.py + QM: SAT = every edge atom t has Q_t != top and some other edge atom s
with Q_s not <= Q_t (QMax refuted). HD: SAT = some edge atom with Q_t = J != top and a next atom t0 with Q_t0 not <= J
(HighDom refuted). QMn, HDn: the same with no region HT.
Env PCDROP (comma list) drops PlaneCap frame clauses: chf (change-free), cap (<= 3 edge atoms), min1 (unique successor,
some predecessor). cc420.py = cc419.py + QC: SAT = two edge atoms with Q_t, Q_t0 != top incomparable (QChain refuted).
QCn: the same with no region HT. cc419.py = cc418.py + QD: SAT = every edge atom t has Q_t != top and a next atom t0 with Q_t0 not <= Q_t
(QDom refuted). QDe (mutant): some edge atom so. QDn: QD with no region HT. cc418.py = cc417.py + QLE: SAT = some edge atom t with Q_t != top and Q_t not <= J.
QLEn / SHn / SNQn: QLE / SH / SNQ with the region HT clauses switched off (no HT anywhere). cc417.py = cc416.py + HGB: SAT = some edge atom t with Q_t = J != top, a next atom t0 and a carried
edge (c,e,t0) of S with hingeTop(t0, lam_c, lam_e) not <= J (no F_t0-prefixed T with lam_c v lam_e <= T <= J).
HGBh (mutant): the same at the next atom's HEAD edges (c a run head over t0). HGBp (mutant): the same with t0 a PREVIOUS atom of t (S-edge c1 -> e1 with t0, t <= c1, t <= e1). cc416.py = cc415.py + HJP: SAT = some edge atom t with Q_t = J != top and a next atom t0 (S-edge c1 -> e1,
t, t0 <= c1, t0 <= e1) with F(t0,J) not <= J. HJPa (mutant): the same without Q_t = J. cc415.py = cc414.py + the split of SomeNextOutQ. high(t): Q_t in {J, top}; low otherwise.
SH: SAT = W_PC and every edge atom low (SomeHigh refuted). SHe (mutant): SAT = some edge atom low.
HN: SAT = some edge atom with Q_t = J (high, J != top) failing NextOutQ (HighNext refuted).
HNl (mutant): SAT = some low edge atom failing NextOutQ. cc414.py = cc413.py + SNQ / SNQe (independent one-hot encoding of brief run 57's SomeNextOutQ(2)).
World: the PlaneCap frame + region HT at every carried trace-meet edge (W_PC; default PCC world). next(t) = atoms t0 != t
with an S-edge c1 -> e1, t, t0 <= c1, t0 <= e1. NextOutQ(t) fails iff Q_t != top and some carried edge (c,e,t0) of S
with t0 in next(t) has e not <= F(t0,Q_t) v t0. SNQ: SAT = every edge atom fails NextOutQ (SomeNextOutQ refuted).
SNQe (mutant): SAT = some edge atom fails NextOutQ. cc413.py = cc412.py + HQJ: no region HT; outputs at every prefixed T at the carried edges over the selected
atom t, and only the output at T = J (when J is F_t0-prefixed) at the carried edges over each atom t0 next to t; SAT = a
HeadGapQ failure at t (one-hot second encoding of ej411 NCHQxoyj). cc412.py = cc411.py + HQW: no region HT; hinge outputs e <= F(t0,T) v t0 at every F_t0-prefixed
T >= lam_c v lam_e only at the carried edges over the selected atom t and over the atoms next to t (NA as FJPn); SAT =
Q_t != top and some head edge (c,e,t) of S with e <= F(t,Q_t) v t (a HeadGapQ failure). One-hot second encoding of
ej410 NCHQxy. HQWl: the same with outputs only over t (mutant). cc411.py = cc410.py + FJPn (FJ with region HT only at the carried edges over the selected atom t and
over every atom t0 NEXT to t: some S-edge c0 -> e0 with t, t0 <= c0 and t0 <= e0, t0 != t; one-hot second encoding of
brief 56's FJnxt); FJPp the same with the PREVIOUS atom (S-edge c0 -> e0 with t0 <= c0, e0 and t <= e0: t0's carried edge
enters t's head junction; the mutant); FJPa: FJ with NO region HT, only the hinge outputs e <= F(t0,T) v t0 at every carried
trace-meet edge (c,e,t0) and every F_t0-prefixed T >= lam_c v lam_e (brief 56's FJoutAll). cc410.py = cc409.py + FJPo (FJP with region HT only at the carried edges over the OTHER edge atoms,
not over the selected t). cc409.py = cc408.py + FJPl (FJP with region HT only at the carried edges over the SELECTED atom t;
SAT = J F_t-prefixed, F(t,J) v t v Pi uncapped, carried edges over t region-clean, other atoms unconstrained) and QJEl
(the same localization of QJE). cc408.py = verdict393/cc407.py + CarriedCap sub-step columns, all in PlaneCap's world (min1, change-free,
<= 3 edge atoms, carried region HT, J != top unless 't'). JV(x) one-hot exact J (least upper bound of the S-lines). SEL(t)
selects one edge atom.
  QJE : SAT = some edge atom t with Q_t != top and Q_t != J (refutes "Q_t != top => Q_t = J").       QJEt: J != top dropped.
  FJP : SAT = some edge atom t with J F_t-prefixed and h(F(t,J) v t v Pi) >= 4 (refutes "J F_t-prefixed => F(t,J) <= Pi").  FJPt: mutant.
  FJA : SAT = some edge atom t with h(F(t,J) v t v Pi) >= 4 (no prefixedness; refutes the unconditional form).
"""
"""§34.3z³⁹³ verdict cc407.py = direct391/cc404.py + PlaneCap columns (one-hot; written from brief run 55's statement,
independently of the brief's ej403/cc406). World of every PC column: S nonempty, successor-closed AND min1 (every S-row
has exactly one S-successor and at least one S-predecessor), no change edge, at most 3 edge atoms, region HT at every
CARRIED trace-meet edge (guard AI as RGS), J = join of the S-lines != top (dropped in the t mutants).
EA(t) exact edge atom (some S-edge c -> e with t <= c, e, t <= u); PI(x) one-hot exact join of the edge atoms; QT(t,T) exact
Q_t (least F_t-prefixed bound of the lines of the S-rows above t, the §392 block); cap(t) <=> h(F(t,Q_t) v t v PI) <= 3.
  PCE : SAT = every edge atom fails cap (PlaneCapE(2) fails).      PCEt: same, J != top dropped (mutant).
  PCQ : SAT = some edge atom with Q_t != top fails cap (PlaneCapQ(2) fails).   PCQt: same, J != top dropped (mutant).
  PCH : SAT = the hypothesis world alone has a model.
Replay: brute force on the returned S (min1, change-free, <= 3 edge atoms, carried region HT, J, Q_t, cap).
"""
"""§34.3z³⁸⁹ cc400.py = cc399.py + RGH (run heads: region HT only at trace-meet edges (c,e,t) whose source c has NO
S-in-edge p -> c with t <= p; AI exact, so the negated guard is sound).
cc399.py = cc398.py + RGO (not CT(e): the TARGET has no change in-edge) and RGS (the source c has an in-edge
p -> c in S with t <= p, i.e. the same atom t is carried into c: atom-run interior; AI(t,c) exact).
cc398.py = verdict388/cc397.py + RegionGlue ablations of RGU (JTMU(2)), run with world HU0. A change edge
p -> c of S has p ^ c ^ u = 0 (no atom t <= p ^ c with t <= u); CHE, CT(c) (c has a change in-edge in S) and CS(e) (e has
a change out-edge in S) are exact (iff). The region clause of RGU is applied only at trace-meet edges (c,e,t) with:
  RGC  CT(c): the source is a change target (the first edge of a run after a change edge).
  RGN  not CT(c): the source has no change in-edge (run interiors).
  RGD  CS(e): the target is a change source (the last edge of a run before a change edge).
  RG1  t = A1, one chosen atom (one-hot): region HT for one atom only.
  RGM  not CT(c) and not CS(e): the edge is interior to a run on both sides.
SAT = HU0 world, S nonempty successor-closed, lines below z != top, the restricted region HT. Replay: brute force on S.
"""
"""§34.3z³⁸⁸ verdict cc397.py = cc396.py + RGV (vacuity of JTMU: RGU without the J != top witness; SAT = the JTMU
hypothesis has a model with a nonempty successor-closed S; replay as RGU minus the J check).
cc396.py = direct387/cc393.py + columns written by the worker from brief run 53's statements,
independently of brief388/probes/cc395.py. Least bounds are encoded EXPLICITLY (one-hot), not through witnesses:
  PF(t,T)  <=> F(t,T) <= T (exact, iff over the one-hot f).
  Ub(t,z1,z2,x) one-hot over x >= z1 v z2 (z1 != z2 of height k+1, t <= z1 ^ z2): x is F_t-prefixed and below every
           F_t-prefixed T >= z1 v z2, i.e. x = hingeTop F t z1 z2 (unique: prefixed bounds are meet-closed, top is one).
  ACT(t,z1,z2) <= S(c), S(e), E(c,e), LAND(c,z1), LAND(e,z2), t <= c ^ e (static).
  RGU (JTMU(2)): SAT = world flags (run HU0), nonempty successor-closed S, J = join of S-lines != top, and for every
       trace-meet edge (c,e,t) (t <= u = F(0,top)) no pin F(t,B) <= t at h B >= k+2, lam_c <= B <= Ub.
  RGE (mutant JTMUe): the same with the region cut to lam_c <= B <= lam_c v lam_e.
  RGB (JTMUB(2)): RGU plus HB (every S-edge c -> e, every T >= lam_c v lam_e with F(0,T) <= T: e ^ F(0,T) != 0); run
       with world none.
  JDJ (JDO(2)): J exact (one-hot Jv, least upper bound of the S-lines), Jv != top; trace atoms TR(t) <=> t <= u and t
       below an S-row (exact); T_joint one-hot (least T >= J with F(t,T) <= T for every trace atom); HO at every
       trace-meet edge and every F_t-prefixed T >= lam_c v lam_e (e <= F(t,T) v t); JDu (no pin at the high points
       B >= t of the F_t-descent from T_joint, descent forced from T_joint). Run with world HU0.
Replay (all four): exact brute force on the solver's own S (rows read from the model): successor-closed, lines not
joining to top, hypothesis recomputed with brute-force least bounds and descents.
"""
"""§34.3z³⁸⁷ cc393.py = cc392.py + JTMn (JTM without the acyclicity certificate above atoms; replay skips that check). cc392.py = cc391.py + JTLu (JTL plus u = F(⊥,⊤) ≠ ⊥; meant for world none, to ask whether HU0 is used beyond making u nonzero). cc391.py = cc390.py + JTLn (JTL without the acyclicity certificate above atoms: world clause dropped; replay skips the acyclicity check). cc390.py = cc389.py + JTM (HT-up at a trace atom t only at columns above the source line lam_c of an S-edge c -> e with t <= c and t <= e) and JTMt (above the target line lam_e of such an edge); aux vars UT(t) <= t <= u, PN(t,B) <= pin, AB(t,z1) <= a pin at some B >= z1. cc389.py = cc388.py + JTL (HT-up at a trace atom t only at columns above the line of a row of S containing t). cc388.py = cc387.py + JTX (HT-up at the trace atoms only at columns that are edge joins of S). cc387.py = verdict385/cc386.py + TraceJoinTop ablations (SAT = counterexample, lines of S below some z != top):
JTE: HT-up at the trace atoms only at columns B above some edge join lam_c v lam_e of an edge c -> e inside S.
JT4: HT-up at the trace atoms only at columns of height exactly k + 2.
JTJ (mutant): HT-up at the trace atoms only at columns B above the join of all lines of S (via B >= z for the witness z).
AJ(B) is forced true whenever B is above an edge join of S (one-directional; extra truth only adds HT), so UNSAT is sound
and SAT is replayed by brute force.
"""
"""§34.3z³⁸⁵ verdict cc386.py = direct383/cc383f.py + columns written from the statements (worker's encoding):
JTT (TraceJoinTop(2)): SAT = relaxed world (HU0 world + acyclic above every atom), a nonempty row set S in which every
row has an S-successor, HT-up at every atom t <= u below a row of S, and some z != top above every line of S.
TRX (TraceResChange(2)): SAT = same S, trace HT, u = F(0,top) not flat, and no edge c -> e inside S with
c ^ e ^ u = 0 has a full line (F(lam_c, top) = top).
Replays: brute force over successor cores (JTT) and over simple cycles with all member pairs checked (TRX).
"""
"""§34.3z³⁸³ cc383f.py = cc383e.py + column RLT = RLBc plus HT-up at the trace atoms of S (atoms t ≤ u below a row of S):
the ResLine ablation (SAT = ResLine needs HT at atoms outside the trace atoms). Run with world HU0.
"""
"""§34.3z³⁸³ cc383e.py = cc383d.py + column RLBc = RLB plus no cycle above an atom (ResLine mutant in the relaxed world: run
with world HU0; SAT expected wherever HT at the atoms is what ResLine uses).
"""
"""§34.3z³⁸³ cc383d.py = cc383c.py + column RLB (ResLine(2), one-hot: SAT = a nonempty successor-closed row set S, u = F(⊥,⊤)
not flat (F(⊥,u) ≠ ⊥), and no row c ∈ S whose line λ_c is a bridge). Replay: brute force over the largest successor-closed
set of rows whose lines are not bridges.
"""
"""§34.3z³⁸³ cc383c.py = cc383b.py + column UFT (FullU ablation, one-hot: SAT = no cycle above an atom, a successor-closed
nonempty row set S, u = F(⊥,⊤) not full, and HT-up (columns of height ≥ k+2 above t) at every atom t ≤ u lying below a row
of S). Run with world HU0. Replay: brute force (largest successor-closed set of rows whose trace atoms satisfy HT-up).
"""
"""§34.3z³⁸³ cc383b.py = cc383.py + column BND (BandBridge(2): SAT = a cycle with no bridge r, F(⊥,⊤)-descent point p = F(⊥,u),
p ≤ r ≤ F(p,⊤); at descent 2 the band is [⊥,u] and the column is HubBridge). Earlier: cc383.py = verdict382/cc382w.py + column TRF (TraceFull(2), second encoding): a cycle set S (as HBU) and a
one-hot z with u ≰ z and c ⊓ u ≤ z for every c in S (u = F(⊥,⊤) read off the one-hot f(⊥,⊤,·)). SAT refutes TraceFull(2).
"""
"""§34.3z³⁸² cc382w.py (worker) = brief382 cc382.py + column UFL: SAT = a cycle (as HBU) AND u = F(⊥,⊤) is not full
(F(u,⊤) ≠ ⊤): clause ¬f(⊥,⊤,w) ∨ ¬f(w,⊤,⊤) for every w. SAT refutes FullU(2).
"""
"""brief382 cc382.py = direct381/cc25.py + the hub columns of brief run 51 (u = F(⊥,⊤), the top of row ⊥'s image).
  HBU : SAT = the height-k rows carry a cycle (nonempty successor-closed S, as CY) AND no bridge r ≤ u
        (no r ≤ F(⊥,⊤) with F(⊥,r) = ⊥ and F(r,⊤) = ⊤).           SAT refutes HubBridge(2) (run under HU1).
  HBS : mutant: the same with only bridges r < u STRICTLY below u forbidden (u itself may be a bridge).
        SAT refutes "a bridge lies strictly below u" (banked HU_1 models on #18 and #14 already refute it).
  UBR : mutant: a cycle AND u is not a bridge (¬(F(⊥,u) = ⊥ ∧ F(u,⊤) = ⊤)).  SAT refutes "u is a bridge"
        (refuted on #18 by s377_limitwitness_k2_c7_18).
  UJN : SAT = a nonempty successor-closed S of rows in which NO S-edge c -> e has u ≤ λ_c ⊔ λ_e, plus CC's order
        certificate (no cycle among the rows above any atom). Forbid-for-all over S-edges, so any cycle inside S
        refutes UJoin(2) ("every cycle has an edge whose join lies above F(⊥,⊤)"). Run under HU0.
  ULN : mutant (single line): S successor-closed with u ≰ λ_c for every c ∈ S, plus the CC certificate.
        SAT refutes ULine(2) (refuted by banked models on #18, #14 and closure 7 22 11 20 #18).
  Encoding of "u ≤ z": Uz(z) is implied by f(⊥,⊤,w) for every w ≤ z; forbidding Uz(z) forces u ≰ z (sound both ways
  for UNSAT; every SAT model is replayed by brute force, and by brief382/probes/vrf382.py).
§34.3z³⁸¹ cc25.py = verdict380/cc23.py + column IHS (HingeSide(2)): EXB + at every chosen edge c -> e no hinge pin
in either orientation: no w with h w >= k+2, w <= J, (λ_e <= w or λ_c <= w), and an atom a <= λ_c ⊓ λ_e with
F(⊥,w) = a and F(a,w) <= a. SAT refutes HingeSide(2).
§34.3z³⁸⁰ cc23.py = cc22.py + column IPH (HingePin(2)).
  IPH : EXB + at every chosen edge c -> e, no hinge pin: no w with λ_e <= w <= J, h w >= k+2, and an atom a <= λ_e with
        F(⊥,w) = a and F(a,w) <= a.   SAT refutes HingePin(2) (HingePin ⟹ TargetPin; mutant IntervalPin, SAT on #14).
cc22.py = cc21.py + columns IPX, IPU (IntervalPin(2)).
  IPX : EXB + at every chosen edge c -> e, no atom a and column B with a <= B, h B >= k+2, λ_c <= B <= J = λ_c ⊔ λ_e
        and F(a,B) <= a.   SAT refutes IntervalPin(2). (Its stronger sibling AtomPin, B = J, is refuted on #18.)
  IPU : the same with B in [λ_c, J] or [λ_e, J].   SAT refutes IntervalPin2(2).
  IPE : the same with B in [λ_e, J] only (target line).   SAT refutes TargetPin(2).
cc21.py = direct378/cc18.py + exact chosen-cycle columns (verdict on brief run 50, AtomPin(2)).
Chosen cycle: each row q ∈ S picks exactly one out-edge Ch(q,e) (e ∈ S, edge q -> e) and has at least one chosen
in-edge, so the chosen edges form a permutation of S: disjoint simple cycles, and every chosen edge is a cycle edge.
All three columns also carry CC's order certificate (no cycle among the rows above any atom), run under HU0.
  EXB : every chosen edge c -> e is bare (no bridge r <= λ_c ⊔ λ_e).  SAT = an all-bare cycle (vacuity run).
  APX : EXB + every chosen edge is unpinned: no atom a <= J = λ_c ⊔ λ_e with F(a,J) <= a.
        SAT refutes AtomPin(2) ("every all-bare cycle has an edge with a pinned atom below its join").
  APM : EXB + some chosen edge is unpinned (calibrated mutant: refutes every-edge AtomPin; s378 is such a model).
Replay: brute force over all simple cycles of the model (all-bare; pins per edge).
Lineage: §34.3z³⁷⁸ cc18.py = cc17.py + column EJBc: EJB plus "no cycle among the rows above any element of height k − 1"
(CC's order certificate). Run under HU_0: does EdgeJoinBridge need HT at the atoms beyond excluding depth-1 cycles?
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
import sys, json, time, collections, os
CONC = os.environ.get('CONC', 'J')
PCC = ('PCE', 'PCQ', 'PCEt', 'PCQt', 'PCH', 'QJE', 'QJEt', 'FJP', 'FJPt', 'FJA', 'FJPl', 'QJEl', 'FJPo', 'FJPn', 'FJPp', 'FJPa', 'HQW', 'HQWl', 'HQJ', 'SNQ', 'SNQe', 'SH', 'SHe', 'HN', 'HNl', 'HJP', 'HJPa', 'HGB', 'HGBp', 'HGBh', 'QLE', 'QLEn', 'SHn', 'SNQn', 'QD', 'QDe', 'QDn', 'QC', 'QCn', 'QM', 'QMn', 'HD', 'HDn', 'SF', 'SFe', 'SFn', 'FD', 'FDn', 'QE', 'QEn', 'QEo', 'QEx', 'QEn1', 'QEp1')
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from pysat.solvers import Cadical153
from tight_probe import lattices
import os as _os; PCDROP = set(filter(None, _os.environ.get('PCDROP', '').split(','))); print('PCDROP', sorted(PCDROP), flush=True)
argv = sys.argv[1:]; k = int(argv[0]); COLS = argv[1].split(','); WORLD = argv[2]; rest = argv[3:]
part = None
if 'part' in rest:
    j = rest.index('part'); part = (int(rest[j + 1]), int(rest[j + 2])); rest = rest[:j] + rest[j + 3:]
ONLY = None
if 'only' in rest:
    j = rest.index('only'); ONLY = set(int(t) for t in rest[j + 1].split(',')); rest = rest[:j] + rest[j + 2:]
print('brief390 cc401: CONC =', CONC, '(J: SAT needs lines below z != top; hub: z also F_u-prefixed, u = F(0,top), i.e. T_u != top; joint: z F_t-prefixed for every trace atom, i.e. T_joint != top). New columns: RGSH = RGS (region HT only at carried trace-meet edges) with CONC hub; HGL = HU0-world HO (every hinge output e <= F(t,T) v t at every F_t-prefixed T >= lam_c v lam_e of every trace-meet edge) with J exact != top; NCR = RGU (full region HT) plus: S has no change edge; NCS = RGS plus no change edge (mutant of NCR); HBC = RGU plus HB only at change edges (run world none); TA2 = RGV (HU0, nonempty successor-closed S, full region HT, NO J condition) plus: the trace-meet S-edges carry at most 2 distinct atoms (SAT refutes AtomTriangle(2)); TA3 = the same with at most 3 (mutant); NC3 = NCR (full region HT, no change edge, J exact != top) plus at most 3 edge atoms (run world none: SAT refutes TriangleNoWorld(2)).', flush=True)
print('k', k, 'cols', COLS, 'world', WORLD, 'corpus', rest, 'part', part, '| SAT meanings: HBU = a cycle and no bridge below u=F(⊥,⊤) (refutes HubBridge); HBS = no bridge strictly below u (mutant); UBR = a cycle and u not a bridge (mutant); UJN = succ-closed S, no S-edge join above u, no cycle above an atom (refutes UJoin); ULN = no S-line above u (mutant ULine); UJB = succ-closed S in which no S-edge has u <= J and a bridge <= J (refutes UJB: some u-carrying edge is not bare); CY = a cycle exists; UFL = a cycle and F(u,⊤) ≠ ⊤ (refutes FullU)', flush=True)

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
    import os
    if os.environ.get('FIX'):
        Mf = json.load(open(os.environ['FIX'])); Mf = Mf[0] if isinstance(Mf, list) else Mf
        assert Mf['sets'] == L.S, 'FIX: lattice mismatch'
        for x in range(n):
            for y in range(n): add([f(x, y, Mf['F'][x][y])])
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
        if col in ('EXB', 'APX', 'APM', 'IPX', 'IPU', 'IPE', 'IPH', 'IHS'):
            Ch = lambda a, b: v('Ch', a, b)
            add([-Sm(q)] + [Ch(q, e) for e in rowsk if e != q])
            add([-Sm(q)] + [Ch(p, q) for p in rowsk if p != q])
            for e in rowsk:
                if e != q: add([-Ch(q, e), v('So', q, e)]); add([-Ch(q, e), Sm(q)])
            oth = [e for e in rowsk if e != q]
            for i1 in range(len(oth)):
                for i2 in range(i1 + 1, len(oth)): add([-Ch(q, oth[i1]), -Ch(q, oth[i2])])
        else: add([-Sm(q)] + [v('So', q, e) for e in rowsk if e != q])
        for e in rowsk:
            if e != q: iff_and(v('So', q, e), [Sm(e), E(q, e)])
        if col == 'CCt':
            add([-Sm(q)] + [v('Si', q, p) for p in rowsk if p != q])
            for p in rowsk:
                if p != q: iff_and(v('Si', q, p), [Sm(p), E(p, q)])
    if col == 'EJL':
        for r in range(n):
            for z in range(n):
                if le[r][z]: add([-f(0, r, 0), -f(r, top, top), v('Bz', z)])
        for c in rowsk:
            for z1 in lows:
                if le[c][z1] and z1 != c: add([-Sm(c), -LAND(c, z1), -v('Bz', z1)])
    if col in ('EJB', 'EJBc'):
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
    if col in ('EXB', 'APX', 'APM', 'IPX', 'IPU', 'IPE', 'IPH', 'IHS'):
        for r in range(n):
            for z in range(n):
                if le[r][z]: add([-f(0, r, 0), -f(r, top, top), v('Bz', z)])
        atoms = [a0 for a0 in range(n) if h[a0] == 1]
        PIN = lambda a0, J: v('Pin', a0, J)
        for J in range(n):
            if h[J] < k + 2: continue
            for a0 in atoms:
                if le[a0][J]: iff_or(PIN(a0, J), [f(a0, J, w) for w in range(n) if le[w][a0]])
        for c in rowsk:
            for e in rowsk:
                if c == e: continue
                ch = v('Ch', c, e)
                for z1 in lows:
                    if not le[c][z1] or z1 == c: continue
                    for z2 in lows:
                        if not le[e][z2] or z2 == e or not le[e][z1]: continue
                        J = L.join[z1][z2]
                        base = [-ch, -Sm(c), -LAND(c, z1), -LAND(e, z2)]
                        add(base + [-v('Bz', J)])
                        if col == 'IHS':
                            for w in range(n):
                                if h[w] < k + 2 or not le[w][J] or not (le[z2][w] or le[z1][w]): continue
                                for a0 in atoms:
                                    if le[a0][z2] and le[a0][z1] and le[a0][w]: add(base + [-f(0, w, a0), -PIN(a0, w)])
                        if col == 'IPH':
                            for w in range(n):
                                if h[w] < k + 2 or not le[w][J] or not le[z2][w]: continue
                                for a0 in atoms:
                                    if le[a0][z2] and le[a0][w]: add(base + [-f(0, w, a0), -PIN(a0, w)])
                        if col in ('IPX', 'IPU', 'IPE'):
                            for B in range(n):
                                if h[B] < k + 2 or not le[B][J] or not ((col != 'IPE' and le[z1][B]) or (col != 'IPX' and le[z2][B])): continue
                                for a0 in atoms:
                                    if le[a0][B]: add(base + [-PIN(a0, B)])
                        if col == 'APX':
                            for a0 in atoms:
                                if le[a0][J] and h[J] >= k + 2: add(base + [-PIN(a0, J)])
                        if col == 'APM':
                            add(base + [-v('W', c, e)] + [v('Wn', c, e, J)])
                            for a0 in atoms:
                                if le[a0][J] and h[J] >= k + 2: add([-v('Wn', c, e, J), -PIN(a0, J)])
        if col == 'APM':
            add([v('W', c, e) for c in rowsk for e in rowsk if c != e])
            for c in rowsk:
                for e in rowsk:
                    if c != e: add([-v('W', c, e), v('Ch', c, e)])
    if col in ('JTM', 'JTMt', 'JTMn'):
        zs = [z for z in range(n) if z != top]
        add([v('JZ', z) for z in zs])
        for z in zs:
            for c in rowsk:
                for z1 in lows:
                    if le[c][z1] and z1 != c and not le[z1][z]: add([-v('JZ', z), -Sm(c), -LAND(c, z1)])
        atoms = [t for t in range(n) if h[t] == 1]
        for t in atoms:
            for w in range(n):
                if le[t][w]: add([-f(0, top, w), v('UT', t)])
            for B in range(n):
                if h[B] >= k + 2 and le[t][B]:
                    for z in range(n):
                        if le[z][t]: add([-f(t, B, z), v('PN', t, B)])
                    for z1 in lows:
                        if le[z1][B]: add([-v('PN', t, B), v('AB', t, z1)])
        for c in rowsk:
            for e in rowsk:
                if c == e: continue
                for t in atoms:
                    if not (le[t][c] and le[t][e]): continue
                    q = c if col in ('JTM', 'JTMn') else e
                    for z1 in lows:
                        if le[q][z1] and z1 != q:
                            add([-Sm(c), -Sm(e), -E(c, e), -LAND(q, z1), -v('UT', t), -v('AB', t, z1)])
    if col == 'JTLu': add([-f(0, top, 0)])
    if col in ('JTL', 'JTLn', 'JTLu'):
        zs = [z for z in range(n) if z != top]
        add([v('JZ', z) for z in zs])
        for z in zs:
            for c in rowsk:
                for z1 in lows:
                    if le[c][z1] and z1 != c and not le[z1][z]: add([-v('JZ', z), -Sm(c), -LAND(c, z1)])
        for c in rowsk:
            for z1 in lows:
                if not (le[c][z1] and z1 != c): continue
                for t in range(n):
                    if h[t] != 1 or not le[t][c]: continue
                    for w in range(n):
                        if not le[t][w]: continue
                        for B in range(n):
                            if h[B] >= k + 2 and le[z1][B]:
                                for z in range(n):
                                    if le[z][t]: add([-Sm(c), -LAND(c, z1), -f(0, top, w), -f(t, B, z)])
    if col in ('JTE', 'JT4', 'JTJ', 'JTX'):
        if col in ('JTE', 'JTX'):
            for c1 in rowsk:
                for e1 in rowsk:
                    if c1 == e1: continue
                    for z1 in lows:
                        if not (le[c1][z1] and le[e1][z1] and z1 != c1): continue
                        for z2 in lows:
                            if not (le[e1][z2] and z2 != e1 and z2 != z1): continue
                            J = L.join[z1][z2]
                            add([-Sm(c1), -Sm(e1), -E(c1, e1), -LAND(c1, z1), -LAND(e1, z2), v('JN', J)])
            for J in range(n):
                for B in range(n):
                    if le[J][B]: add([-v('JN', J), v('AJ', B)])
        zs = [z for z in range(n) if z != top]
        add([v('JZ', z) for z in zs])
        for z in zs:
            for c in rowsk:
                for z1 in lows:
                    if le[c][z1] and z1 != c and not le[z1][z]: add([-v('JZ', z), -Sm(c), -LAND(c, z1)])
        for c in rowsk:
            for t in range(n):
                if h[t] != 1 or not le[t][c]: continue
                for w in range(n):
                    if not le[t][w]: continue
                    for B in range(n):
                        if h[B] >= k + 2 and le[t][B]:
                            if col == 'JT4' and h[B] != k + 2: continue
                            guard = [-v('AJ', B)] if col == 'JTE' else [-v('JN', B)] if col == 'JTX' else ([-v('JZ', z) for z in zs if not le[z][B]] if False else [])
                            for z in range(n):
                                if le[z][t]:
                                    if col == 'JTJ':
                                        for zz in zs:
                                            if le[zz][B]: add([-Sm(c), -f(0, top, w), -f(t, B, z), -v('JZ', zz)])
                                    else: add([-Sm(c), -f(0, top, w), -f(t, B, z)] + guard)
    if col in ('JTT', 'TRX'):
        for c in rowsk:
            for t in range(n):
                if h[t] != 1 or not le[t][c]: continue
                for w in range(n):
                    if not le[t][w]: continue
                    for B in range(n):
                        if h[B] >= k + 2 and le[t][B]:
                            for z in range(n):
                                if le[z][t]: add([-Sm(c), -f(0, top, w), -f(t, B, z)])
    if col == 'JTT':
        zs = [z for z in range(n) if z != top]
        add([v('JZ', z) for z in zs])
        for z in zs:
            for c in rowsk:
                for z1 in lows:
                    if le[c][z1] and z1 != c and not le[z1][z]: add([-v('JZ', z), -Sm(c), -LAND(c, z1)])
    if col == 'TRX':
        for w in range(n): add([-f(0, top, w), -f(0, w, 0)])
        for c in rowsk:
            for e in rowsk:
                if c == e: continue
                m = L.meet[c][e]
                for w in range(n):
                    if L.meet[m][w] != 0: continue
                    for z1 in lows:
                        if le[c][z1] and z1 != c and le[e][z1]:
                            add([-Sm(c), -Sm(e), -E(c, e), -f(0, top, w), -LAND(c, z1), -f(z1, top, top)])
    if col == 'RLT':
        for c in rowsk:
            for t in range(n):
                if h[t] != 1 or not le[t][c]: continue
                for w in range(n):
                    if not le[t][w]: continue
                    for B in range(n):
                        if h[B] >= k + 2 and le[t][B]:
                            for z in range(n):
                                if le[z][t]: add([-Sm(c), -f(0, top, w), -f(t, B, z)])
    if col in ('RLB', 'RLBc', 'RLT'):
        for w in range(n): add([-f(0, top, w), -f(0, w, 0)])
        for r in range(n): add([-f(0, r, 0), -f(r, top, top), v('Br', r)])
        for c in rowsk:
            for z1 in lows:
                if le[c][z1] and z1 != c: add([-Sm(c), -LAND(c, z1), -v('Br', z1)])
    if col == 'UFT':
        for w in range(n): add([-f(0, top, w), -f(w, top, top)])
        for c in rowsk:
            for t in range(n):
                if h[t] != 1 or not le[t][c]: continue
                for w in range(n):
                    if not le[t][w]: continue
                    for B in range(n):
                        if h[B] >= k + 2 and le[t][B]:
                            for z in range(n):
                                if le[z][t]: add([-Sm(c), -f(0, top, w), -f(t, B, z)])
    if col == 'BND':
        for w in range(n):
            for p0 in range(n): add([-f(0, top, w), -f(0, w, p0), v('Pv', p0)])
        for r in range(n): add([-f(0, r, 0), -f(r, top, top), v('Br', r)])
        for p0 in range(n):
            for Q in range(n):
                if not le[p0][Q]: continue
                for r in range(n):
                    if le[p0][r] and le[r][Q]: add([-v('Pv', p0), -f(p0, top, Q), -v('Br', r)])
    if col == 'TRF':
        add([v('Zt', z) for z in range(n)])
        for z in range(n):
            for w in range(n):
                if le[w][z]: add([-v('Zt', z), -f(0, top, w)])
                for c in rowsk:
                    if not le[L.meet[c][w]][z]: add([-v('Zt', z), -f(0, top, w), -Sm(c)])
    if col == 'UFL':
        for w in range(n): add([-f(0, top, w), -f(w, top, top)])
    if col in ('HBU', 'HBS', 'UBR'):
        for w in range(n):
            if col == 'UBR': add([-f(0, top, w), -f(0, w, 0), -f(w, top, top)])
            else:
                for r in range(n):
                    if le[r][w] and (col == 'HBU' or r != w): add([-f(0, top, w), -f(0, r, 0), -f(r, top, top)])
    if col in ('UJN', 'ULN'):
        Uz = lambda z: v('Uz', z)
        for z in range(n):
            for w in range(n):
                if le[w][z]: add([-f(0, top, w), Uz(z)])
        if col == 'ULN':
            for c in rowsk:
                for z1 in lows:
                    if le[c][z1] and z1 != c: add([-Sm(c), -LAND(c, z1), -Uz(z1)])
        else:
            for c in rowsk:
                for e in rowsk:
                    if c == e: continue
                    ce = E(c, e)
                    for z1 in lows:
                        if not le[c][z1] or z1 == c or not le[e][z1]: continue
                        for z2 in lows:
                            if not le[e][z2] or z2 == e: continue
                            add([-Sm(c), -Sm(e), -ce, -LAND(c, z1), -LAND(e, z2), -Uz(L.join[z1][z2])])
    if col == 'UJB':
        # UJB (brief382 R5): forbid-for-all over S-internal edges: no edge c -> e of S has BOTH u <= J and a bridge <= J.
        # Uz(z) is forced true when u = F(⊥,⊤) <= z; Bz(z) is forced true when a bridge lies below z.
        # SAT = a successor-closed S (hence a cycle inside S) in which every edge carrying u has a bare join: refutes UJB(2).
        for z in range(n):
            for w in range(n):
                if le[w][z]: add([-f(0, top, w), v('Uz', z)])
        for r in range(n):
            for z in range(n):
                if le[r][z]: add([-f(0, r, 0), -f(r, top, top), v('Bz', z)])
        for c in rowsk:
            for e in rowsk:
                if c == e: continue
                ce = E(c, e)
                for z1 in lows:
                    if not le[c][z1] or z1 == c or not le[e][z1]: continue
                    for z2 in lows:
                        if not le[e][z2] or z2 == e: continue
                        J = L.join[z1][z2]
                        add([-Sm(c), -Sm(e), -ce, -LAND(c, z1), -LAND(e, z2), -v('Uz', J), -v('Bz', J)])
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
    if col in ('CC', 'CCt', 'EJBc', 'EXB', 'APX', 'APM', 'IPX', 'IPU', 'IPE', 'IPH', 'IHS', 'UJN', 'ULN', 'UFT', 'RLBc', 'RLT', 'JTT', 'TRX', 'JTE', 'JT4', 'JTJ', 'JTX', 'JTL', 'JTM', 'JTMt', 'JTLu'):
        for s0 in range(n):
            if h[s0] != k - 1: continue
            A = [q for q in rowsk if le[s0][q]]
            B = lambda a, b: v('B', s0, a, b)
            for a in A:
                add([-B(a, a)])
                for b in A:
                    if a != b: add([-E(a, b), B(a, b)])
                    for c in A: add([-B(a, b), -B(b, c), B(a, c)])
    if col in ('RGU', 'RGE', 'RGB', 'JDJ', 'RGV', 'RGC', 'RGN', 'RGD', 'RG1', 'RGM', 'RGO', 'RGS', 'RGH', 'RGSH', 'HGL', 'NCR', 'NCS', 'HBC', 'TA2', 'TA3', 'NC3', 'OH1', 'OA1', 'OHO', 'OHQ', 'OHZ', *PCC):
        atoms = [t for t in range(n) if h[t] == 1]
        mids = [z for z in range(n) if h[z] == k + 1]
        PF = lambda t, T: v('PF', t, T)
        for t in atoms + [0]:
            for T in range(n): iff_or(PF(t, T), [f(t, T, w) for w in range(n) if le[w][T]])
        UTx = lambda t: v('UTx', t)
        for t in atoms: iff_or(UTx(t), [f(0, top, w) for w in range(n) if le[t][w]])
        PNx = lambda t, B: v('PNx', t, B)
        for t in atoms:
            for B in range(n):
                if h[B] >= k + 2: iff_or(PNx(t, B), [f(t, B, w) for w in range(n) if le[w][t]])
    if col in ('RGC', 'RGN', 'RGD', 'RG1', 'RGM', 'RGO', 'RGS', 'RGH', 'RGSH', 'NCR', 'NCS', 'HBC', 'TA2', 'TA3', 'NC3', 'OH1', 'OA1', 'OHO', 'OHQ', 'OHZ', *PCC):
        CHE = lambda a, b: v('CHE', a, b)
        for a0 in rowsk:
            for b0 in rowsk:
                if a0 == b0: continue
                iff_and(CHE(a0, b0), [Sm(a0), Sm(b0), E(a0, b0)] + [-UTx(t) for t in atoms if le[t][L.meet[a0][b0]]])
        for c in rowsk:
            iff_or(v('CT', c), [CHE(p0, c) for p0 in rowsk if p0 != c])
            iff_or(v('CS', c), [CHE(c, f0) for f0 in rowsk if f0 != c])
        if col in ('RGS', 'RGH', 'RGSH', 'NCS', 'OH1', 'OHO', 'OHQ', 'OHZ', *PCC):
            for t in atoms:
                for c in rowsk:
                    if le[t][c]: iff_or(v('AI', t, c), [v('AIp', t, p0, c) for p0 in rowsk if p0 != c and le[t][p0]])
                    for p0 in rowsk:
                        if p0 != c and le[t][p0] and le[t][c]: iff_and(v('AIp', t, p0, c), [Sm(p0), Sm(c), E(p0, c), UTx(t)])
        if col in ('OH1', 'OHO', 'OHQ'):                              # §34.3z³⁹¹: HA(c,e,t) selects one region-clean run head
            hs = [(c, e, t) for c in rowsk for e in rowsk if c != e for t in atoms if le[t][c] and le[t][e]]
            add([v('HA', c, e, t) for (c, e, t) in hs])
            for (c, e, t) in hs:
                for lit in (Sm(c), Sm(e), E(c, e), UTx(t), -v('AI', t, c)): add([-v('HA', c, e, t), lit])
        if col == 'OA1':                              # §34.3z³⁹¹: one edge atom A1 (exact: some S-edge over it) whose edges are all region-clean
            for t in atoms:
                iff_or(v('ASx', t), [v('ASe', c, e, t) for c in rowsk for e in rowsk if c != e and le[t][c] and le[t][e]])
                for c in rowsk:
                    for e in rowsk:
                        if c != e and le[t][c] and le[t][e]: iff_and(v('ASe', c, e, t), [Sm(c), Sm(e), E(c, e), UTx(t)])
            add([v('A1', t) for t in atoms])
            for t in atoms: add([-v('A1', t), v('ASx', t)])
            for i1 in range(len(atoms)):
                for i2 in range(i1 + 1, len(atoms)): add([-v('A1', atoms[i1]), -v('A1', atoms[i2])])
        if col == 'RG1':
            add([v('A1', t) for t in atoms])
            for i1 in range(len(atoms)):
                for i2 in range(i1 + 1, len(atoms)): add([-v('A1', atoms[i1]), -v('A1', atoms[i2])])
    def guard(c, e, t):
        if col == 'RGC': return [-v('CT', c)]
        if col == 'RGN': return [v('CT', c)]
        if col == 'RGD': return [-v('CS', e)]
        if col == 'RG1': return [-v('A1', t)]
        if col == 'RGM': return [v('CT', c), v('CS', e)]
        if col == 'RGO': return [v('CT', e)]
        if col in ('FJPl', 'QJEl'): return [-v('AI', t, c), -v('SEL', t)]
        if col == 'FJPo': return [-v('AI', t, c), v('SEL', t)]
        if col == 'QEo': return [-v('AI', t, c), -v('QS', t)]
        if col == 'QEx': return [-v('AI', t, c), v('QS', t)]
        if col in ('QEn1', 'QEp1'): return [-v('AI', t, c), -v('QNA', t)]
        if col in ('FJPn', 'FJPp'): return [-v('AI', t, c), -v('NA', t)]
        if col in ('RGS', 'RGSH', 'NCS', *PCC): return [-v('AI', t, c)]
        if col == 'RGH': return [v('AI', t, c)] if ('AI', t, c) in ids else []
        if col == 'OA1': return [-v('A1', t)]
        return []
    def guards(c, e, t):                              # §34.3z³⁹¹: the region clause fires if any listed guard's escape literal is false
        if col == 'OH1': return [[-v('AI', t, c)], [-v('HA', c, e, t)]]
        if col in ('OHO', 'OHQ', 'OHZ', 'FJPa', 'HQW', 'HQWl', 'HQJ', 'QLEn', 'SHn', 'SNQn', 'QDn', 'QCn', 'QMn', 'HDn', 'SFn', 'FDn', 'QEn'): return []                    # §34.3z³⁹²: no region clauses; hinge outputs below
        return [guard(c, e, t)]
    if col in ('TA2', 'TA3', 'NC3', 'OH1', 'OA1', 'OHO', 'OHQ', 'OHZ', *PCC):                     # brief390: the trace-meet S-edges carry at most 2 (TA3: 3) distinct atoms
        import itertools as _it
        cap = 2 if col == 'TA2' else 3                # NC3: at most 3 atoms
        for c in rowsk:
            for e in rowsk:
                if c == e: continue
                for t in atoms:
                    if le[t][c] and le[t][e]: add([-Sm(c), -Sm(e), -E(c, e), -UTx(t), v('AS', t)])
        if 'cap' not in PCDROP or col not in PCC:
            for sub in _it.combinations(atoms, cap + 1): add([-v('AS', t) for t in sub])
    if col in ('NCR', 'NCS', 'NC3', 'OH1', 'OA1', 'OHO', 'OHQ', 'OHZ', *PCC):
        for a0 in rowsk:
            for b0 in rowsk:
                if a0 != b0 and ('chf' not in PCDROP or col not in PCC): add([-CHE(a0, b0)])          # brief390: S has no change edge (every S-edge meet holds an atom <= u)
    if col in ('RGU', 'RGE', 'RGB', 'RGV', 'RGC', 'RGN', 'RGD', 'RG1', 'RGM', 'RGO', 'RGS', 'RGH', 'RGSH', 'NCR', 'NCS', 'HBC', 'TA2', 'TA3', 'NC3', 'OH1', 'OA1', 'OHO', 'OHQ', 'OHZ', *PCC):
        zs = [z for z in range(n) if z != top]
        if col not in ('RGV', 'TA2', 'TA3', 'PCEt', 'PCQt', 'QJEt', 'FJPt'): add([v('JZ', z) for z in zs])
        for z in zs:
            for c in rowsk:
                for z1 in lows:
                    if le[c][z1] and z1 != c and not le[z1][z]: add([-v('JZ', z), -Sm(c), -LAND(c, z1)])
        if (CONC == 'hub' or col == 'RGSH') and col not in ('RGV', 'TA2', 'TA3'):            # brief390: the witness z != top is also F_u-prefixed, u = F(0,top)
            for z in zs:
                for w in range(n):
                    for w2 in range(n):
                        if not le[w2][z]: add([-v('JZ', z), -f(0, top, w), -f(w, z, w2)])
        if CONC == 'joint' and col not in ('RGV', 'TA2', 'TA3'):          # brief390: z is F_t-prefixed for every trace atom t (TRj forced when real)
            for t in atoms:
                for c in rowsk:
                    if le[t][c]: add([-UTx(t), -Sm(c), v('TRj', t)])
                for z in zs:
                    for w2 in range(n):
                        if not le[w2][z]: add([-v('JZ', z), -v('TRj', t), -f(t, z, w2)])
        ACT = lambda t, z1, z2: v('ACT', t, z1, z2)
        used = set()
        for c in rowsk:
            for e in rowsk:
                if c == e: continue
                for z1 in mids:
                    if not (le[c][z1] and le[e][z1]): continue
                    for z2 in mids:
                        if z2 == z1 or not le[e][z2]: continue
                        for t in atoms:
                            if le[t][c] and le[t][e]:
                                for gd in guards(c, e, t): add([-Sm(c), -Sm(e), -E(c, e), -LAND(c, z1), -LAND(e, z2)] + gd + [ACT(t, z1, z2)])
                                used.add((t, z1, z2))
                        if col == 'RGB':
                            ab = v('AE', e, z1, z2)
                            add([-Sm(c), -Sm(e), -E(c, e), -LAND(c, z1), -LAND(e, z2), ab])
                        if col == 'HBC':                      # brief390: HB only at change edges of S
                            ab = v('AE', e, z1, z2)
                            add([-CHE(c, e), -LAND(c, z1), -LAND(e, z2), ab])
        for (t, z1, z2) in sorted(used):
            J2 = L.join[z1][z2]
            if col == 'RGE':
                for B in range(n):
                    if h[B] >= k + 2 and le[z1][B] and le[B][J2]: add([-ACT(t, z1, z2), -UTx(t), -PNx(t, B)])
                continue
            a, b2 = min(z1, z2), max(z1, z2)
            Ub = lambda x: v('Ub', t, a, b2, x)
            ups = [x for x in range(n) if le[J2][x]]
            if ('Ubdone', t, a, b2) not in ids:
                v('Ubdone', t, a, b2)
                add([Ub(x) for x in ups])
                for i1 in range(len(ups)):
                    for i2 in range(i1 + 1, len(ups)): add([-Ub(ups[i1]), -Ub(ups[i2])])
                for x in ups:
                    add([-Ub(x), PF(t, x)])
                    for T in ups:
                        if not le[x][T]: add([-Ub(x), -PF(t, T)])
            for B in range(n):
                if h[B] >= k + 2 and le[z1][B]:
                    for x in ups:
                        if le[B][x]: add([-Ub(x), v('IN', t, z1, z2, B)])
                    add([-ACT(t, z1, z2), -UTx(t), -v('IN', t, z1, z2, B), -PNx(t, B)])
        if col in ('RGB', 'HBC'):
            for e in rowsk:
                for z1 in mids:
                    for z2 in mids:
                        if ('AE', e, z1, z2) not in ids: continue
                        for T in range(n):
                            if le[L.join[z1][z2]][T]:
                                add([-v('AE', e, z1, z2), -PF(0, T)] + [f(0, T, w) for w in range(n) if L.meet[w][e] != 0])
    if col in ('JDJ', 'HGL'):
        Jv = lambda x: v('Jv', x)
        add([Jv(x) for x in range(n)])
        for x in range(n):
            for x2 in range(x + 1, n): add([-Jv(x), -Jv(x2)])
        add([-Jv(top)])
        SL = lambda c, z1: v('SL', c, z1)
        for c in rowsk:
            for z1 in mids:
                if le[c][z1]:
                    add([-SL(c, z1), Sm(c)]); add([-SL(c, z1), LAND(c, z1)])
                    for x in range(n):
                        if not le[z1][x]: add([-Jv(x), -Sm(c), -LAND(c, z1)])
        for y in range(n):
            add([-v('NA', y)] + [SL(c, z1) for c in rowsk for z1 in mids if le[c][z1] and not le[z1][y]])
            for x in range(n):
                if not le[x][y]: add([-Jv(x), v('NA', y)])
        TR = lambda t: v('TR', t)
        for t in atoms:
            for c in rowsk:
                if le[t][c]: iff_and(v('TRc', t, c), [UTx(t), Sm(c)])
            iff_or(TR(t), [v('TRc', t, c) for c in rowsk if le[t][c]])
        TJ = lambda x: v('TJ', x)
        add([TJ(x) for x in range(n)])
        for x in range(n):
            for x2 in range(x + 1, n): add([-TJ(x), -TJ(x2)])
        for x in range(n):
            for j in range(n):
                if not le[j][x]: add([-TJ(x), -Jv(j)])
            for t in atoms: add([-TJ(x), -TR(t), PF(t, x)])
            for y in range(n):
                if le[x][y]: continue
                for j in range(n):
                    if le[j][y]: add([-TJ(x), -Jv(j), v('NP', y)])
        for y in range(n):
            add([-v('NP', y)] + [v('NPt', t, y) for t in atoms])
            for t in atoms: add([-v('NPt', t, y), TR(t)]); add([-v('NPt', t, y), -PF(t, y)])
        DS = lambda t, x: v('DS', t, x)
        for t in atoms:
            for x in range(n):
                add([-TJ(x), DS(t, x)])
                for w in range(n): add([-DS(t, x), -f(t, x, w), DS(t, w)])
            for B in range(n):
                if h[B] >= k + 2 and le[t][B] and col == 'JDJ': add([-TR(t), -DS(t, B), -PNx(t, B)])
        for c in rowsk:
            for e in rowsk:
                if c == e: continue
                for z1 in mids:
                    if not (le[c][z1] and le[e][z1]): continue
                    for z2 in mids:
                        if z2 == z1 or not le[e][z2]: continue
                        for t in atoms:
                            if not (le[t][c] and le[t][e]): continue
                            for T in range(n):
                                if le[L.join[z1][z2]][T]:
                                    add([-Sm(c), -Sm(e), -E(c, e), -LAND(c, z1), -LAND(e, z2), -UTx(t), -PF(t, T)]
                                        + [f(t, T, w) for w in range(n) if le[e][L.join[w][t]]])
    if col in ('OHQ', 'OHZ', *PCC):                                  # §34.3z³⁹²: QT(t,x) <=> x = least F_t-prefixed bound of the landings of S-rows above t
        for t in atoms:
            add([v('QT', t, x) for x in range(n)])
            for x in range(n):
                for x2 in range(x + 1, n): add([-v('QT', t, x), -v('QT', t, x2)])
            for y in range(n):
                lits = []
                for c in rowsk:
                    if not le[t][c]: continue
                    for z1 in mids:
                        if le[c][z1] and not le[z1][y]:
                            a = v('SLq', c, z1)
                            if ('SLqd', c, z1) not in ids: v('SLqd', c, z1); iff_and(a, [Sm(c), LAND(c, z1)])
                            lits.append(a)
                iff_or(v('NQ', t, y), lits)
            for x in range(n):
                add([-v('QT', t, x), PF(t, x)]); add([-v('QT', t, x), -v('NQ', t, x)])
                for y in range(n):
                    if not le[x][y]: add([-v('QT', t, x), -PF(t, y), v('NQ', t, y)])
        for c in (rowsk if col in ('OHQ', 'OHZ') else []):
            for e in rowsk:
                if c == e: continue
                for z1 in mids:
                    if not (le[c][z1] and le[e][z1]): continue
                    for z2 in mids:
                        if z2 == z1 or not le[e][z2]: continue
                        for t in atoms:
                            if not (le[t][c] and le[t][e]): continue
                            for T in range(n):
                                if le[L.join[z1][z2]][T]:
                                    base = [-Sm(c), -Sm(e), -E(c, e), -LAND(c, z1), -LAND(e, z2), -UTx(t), -v('QT', t, T)] + [f(t, T, w) for w in range(n) if le[e][L.join[w][t]]]
                                    add(base + [-v('AI', t, c)])
                                    if col == 'OHQ': add(base + [-v('HA', c, e, t)])
    if col in ('OHO', 'FJPa', 'HQW', 'HQWl', 'HQJ'):                                  # §34.3z³⁹²: hinge OUTPUT e <= F(t,T) v t at every F_t-prefixed T >= lam_c v lam_e,
        for c in rowsk:                               # at every carried trace-meet edge and at the selected head HA
            for e in rowsk:
                if c == e: continue
                for z1 in mids:
                    if not (le[c][z1] and le[e][z1]): continue
                    for z2 in mids:
                        if z2 == z1 or not le[e][z2]: continue
                        for t in atoms:
                            if not (le[t][c] and le[t][e]): continue
                            for T in range(n):
                                if le[L.join[z1][z2]][T]:
                                    base = [-Sm(c), -Sm(e), -E(c, e), -LAND(c, z1), -LAND(e, z2), -UTx(t), -PF(t, T)] + [f(t, T, w) for w in range(n) if le[e][L.join[w][t]]]
                                    add(base + [-v('AI', t, c)] + ([-v('NA', t)] if col == 'HQW' else [-v('SEL', t)] if col in ('HQWl', 'HQJ') else []))
                                    if col == 'OHO': add(base + [-v('HA', c, e, t)])
    if col in PCC:                                    # §34.3z³⁹³: PlaneCap (EA exact, PI exact join, min1, cap failure)
        EA = lambda t: v('EA', t); PI = lambda x: v('PI', x)
        for t in atoms:
            es = []
            for c in rowsk:
                for e in rowsk:
                    if c != e and le[t][c] and le[t][e]:
                        a = v('EAe', c, e, t); iff_and(a, [Sm(c), Sm(e), E(c, e), UTx(t)]); es.append(a)
            iff_or(EA(t), es)
        add([PI(x) for x in range(n)])
        for x in range(n):
            for x2 in range(x + 1, n): add([-PI(x), -PI(x2)])
            for t in atoms:
                if not le[t][x]: add([-PI(x), -EA(t)])
            for y in range(n):
                if not le[x][y]: add([-PI(x)] + [EA(t) for t in atoms if not le[t][y]])
        for c in rowsk:
            prs = []
            for p0 in rowsk:
                if p0 != c:
                    a = v('PRd', p0, c); iff_and(a, [Sm(p0), E(p0, c)]); prs.append(a)
            if 'min1' not in PCDROP: add([-Sm(c)] + prs)
            oth = [e for e in rowsk if e != c]
            for i1 in range(len(oth)):
                for i2 in range(i1 + 1, len(oth)):
                    if 'min1' not in PCDROP: add([-Sm(c), -Sm(oth[i1]), -E(c, oth[i1]), -Sm(oth[i2]), -E(c, oth[i2])])
        JV = lambda x: v('JV', x)
        if col in ('QJE', 'QJEt', 'FJP', 'FJPt', 'FJA', 'FJPl', 'QJEl', 'FJPo', 'FJPn', 'FJPp', 'FJPa', 'HQW', 'HQWl', 'HQJ', 'SNQ', 'SNQe', 'SH', 'SHe', 'HN', 'HNl', 'HJP', 'HJPa', 'HGB', 'HGBp', 'HGBh', 'QLE', 'QLEn', 'SHn', 'SNQn', 'QD', 'QDe', 'QDn', 'QC', 'QCn', 'QM', 'QMn', 'HD', 'HDn', 'SF', 'SFe', 'SFn', 'FD', 'FDn', 'QE', 'QEn', 'QEo', 'QEx', 'QEn1', 'QEp1'):
            add([JV(x) for x in range(n)])
            for x in range(n):
                for x2 in range(x + 1, n): add([-JV(x), -JV(x2)])
            for y in range(n):
                lits = []
                for c in rowsk:
                    for z1 in mids:
                        if le[c][z1] and not le[z1][y]:
                            a = v('SLj', c, z1)
                            if ('SLjd', c, z1) not in ids: v('SLjd', c, z1); iff_and(a, [Sm(c), LAND(c, z1)])
                            lits.append(a)
                iff_or(v('NJ', y), lits)
            for x in range(n):
                add([-JV(x), -v('NJ', x)])
                for y in range(n):
                    if not le[x][y]: add([-JV(x), v('NJ', y)])
            add([v('SEL', t) for t in atoms])
            if col == 'FJPp':
                for t in atoms:
                    add([-v('SEL', t), v('NA', t)])
                    for t0 in atoms:
                        if t0 == t: continue
                        for c0 in rowsk:
                            if not le[t0][c0]: continue
                            for e0 in rowsk:
                                if e0 != c0 and le[t0][e0] and le[t][e0]: add([-v('SEL', t), -Sm(c0), -Sm(e0), -E(c0, e0), v('NA', t0)])
            if col == 'HQJ':          # NB(t0) forced for each atom next to the selected one; output at J there
                for t in atoms:
                    for t0 in atoms:
                        if t0 == t: continue
                        for c0 in rowsk:
                            if not (le[t][c0] and le[t0][c0]): continue
                            for e0 in rowsk:
                                if e0 != c0 and le[t0][e0]: add([-v('SEL', t), -Sm(c0), -Sm(e0), -E(c0, e0), v('NB', t0)])
                for c in rowsk:
                    for e in rowsk:
                        if c == e: continue
                        for t0 in atoms:
                            if not (le[t0][c] and le[t0][e]): continue
                            for x in range(n):
                                add([-Sm(c), -Sm(e), -E(c, e), -UTx(t0), -v('AI', t0, c), -v('NB', t0), -JV(x), -PF(t0, x)] + [f(t0, x, w) for w in range(n) if le[e][L.join[w][t0]]])
            if col in ('FJPn', 'HQW'):          # NA(t0): HT active over t0; forced for the selected atom and for each atom next to it
                for t in atoms:
                    add([-v('SEL', t), v('NA', t)])
                    for t0 in atoms:
                        if t0 == t: continue
                        for c0 in rowsk:
                            if not (le[t][c0] and le[t0][c0]): continue
                            for e0 in rowsk:
                                if e0 != c0 and le[t0][e0]: add([-v('SEL', t), -Sm(c0), -Sm(e0), -E(c0, e0), v('NA', t0)])
            if col in ('FJPo', 'FJPn', 'FJPp', 'HQW', 'HQWl', 'HQJ'):          # exactly one selected atom (several would switch off HT at all of them)
                for i1 in range(len(atoms)):
                    for i2 in range(i1 + 1, len(atoms)): add([-v('SEL', atoms[i1]), -v('SEL', atoms[i2])])
            for t in atoms: add([-v('SEL', t), EA(t)])
            if col in ('QJE', 'QJEt', 'QJEl'):
                for t in atoms:
                    add([-v('SEL', t), -v('QT', t, top)])
                    for x in range(n): add([-v('SEL', t), -JV(x), -v('QT', t, x)])
            elif col in ('SF', 'SFe', 'SFn'):
                anyf = []
                for t in atoms:
                    fl = v('SFf', t); anyf.append(fl); add([-fl, EA(t)])
                    if col != 'SFe': add([-EA(t), fl])
                    wl = []
                    for y in range(n):
                        g = v('SFw', t, y); wl.append(g); add([-g, -v('NQ', t, y)]); add([-g, v('NJ', y)])
                    add([-fl] + wl)
                add(anyf)
            elif col in ('QEn1', 'QEp1'):
                add([v('QS', t) for t in atoms])
                for i1 in range(len(atoms)):
                    for i2 in range(i1 + 1, len(atoms)): add([-v('QS', atoms[i1]), -v('QS', atoms[i2])])
                for t in atoms:
                    wl = []
                    for x in range(n):
                        g = v('QEw', t, x); wl.append(g); add([-g, -v('NQ', t, x)])
                        for x2 in range(n):
                            if le[x2][x]: add([-g, -v('QT', t, x2)])
                    add([-v('QS', t), EA(t)]); add([-v('QS', t)] + wl)
                    for t0 in atoms:
                        if t0 == t: continue
                        for c0 in rowsk:
                            if not le[t0][c0]: continue
                            for e0 in rowsk:
                                if e0 == c0 or not le[t0][e0]: continue
                                if (col == 'QEn1' and le[t][c0]) or (col == 'QEp1' and le[t][e0]):
                                    add([-v('QS', t), -Sm(c0), -Sm(e0), -E(c0, e0), v('QNA', t0)])
            elif col in ('QEo', 'QEx'):
                add([v('QS', t) for t in atoms])
                for i1 in range(len(atoms)):
                    for i2 in range(i1 + 1, len(atoms)): add([-v('QS', atoms[i1]), -v('QS', atoms[i2])])
                for t in atoms:
                    wl = []
                    for x in range(n):
                        g = v('QEw', t, x); wl.append(g); add([-g, -v('NQ', t, x)])
                        for x2 in range(n):
                            if le[x2][x]: add([-g, -v('QT', t, x2)])
                    add([-v('QS', t), EA(t)]); add([-v('QS', t)] + wl)
            elif col in ('QE', 'QEn'):
                wl = []
                for t in atoms:
                    for x in range(n):
                        g = v('QEw', t, x); wl.append(g); add([-g, EA(t)]); add([-g, -v('NQ', t, x)])
                        for x2 in range(n):
                            if le[x2][x]: add([-g, -v('QT', t, x2)])
                add(wl)
            elif col in ('FD', 'FDn'):
                wl = []
                for t in atoms:
                    for s0 in atoms:
                        if s0 == t: continue
                        g = v('FDw', t, s0); wl.append(g); add([-g, EA(t)]); add([-g, EA(s0)])
                        for y in range(n): add([-g, v('NQ', t, y), -v('NJ', y)])
                        for x in range(n):
                            for y in range(n):
                                if le[y][x]: add([-g, -v('QT', t, x), -v('QT', s0, y)])
                add(wl)
            elif col in ('QM', 'QMn'):
                for t in atoms:
                    fl = v('QMf', t); add([-EA(t), fl]); add([-fl, -v('QT', t, top)])
                    wl = []
                    for s0 in atoms:
                        if s0 == t: continue
                        g = v('QMw', t, s0); wl.append(g); add([-g, EA(s0)])
                        for x in range(n):
                            for y in range(n):
                                if le[y][x]: add([-g, -v('QT', t, x), -v('QT', s0, y)])
                    add([-fl] + wl)
            elif col in ('HD', 'HDn'):
                wl = []
                for t in atoms:
                    for t0 in atoms:
                        if t0 == t: continue
                        for c1 in rowsk:
                            if not (le[t][c1] and le[t0][c1]): continue
                            for e1 in rowsk:
                                if e1 == c1 or not le[t0][e1]: continue
                                g = v('HDw', t, t0, c1, e1); wl.append(g)
                                for lit in (EA(t), Sm(c1), Sm(e1), E(c1, e1), -v('QT', t, top)): add([-g, lit])
                                for x in range(n):
                                    add([-g, -JV(x), v('QT', t, x)])
                                    for y in range(n):
                                        if le[y][x]: add([-g, -JV(x), -v('QT', t0, y)])
                add(wl)
            elif col in ('QC', 'QCn'):
                gl = []
                for i1, t in enumerate(atoms):
                    for t0 in atoms[i1 + 1:]:
                        g = v('QCw', t, t0); gl.append(g)
                        for lit in (EA(t), EA(t0), -v('QT', t, top), -v('QT', t0, top)): add([-g, lit])
                        for x in range(n):
                            for y in range(n):
                                if le[x][y] or le[y][x]: add([-g, -v('QT', t, x), -v('QT', t0, y)])
                add(gl)
            elif col in ('QD', 'QDe', 'QDn'):
                anyf = []
                for t in atoms:
                    fl = v('QDf', t); anyf.append(fl)
                    if col != 'QDe': add([-EA(t), fl])
                    add([-fl, EA(t)]); add([-fl, -v('QT', t, top)])
                    wl = []
                    for t0 in atoms:
                        if t0 == t: continue
                        for c1 in rowsk:
                            if not (le[t][c1] and le[t0][c1]): continue
                            for e1 in rowsk:
                                if e1 == c1 or not le[t0][e1]: continue
                                g = v('QDw', t, t0, c1, e1); wl.append(g)
                                for lit in (Sm(c1), Sm(e1), E(c1, e1)): add([-g, lit])
                                for x in range(n):
                                    for y in range(n):
                                        if le[y][x]: add([-g, -v('QT', t, x), -v('QT', t0, y)])
                    add([-fl] + wl)
                add(anyf)
            elif col in ('QLE', 'QLEn'):
                ql = []
                for t in atoms:
                    g = v('QLw', t); ql.append(g)
                    add([-g, EA(t)]); add([-g, -v('QT', t, top)])
                    for x in range(n):
                        for y in range(n):
                            if le[y][x]: add([-g, -JV(x), -v('QT', t, y)])
                add(ql)
            elif col in ('HGB', 'HGBp', 'HGBh'):
                gl = []
                for t in atoms:
                    for t0 in atoms:
                        if t0 == t: continue
                        for c1 in rowsk:
                            if not (le[t][c1] and le[t0][c1]): continue
                            for e1 in rowsk:
                                if e1 == c1 or not le[t if col == 'HGBp' else t0][e1]: continue
                                for c in rowsk:
                                    for e in rowsk:
                                        if c == e or not (le[t0][c] and le[t0][e]): continue
                                        g = v('HGw', t, t0, c1, e1, c, e); gl.append(g)
                                        for lit in (EA(t), -v('QT', t, top), Sm(c1), Sm(e1), E(c1, e1), Sm(c), Sm(e), E(c, e), UTx(t0), -v('AI', t0, c) if col == 'HGBh' else v('AI', t0, c)): add([-g, lit])
                                        for x in range(n): add([-g, -JV(x), v('QT', t, x)])
                                        for z1 in mids:
                                            if not le[c][z1]: continue
                                            for z2 in mids:
                                                if not le[e][z2]: continue
                                                jz = L.join[z1][z2]
                                                for x in range(n):
                                                    for T in range(n):
                                                        if le[jz][T] and le[T][x]: add([-g, -LAND(c, z1), -LAND(e, z2), -JV(x), -PF(t0, T)])
                add(gl)
            elif col in ('HJP', 'HJPa'):
                gl = []
                for t in atoms:
                    for t0 in atoms:
                        if t0 == t: continue
                        for c1 in rowsk:
                            if not (le[t][c1] and le[t0][c1]): continue
                            for e1 in rowsk:
                                if e1 == c1 or not le[t0][e1]: continue
                                g = v('HJw', t, t0, c1, e1); gl.append(g)
                                for lit in (EA(t), -v('QT', t, top), Sm(c1), Sm(e1), E(c1, e1)): add([-g, lit])
                                for x in range(n):
                                    add([-g, -JV(x), -PF(t0, x)])
                                    if col == 'HJP': add([-g, -JV(x), v('QT', t, x)])
                add(gl)
            elif col in ('SH', 'SHe', 'SHn'):
                lows = []
                for t in atoms:
                    lo = v('LOW', t); lows.append(lo)
                    add([-lo, EA(t)]); add([-lo, -v('QT', t, top)])
                    for x in range(n): add([-lo, -JV(x), -v('QT', t, x)])
                    if col in ('SH', 'SHn'): add([-EA(t), lo])
                add(lows)
            elif col in ('SNQ', 'SNQe', 'HN', 'HNl', 'SNQn'):
                anyf = []
                for t in atoms:
                    fl = v('SNf', t); anyf.append(fl)
                    if col in ('SNQ', 'SNQn'): add([-EA(t), fl])
                    add([-fl, EA(t)]); add([-fl, -v('QT', t, top)])
                    if col == 'HN':
                        for x in range(n): add([-fl, -JV(x), v('QT', t, x)])
                    if col == 'HNl':
                        for x in range(n): add([-fl, -JV(x), -v('QT', t, x)])
                    wl = []
                    for t0 in atoms:
                        if t0 == t: continue
                        for c1 in rowsk:
                            if not (le[t][c1] and le[t0][c1]): continue
                            for e1 in rowsk:
                                if e1 == c1 or not le[t0][e1]: continue
                                for c in rowsk:
                                    for e in rowsk:
                                        if c == e or not (le[t0][c] and le[t0][e]): continue
                                        g = v('SNw', t, t0, c1, e1, c, e); wl.append(g)
                                        for lit in (Sm(c1), Sm(e1), E(c1, e1), Sm(c), Sm(e), E(c, e), UTx(t0), v('AI', t0, c)): add([-g, lit])
                                        for T in range(n):
                                            for w in range(n):
                                                if le[e][L.join[w][t0]]: add([-g, -v('QT', t, T), -f(t0, T, w)])
                    add([-fl] + wl)
                add(anyf)
            elif col in ('HQW', 'HQWl', 'HQJ'):
                hgl = []
                for t in atoms:
                    add([-v('SEL', t), -v('QT', t, top)])
                    for c in rowsk:
                        for e in rowsk:
                            if c == e or not (le[t][c] and le[t][e]): continue
                            g = v('HQh', c, e, t); hgl.append(g)
                            for lit in (v('SEL', t), Sm(c), Sm(e), E(c, e), UTx(t), -v('AI', t, c)): add([-g, lit])
                            for T in range(n): add([-g, -v('QT', t, T)] + [f(t, T, w) for w in range(n) if le[e][L.join[w][t]]])
                add(hgl)
            else:
                for t in atoms:
                    for x in range(n):
                        if col != 'FJA': add([-v('SEL', t), -JV(x), PF(t, x)])
                        for w in range(n):
                            jw = L.join[w][t]
                            for p0 in range(n):
                                if h[L.join[jw][p0]] <= k + 1: add([-v('SEL', t), -JV(x), -f(t, x, w), -PI(p0)])
        if col in ('PCQ', 'PCQt'):
            add([v('SEL', t) for t in atoms])
            for t in atoms: add([-v('SEL', t), EA(t)]); add([-v('SEL', t), -v('QT', t, top)])
        gate = (lambda t: EA(t)) if col in ('PCE', 'PCEt') else (lambda t: v('SEL', t))
        if col in ('PCE', 'PCEt', 'PCQ', 'PCQt'):
            for t in atoms:
                for T in range(n):
                    for w in range(n):
                        jw = L.join[w][t]
                        for x in range(n):
                            if h[L.join[jw][x]] <= k + 1: add([-gate(t), -v('QT', t, T), -f(t, T, w), -PI(x)])
    if not S.solve(): return None
    m = set(l for l in S.get_model() if l > 0)
    global LAST_S
    LAST_S = [q for q in rowsk if ids[('S', q)] in m]
    if col in ('SNQ', 'SNQe') and os.environ.get('SNQDBG'): print('    SNQ enc: SNf', [kk[1] for kk in ids if kk[0] == 'SNf' and ids[kk] in m], 'SNw', [kk[1:] for kk in ids if kk[0] == 'SNw' and ids[kk] in m][:8], 'QT', [kk[1:] for kk in ids if kk[0] == 'QT' and ids[kk] in m], 'EA', [kk[1] for kk in ids if kk[0] == 'EA' and ids[kk] in m], flush=True)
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
    if col == 'EJL':
        br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
        V = set(q for q in Xs if not any(le[r][lam(q)] for r in br))
        while True:
            T = {c for c in V if any(e in V for e in E[c])}
            if T == V: break
            V = T
        assert V, 'EJL'
    if col == 'EJBc':
        for s0 in range(n):
            if h[s0] == k - 1: assert not core([q for q in Xs if le[s0][q]]), ('acyclic above', s0)
    if col in ('EJB', 'EJBc'):
        br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
        bad = {c: [e for e in E[c] if not any(le[r][L.join[lam(c)][lam(e)]] for r in br)] for c in Xs}
        V = set(Xs)
        while True:
            T = {c for c in V if any(e in V for e in bad[c])}
            if T == V: break
            V = T
        assert V, 'EJB: no cycle avoiding join-bridges'
    if col in ('EXB', 'APX', 'APM', 'IPX', 'IPU', 'IPE', 'IPH', 'IHS'):
        for s0 in range(n):
            if h[s0] == k - 1: assert not core([q for q in Xs if le[s0][q]]), ('acyclic above', s0)
        br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
        jl = lambda c, e: L.join[lam(c)][lam(e)]
        bare = lambda c, e: not any(le[r][jl(c, e)] for r in br)
        pinned = lambda c, e: any(h[a0] == 1 and le[a0][jl(c, e)] and le[F[a0][jl(c, e)]][a0] for a0 in range(n))
        cyc = []
        def dfs(s0, path, seen):
            for e in E[path[-1]]:
                if e == s0: cyc.append(list(path))
                elif e > s0 and e not in seen:
                    seen.add(e); path.append(e); dfs(s0, path, seen); path.pop(); seen.discard(e)
        for s0 in Xs: dfs(s0, [s0], {s0})
        ed = lambda cy: [(cy[i], cy[(i + 1) % len(cy)]) for i in range(len(cy))]
        ab = [cy for cy in cyc if all(bare(*p) for p in ed(cy))]
        assert ab, 'EXB: no all-bare simple cycle'
        def ipin(c, e, mode):
            J = jl(c, e)
            return any(h[B] >= k + 2 and le[B][J] and ((mode != 'IPE' and le[lam(c)][B]) or (mode != 'IPX' and le[lam(e)][B])) and h[a0] == 1 and le[a0][B]
                       and le[F[a0][B]][a0] for B in range(n) for a0 in range(n))
        def hpin(c, e):
            J = jl(c, e)
            return any(h[w] >= k + 2 and le[lam(e)][w] and le[w][J] and h[F[0][w]] == 1 and le[F[0][w]][lam(e)]
                       and le[F[F[0][w]][w]][F[0][w]] for w in range(n))
        hspin = lambda c, e: any(h[w] >= k + 2 and (le[lam(e)][w] or le[lam(c)][w]) and le[w][jl(c, e)]
                                 and h[F[0][w]] == 1 and le[F[0][w]][lam(e)] and le[F[0][w]][lam(c)]
                                 and le[F[F[0][w]][w]][F[0][w]] for w in range(n))
        if col == 'IHS': assert any(not any(hspin(*p) for p in ed(cy)) for cy in ab), 'IHS replay'
        if col == 'IPH': assert any(not any(hpin(*p) for p in ed(cy)) for cy in ab), 'IPH replay'
        if col in ('IPX', 'IPU', 'IPE'):
            assert any(not any(ipin(*p, col) for p in ed(cy)) for cy in ab), col + ' replay'
        if col == 'APX': assert any(not any(pinned(*p) for p in ed(cy)) for cy in ab), 'APX: every all-bare cycle pinned'
        if col == 'APM': assert any(any(not pinned(*p) for p in ed(cy)) for cy in ab), 'APM'
        print('    all-bare cycles', [(cy, [int(pinned(*p)) for p in ed(cy)]) for cy in ab[:4]], flush=True)
    if col in ('RLB', 'RLBc', 'RLT'):
        if col in ('RLBc', 'RLT'):
            for s0 in range(n):
                if h[s0] == k - 1: assert not core([q for q in Xs if le[s0][q]]), ('acyclic above', s0)
        u0 = F[0][top]; assert F[0][u0] != 0, 'RLB u flat'
        brs = set(r for r in range(n) if F[0][r] == 0 and F[r][top] == top)
        good = [c for c in Xs if lam(c) not in brs]
        if col == 'RLT': good = [c for c in good if all(not any(h[B] >= k + 2 and le[t][B] and le[F[t][B]][t] for B in range(n)) for t in range(n) if h[t] == 1 and le[t][c] and le[t][u0])]
        assert core(good), 'RLB: every cycle has a bridge line'
        print(f'    u={u0} h(u)={h[u0]} p={F[0][u0]} rows without bridge line={good} lines={[lam(c) for c in good]}', flush=True)
    if col in ('JTT', 'TRX'):
        for s0 in range(n):
            if h[s0] == k - 1: assert not core([q for q in Xs if le[s0][q]]), ('acyclic above', s0)
        u0 = F[0][top]
        tht = lambda c: all(not any(h[B] >= k + 2 and le[t][B] and le[F[t][B]][t] for B in range(n)) for t in range(n) if h[t] == 1 and le[t][c] and le[t][u0])
        G = [c for c in Xs if tht(c)]
    if col == 'JTT':
        wit = [(z, sorted(core([c for c in G if le[lam(c)][z]]))) for z in range(n) if z != top]
        wit = [x for x in wit if x[1]]
        assert wit, 'JTT replay: every trace-HT cycle set has lines joining to top'
        print(f'    u={u0} h(u)={h[u0]} witnesses (z, core) {wit[:3]}', flush=True)
    if col == 'TRX':
        assert F[0][u0] != 0, 'TRX u flat'
        bad = lambda c, e: e in E[c] and L.meet[L.meet[c][e]][u0] == 0 and F[lam(c)][top] == top
        found = []
        def dfs(path):
            if found: return
            for x in E[path[-1]]:
                if x == path[0] and len(path) > 1: found.append(list(path)); return
                if x > path[0] and x not in path and x in G and not any(bad(a, x) or bad(x, a) for a in path): dfs(path + [x])
        for s0 in G:
            if not found: dfs([s0])
        assert found, 'TRX replay: every trace-HT cycle with u not flat has a full change line'
        print(f'    u={u0} h(u)={h[u0]} p={F[0][u0]} cycle={found[0]} lines={[lam(c) for c in found[0]]}', flush=True)
    if col in ('JTE', 'JT4', 'JTJ', 'JTX', 'JTL', 'JTM', 'JTMt', 'JTLn', 'JTLu', 'JTMn'):
        if col == 'JTLu': assert F[0][top] != 0, 'JTLu u'
        for s0 in range(n):
            if h[s0] == k - 1 and col not in ('JTLn', 'JTMn'): assert not core([q for q in Xs if le[s0][q]]), ('acyclic above', s0)
        u0 = F[0][top]
        found = None
        for z in range(n):
            if z == top or found: continue
            V = set(c for c in Xs if le[lam(c)][z])
            while True:
                V = core(V)
                if not V: break
                if col in ('JTE', 'JTX'):
                    ejs = [L.join[lam(c)][lam(e)] for c in V for e in E[c] if e in V]
                    cols = lambda t: [B for B in range(n) if h[B] >= k + 2 and le[t][B] and (any(le[J][B] for J in ejs) if col == 'JTE' else B in ejs)]
                elif col in ('JTM', 'JTMt', 'JTMn'):
                    Vl = set(V); ix = 1 if col == 'JTMt' else 0
                    cols = lambda t: [B for B in range(n) if h[B] >= k + 2 and le[t][B] and any(le[t][c] and le[t][e] and le[lam((c, e)[ix])][B] for c in Vl for e in E[c] if e in Vl)]
                elif col in ('JTL', 'JTLn', 'JTLu'):
                    Vl = set(V); cols = lambda t: [B for B in range(n) if h[B] >= k + 2 and le[t][B] and any(le[t][c] and le[lam(c)][B] for c in Vl)]
                elif col == 'JT4': cols = lambda t: [B for B in range(n) if h[B] == k + 2 and le[t][B]]
                else:
                    Jall = 0
                    for c in V: Jall = L.join[Jall][lam(c)]
                    cols = lambda t: [B for B in range(n) if h[B] >= k + 2 and le[t][B] and le[Jall][B]]
                bad = [c for c in V if any(le[F[t][B]][t] for t in range(n) if h[t] == 1 and le[t][c] and le[t][u0] for B in cols(t))]
                if not bad: found = (z, sorted(V)); break
                V = V - set(bad)
        if not found: print(f'    WARNING {col}: greedy replay found no counterexample set; check the dumped model by hand', flush=True)
        print(f'    u={u0} h(u)={h[u0]} W={F[u0][top]} witness z, S = {found} lines={[lam(c) for c in found[1]]}', flush=True)
    if col == 'UFT':
        u0 = F[0][top]; assert F[u0][top] != top, 'UFT u full'
        for s0 in range(n):
            if h[s0] == k - 1: assert not core([q for q in Xs if le[s0][q]]), ('acyclic above', s0)
        good = [c for c in Xs if all(not any(h[B] >= k + 2 and le[t][B] and le[F[t][B]][t] for B in range(n)) for t in range(n) if h[t] == 1 and le[t][c] and le[t][u0])]
        assert core(good), 'UFT: no successor-closed set with trace HT'
        print(f'    u={u0} h(u)={h[u0]} F(u,top)={F[u0][top]} good rows={good}', flush=True)
    if col == 'BND':
        u0 = F[0][top]; p0 = F[0][u0]; Q = F[p0][top]
        br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
        assert not any(le[p0][r] and le[r][Q] for r in br), 'BND replay: a bridge in the band'
        print(f'    u={u0} h(u)={h[u0]} p={p0} h(p)={h[p0]} Q=F(p,top)={Q} h(Q)={h[Q]} F(Q,top)={F[Q][top]} bridges={br[:12]}', flush=True)
    if col == 'TRF':
        u0 = F[0][top]
        zs = [z for z in range(n) if not le[u0][z] and core([q for q in Xs if le[L.meet[q][u0]][z]])]
        assert zs, 'TRF replay: every cycle set has traces spanning u'
        print(f'    u={u0} h(u)={h[u0]} hulls missing u: {zs[:6]} heights {[h[z] for z in zs[:6]]}', flush=True)
    if col == 'UFL':
        u0 = F[0][top]; assert F[u0][top] != top, 'UFL replay'
        print(f'    u={u0} h(u)={h[u0]} F(u,top)={F[u0][top]} u-flat={F[0][u0] == 0}', flush=True)
    if col in ('HBU', 'HBS', 'UBR'):
        u0 = F[0][top]
        br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
        if col == 'HBU': assert not any(le[r][u0] for r in br), 'HBU: a bridge below u'
        if col == 'HBS': assert not any(le[r][u0] and r != u0 for r in br), 'HBS'
        if col == 'UBR': assert u0 not in br, 'UBR'
        print(f'    u={u0} h(u)={h[u0]} bridges={br} u-full={F[u0][top] == top} u-flat={F[0][u0] == 0}', flush=True)
    if col in ('UJN', 'ULN'):
        u0 = F[0][top]
        for s0 in range(n):
            if h[s0] == k - 1: assert not core([q for q in Xs if le[s0][q]]), ('acyclic above', s0)
        good = {c: [e for e in E[c] if not le[u0][L.join[lam(c)][lam(e)]]] for c in Xs} if col == 'UJN' else \
               {c: (E[c] if not le[u0][lam(c)] else []) for c in Xs}
        V = set(Xs)
        while True:
            T = {c for c in V if any(e in V for e in good[c])}
            if T == V: break
            V = T
        assert V, col + ' replay: no cycle avoiding u'
        print(f'    u={u0} h(u)={h[u0]} rows avoiding={sorted(V)}', flush=True)
    if col == 'UJB':
        u0 = F[0][top]
        br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
        jl2 = lambda c, e: L.join[lam(c)][lam(e)]
        good = {c: [e for e in E[c] if not (le[u0][jl2(c, e)] and any(le[r][jl2(c, e)] for r in br))] for c in Xs}
        V = set(Xs)
        while True:
            T = {c for c in V if any(e in V for e in good[c])}
            if T == V: break
            V = T
        assert V, 'UJB replay: every cycle has a non-bare edge carrying u'
        print(f'    u={u0} h(u)={h[u0]} rows of a cycle whose u-edges are bare={sorted(V)} bridges={br}', flush=True)
    if col in ('RGU', 'RGE', 'RGB', 'JDJ', 'RGV', 'RGC', 'RGN', 'RGD', 'RG1', 'RGM', 'RGO', 'RGS', 'RGH', 'RGSH', 'HGL', 'NCR', 'NCS', 'HBC', 'TA2', 'TA3', 'NC3', 'OH1', 'OA1', 'OHO', 'OHQ', 'OHZ', *PCC):
        S0 = set(LAST_S); u0 = F[0][top]
        assert S0 and all(q in Xs for q in S0) and all(any(e in S0 for e in E[c]) for c in S0), 'RG replay: S not successor-closed'
        J = 0
        for c in S0: J = L.join[J][lam(c)]
        assert J != top or col in ('RGV', 'TA2', 'TA3', 'PCEt', 'PCQt', 'QJEt', 'FJPt'), 'RG replay: lines join to top'
        def lpbs(ts, lo):
            cand = [T for T in range(n) if le[lo][T] and all(le[F[t][T]][T] for t in ts)]
            x = top
            for T in cand: x = L.meet[x][T]
            assert x in cand; return x
        trs = [t for t in range(n) if h[t] == 1 and le[t][u0] and any(le[t][c] for c in S0)]
        Tu0 = lpbs([u0], J); Tj0 = lpbs(trs, J)
        if (CONC == 'hub' or col == 'RGSH') and col not in ('RGV', 'TA2', 'TA3'): assert Tu0 != top, 'RG replay: T_u = top'
        if CONC == 'joint' and col not in ('RGV', 'TA2', 'TA3'): assert Tj0 != top, 'RG replay: T_joint = top'
        if col in ('NCR', 'NCS', 'NC3', 'OH1', 'OA1', 'OHO', 'OHQ', 'OHZ', *PCC):
            assert 'chf' in PCDROP or not any(b in E[a] and b in S0 and not any(h[t] == 1 and le[t][L.meet[a][b]] and le[t][u0] for t in range(n)) for a in S0 for b in S0 if a != b), 'replay: change edge in S'
        if col in ('TA2', 'TA3', 'NC3', 'OH1', 'OA1', 'OHO', 'OHQ', 'OHZ', *PCC):
            eat = sorted({t for c in S0 for e in E[c] if e in S0 for t in range(n) if h[t] == 1 and le[t][L.meet[c][e]] and le[t][u0]})
            assert ('cap' in PCDROP and col in PCC) or len(eat) <= (2 if col == 'TA2' else 3), 'TA replay: too many edge atoms'
            print(f'    edge atoms={eat}', flush=True)
        print(f'    T_u={Tu0} T_joint={Tj0} trace atoms={trs}', flush=True)
        def lpb(t, lo):
            cand = [T for T in range(n) if le[lo][T] and le[F[t][T]][T]]
            x = top
            for T in cand: x = L.meet[x][T]
            assert x in cand; return x
        edges = [(c, e, t) for c in S0 for e in E[c] if e in S0 for t in range(n) if h[t] == 1 and le[t][c] and le[t][e] and le[t][u0]]
        pin = lambda t, B: h[B] >= k + 2 and le[F[t][B]][t]
        che = lambda a, b: b in E[a] and a in S0 and b in S0 and not any(h[t] == 1 and le[t][L.meet[a][b]] and le[t][u0] for t in range(n))
        ct = lambda c: any(che(p0, c) for p0 in S0)
        cs = lambda e: any(che(e, f0) for f0 in S0)
        if col in ('RGC', 'RGN', 'RGD', 'RG1', 'RGM', 'RGO', 'RGS', 'RGH', 'RGSH', 'NCR', 'NCS', 'HBC', 'TA2', 'TA3', 'NC3', 'OH1', 'OA1', 'OHO', 'OHQ', 'OHZ', *PCC):
            keep = {'RGH': lambda c, e, t: not any(p0 in S0 and c in E[p0] and le[t][p0] for p0 in S0), 'RGO': lambda c, e, t: not ct(e), 'RGS': lambda c, e, t: any(p0 in S0 and c in E[p0] and le[t][p0] for p0 in S0), 'RGM': lambda c, e, t: not ct(c) and not cs(e), 'RGC': lambda c, e, t: ct(c), 'RGN': lambda c, e, t: not ct(c), 'RGD': lambda c, e, t: cs(e), 'RGSH': lambda c, e, t: any(p0 in S0 and c in E[p0] and le[t][p0] for p0 in S0), 'NCS': lambda c, e, t: any(p0 in S0 and c in E[p0] and le[t][p0] for p0 in S0), 'NCR': lambda c, e, t: True, 'NC3': lambda c, e, t: True, 'HBC': lambda c, e, t: True, 'TA2': lambda c, e, t: True, 'TA3': lambda c, e, t: True}
            for x0 in PCC: keep[x0] = keep['NCS']
            keep['QLEn'] = keep['SHn'] = keep['SNQn'] = keep['QDn'] = keep['QCn'] = keep['QMn'] = keep['HDn'] = keep['SFn'] = keep['FDn'] = keep['QEn'] = keep['QEo'] = keep['QEx'] = keep['QEn1'] = keep['QEp1'] = lambda c, e, t: False
            keep['FJPl'] = keep['QJEl'] = keep['FJPo'] = keep['FJPn'] = keep['FJPp'] = keep['FJPa'] = keep['HQW'] = keep['HQWl'] = keep['HQJ'] = lambda c, e, t: False
            keep['OH1'] = keep['NCS']; keep['OHO'] = lambda c, e, t: False; keep['OHQ'] = keep['OHO']; keep['OHZ'] = keep['OHO']
            if col in ('OHO', 'OHQ', 'OHZ'):
                def ho(c, e, t):
                    if col == 'OHO': return all(le[e][L.join[F[t][T]][t]] for T in range(n) if le[L.join[lam(c)][lam(e)]][T] and le[F[t][T]][T])
                    Jt = 0
                    for q in S0:
                        if le[t][q]: Jt = L.join[Jt][lam(q)]
                    Q = lpb(t, Jt); return le[e][L.join[F[t][Q]][t]]
                for (c, e, t) in edges:
                    if keep['NCS'](c, e, t): assert ho(c, e, t), ('OHO replay: carried HO', c, e, t)
                hd = [(c, e, t) for (c, e, t) in edges if not keep['NCS'](c, e, t)]
                assert col == 'OHZ' or any(ho(*x) for x in hd), ('OHO replay: no head with HO', hd)
                print(f'    heads (edge, HO)={[(x, ho(*x)) for x in hd]}', flush=True)
            if col == 'OH1':
                rp = lambda c, e, t: any(h[B] >= k + 2 and le[F[t][B]][t] and le[lam(c)][B] and le[B][lpb(t, L.join[lam(c)][lam(e)])] for B in range(n))
                hd = [(c, e, t) for (c, e, t) in edges if not keep['NCS'](c, e, t)]
                assert any(not rp(c, e, t) for (c, e, t) in hd), ('OH1 replay: no clean head', hd)
                print(f'    heads (edge, pinned)={[((c, e, t), rp(c, e, t)) for (c, e, t) in hd]}', flush=True)
            if col == 'OA1':
                rp = lambda c, e, t: any(h[B] >= k + 2 and le[F[t][B]][t] and le[lam(c)][B] and le[B][lpb(t, L.join[lam(c)][lam(e)])] for B in range(n))
                ea = sorted({t for (c, e, t) in edges})
                okt = [t0 for t0 in ea if not any(t == t0 and rp(c, e, t) for (c, e, t) in edges)]
                assert okt, ('OA1 replay: every edge atom has a region pin', ea)
                print(f'    clean edge atoms={okt} of {ea}', flush=True)
            elif col == 'RG1':
                okt = [t0 for t0 in range(n) if h[t0] == 1 and not any(t == t0 and any(h[B] >= k + 2 and le[F[t][B]][t] and le[lam(c)][B] and le[B][lpb(t, L.join[lam(c)][lam(e)])] for B in range(n)) for (c, e, t) in edges)]
                assert okt, 'RG1 replay: every atom has a region pin'
                print(f'    atoms with clean regions: {okt}', flush=True)
            else:
                for (c, e, t) in edges:
                    if keep[col](c, e, t):
                        assert not any(h[B] >= k + 2 and le[F[t][B]][t] and le[lam(c)][B] and le[B][lpb(t, L.join[lam(c)][lam(e)])] for B in range(n)), (col, 'replay region pin', c, e, t)
            print(f'    change edges={[(a, b) for a in S0 for b in E[a] if che(a, b)]} region pins at={[(c, e, t) for (c, e, t) in edges if any(h[B] >= k + 2 and le[F[t][B]][t] and le[lam(c)][B] and le[B][lpb(t, L.join[lam(c)][lam(e)])] for B in range(n))]}', flush=True)
        if col in ('RGU', 'RGB', 'RGE', 'RGV', 'NCR', 'HBC', 'NC3'):
            for (c, e, t) in edges:
                top_ = L.join[lam(c)][lam(e)] if col == 'RGE' else lpb(t, L.join[lam(c)][lam(e)])
                assert not any(pin(t, B) and le[lam(c)][B] and le[B][top_] for B in range(n)), ('RG replay: region pin', c, e, t)
        if col in ('RGB', 'HBC'):
            for c in S0:
                for e in E[c]:
                    if e not in S0 or (col == 'HBC' and not che(c, e)): continue
                    for T in range(n):
                        if le[L.join[lam(c)][lam(e)]][T] and le[F[0][T]][T]: assert L.meet[e][F[0][T]] != 0, 'RGB replay: HB'
        if col in ('JDJ', 'HGL'):
            tr = [t for t in range(n) if h[t] == 1 and le[t][u0] and any(le[t][c] for c in S0)]
            cand = [T for T in range(n) if le[J][T] and all(le[F[t][T]][T] for t in tr)]
            TJ = top
            for T in cand: TJ = L.meet[TJ][T]
            assert TJ in cand
            for (c, e, t) in edges:
                for T in range(n):
                    if le[L.join[lam(c)][lam(e)]][T] and le[F[t][T]][T]: assert le[e][L.join[F[t][T]][t]], 'JDJ replay: HO'
            for t in tr:
                x = TJ; seen = set()
                while x not in seen:
                    seen.add(x); assert col == 'HGL' or not (le[t][x] and pin(t, x)), 'JDJ replay: JDu'; x = F[t][x]
        print(f'    S={sorted(S0)} lines={[lam(c) for c in sorted(S0)]} J={J} u={u0} h(u)={h[u0]} trace-meet edges={edges[:8]}', flush=True)
        if col in PCC:
            for c in S0:
                assert 'min1' in PCDROP or len([e for e in E[c] if e in S0]) == 1, ('PC replay: min1 successor', c)
                assert 'min1' in PCDROP or any(c in E[p0] for p0 in S0 if p0 != c), ('PC replay: min1 predecessor', c)
            eat = sorted({t for (c, e, t) in edges})
            PIv = 0
            for t in eat: PIv = L.join[PIv][t]
            info = []
            for t in eat:
                Jt = 0
                for q in S0:
                    if le[t][q]: Jt = L.join[Jt][lam(q)]
                Q = lpb(t, Jt); D = L.join[F[t][Q]][t]; cp = h[L.join[D][PIv]] <= k + 1
                info.append((t, Jt, Q, D, h[D], cp))
            print(f'    PC: Pi={PIv} h={h[PIv]} (t, J_t, Q_t, D_t, h D_t, cap)={info}', flush=True)
            if col in ('PCE', 'PCEt'): assert not any(x[5] for x in info), 'PCE replay: some atom capped'
            if col in ('PCQ', 'PCQt'): assert any(x[2] != top and not x[5] for x in info), 'PCQ replay: every atom with Q_t != top capped'
            fj = [(t, F[t][J], h[F[t][J]], le[F[t][J]][J], h[L.join[L.join[F[t][J]][t]][PIv]] <= k + 1) for t in eat]
            print(f'    J={J} (t, F(t,J), h, J prefixed, F(t,J) v t <= Pi)={fj}', flush=True)
            if col in ('QJE', 'QJEt', 'QJEl'): assert any(x[2] != top and x[2] != J for x in info), 'QJE replay'
            if col in ('FJP', 'FJPt'): assert any(x[3] and not x[4] for x in fj), 'FJP replay'
            rpin = lambda c, e, t: any(h[B] >= k + 2 and le[F[t][B]][t] and le[lam(c)][B] and le[B][lpb(t, L.join[lam(c)][lam(e)])] for B in range(n))
            cleanat = lambda t0: all(not rpin(c, e, t) for (c, e, t) in edges if t == t0 and keep['NCS'](c, e, t))
            if col == 'FJPl': assert any(x[3] and not x[4] and cleanat(x[0]) for x in fj), 'FJPl replay'
            if col == 'FJPn':
                nxt = lambda t: {t0 for t0 in eat if t0 != t and any(e0 in S0 and le[t][c0] and le[t0][c0] and le[t0][e0] for c0 in S0 for e0 in E[c0])}
                print('    FJPn: (t, next atoms) =', [(x[0], sorted(nxt(x[0]))) for x in fj], flush=True)
                assert any(x[3] and not x[4] and all(cleanat(y) for y in {x[0]} | nxt(x[0])) for x in fj), 'FJPn replay'
            if col in ('SNQ', 'SNQe', 'SH', 'SHe', 'HN', 'HNl', 'HJP', 'HJPa', 'HGB', 'HGBp', 'HGBh', 'QLE', 'QLEn', 'SHn', 'SNQn', 'QD', 'QDe', 'QDn', 'QC', 'QCn', 'QM', 'QMn', 'HD', 'HDn', 'SF', 'SFe', 'SFn', 'FD', 'FDn', 'QE', 'QEn', 'QEo', 'QEx', 'QEn1', 'QEp1'):
                carr2 = lambda c, t: any(p0 in S0 and p0 != c and le[t][p0] and c in E[p0] for p0 in S0)
                nxt2 = lambda t: {t0 for t0 in eat if t0 != t and any(e0 in S0 and le[t][c0] and le[t0][c0] and le[t0][e0] for c0 in S0 for e0 in E[c0])}
                Qd2 = {x[0]: x[2] for x in info}
                fails = lambda t: Qd2[t] != top and any(not le[e][L.join[F[t0][Qd2[t]]][t0]] for (c, e, t0) in edges if t0 in nxt2(t) and carr2(c, t0))
                fl = [t for t in eat if fails(t)]
                print('    SNQ: edge atoms', sorted(eat), 'failing NextOutQ', fl, 'Q', Qd2, flush=True)
                low = [t for t in eat if Qd2[t] not in (J, top)]
                print('    split: J', J, 'low atoms', low, flush=True)
                if col == 'SNQn': assert set(fl) == set(eat), 'SNQn replay'
                if col == 'SHn': assert set(low) == set(eat), 'SHn replay'
                if col in ('SF', 'SFe', 'SFn', 'FD', 'FDn', 'QE', 'QEn', 'QEo', 'QEx', 'QEn1', 'QEp1'):
                    Jt2 = {}
                    for t in eat:
                        z = 0
                        for c in S0:
                            if le[t][c]: z = L.join[z][lam(c)]
                        Jt2[t] = z
                    print('    SF/FD: J_t', Jt2, 'J', J, 'Q', Qd2, flush=True)
                    if col in ('SF', 'SFn'): assert all(Jt2[t] != J for t in eat), col + ' replay'
                    if col == 'SFe': assert any(Jt2[t] != J for t in eat), col + ' replay'
                    if col in ('QEn1', 'QEp1'):
                        qe1 = [t for t in eat if Qd2[t] != Jt2[t]]
                        prv2 = lambda t: {t0 for t0 in eat if t0 != t and any(e0 in S0 and le[t0][c0] and le[t0][e0] and le[t][e0] for c0 in S0 for e0 in E[c0])}
                        nb = nxt2 if col == 'QEn1' else prv2
                        print('    QE next/prev ablation: failing', qe1, 'neighbours', {t: sorted(nb(t)) for t in qe1}, 'clean at', [t for t in eat if cleanat(t)], flush=True)
                        assert any(all(cleanat(s0) for s0 in nb(t)) for t in qe1), col + ' replay'
                    if col in ('QEo', 'QEx'):
                        qe0 = [t for t in eat if Qd2[t] != Jt2[t]]
                        print('    QE ablation: atoms with Q_t != J_t', qe0, 'clean at', [t for t in eat if cleanat(t)], flush=True)
                        if col == 'QEo': assert any(cleanat(t) for t in qe0), 'QEo replay'
                        else: assert any(all(cleanat(s0) for s0 in eat if s0 != t) for t in qe0), 'QEx replay'
                    if col in ('QE', 'QEn'): assert any(Qd2[t] != Jt2[t] for t in eat), col + ' replay'
                    if col in ('FD', 'FDn'): assert any(Jt2[t] == J and not le[Qd2[s0]][Qd2[t]] for t in eat for s0 in eat if s0 != t), col + ' replay'
                if col in ('QM', 'QMn'):
                    qmf = [t for t in eat if Qd2[t] != top and any(not le[Qd2[s0]][Qd2[t]] for s0 in eat if s0 != t)]
                    print('    QM: atoms not dominating', qmf, 'Q', Qd2, 'J', J, flush=True); assert set(qmf) == set(eat), col + ' replay'
                if col in ('HD', 'HDn'):
                    hdf = [(t, t0) for t in eat if Qd2[t] == J != top for t0 in nxt2(t) if not le[Qd2[t0]][J]]
                    print('    HD: high atoms with a next atom above J', hdf, 'Q', Qd2, 'J', J, flush=True); assert hdf, col + ' replay'
                if col in ('QC', 'QCn'):
                    inc = [(t, t0) for t in eat for t0 in eat if t < t0 and top not in (Qd2[t], Qd2[t0]) and not le[Qd2[t]][Qd2[t0]] and not le[Qd2[t0]][Qd2[t]]]
                    print('    QC: incomparable Q pairs', inc, 'Q', Qd2, flush=True); assert inc, col + ' replay'
                if col in ('QD', 'QDe', 'QDn'):
                    qf = [t for t in eat if Qd2[t] != top and any(not le[Qd2[t0]][Qd2[t]] for t0 in nxt2(t))]
                    print('    QD: atoms failing QDom', qf, 'Q', Qd2, flush=True)
                    assert qf and (col == 'QDe' or set(qf) == set(eat)), col + ' replay'
                if col in ('QLE', 'QLEn'):
                    qa = [t for t in eat if Qd2[t] != top and not le[Qd2[t]][J]]
                    print('    QLE: atoms with Q_t != top, Q_t not <= J', qa, flush=True); assert qa, col + ' replay'
                if col in ('SNQ', 'SNQe'): assert fl and (col == 'SNQe' or set(fl) == set(eat)), col + ' replay'
                if col == 'SH': assert set(low) == set(eat), 'SH replay'
                if col == 'SHe': assert low, 'SHe replay'
                if col == 'HN': assert any(Qd2[t] == J and t in fl for t in eat), 'HN replay'
                if col in ('HGB', 'HGBp', 'HGBh'):
                    prv2 = lambda t: {t0 for t0 in eat if t0 != t and t in nxt2(t0)}
                    hb = [(t, t0, c, e, lpb(t0, L.join[lam(c)][lam(e)])) for t in eat if Qd2[t] == J and J != top for (c, e, t0) in edges
                          if (carr2(c, t0) != (col == 'HGBh')) and t0 in (prv2(t) if col == 'HGBp' else nxt2(t)) and not le[lpb(t0, L.join[lam(c)][lam(e)])][J]]
                    print('    HGB: (t, t0, c, e, hingeTop) with hingeTop not <= J', hb, flush=True); assert hb, col + ' replay'
                if col in ('HJP', 'HJPa'):
                    hj = [(t, t0) for t in eat for t0 in nxt2(t) if Qd2[t] != top and (col == 'HJPa' or Qd2[t] == J) and not le[F[t0][J]][J]]
                    print('    HJP: (t, next t0) with F(t0,J) not <= J', hj, flush=True); assert hj, col + ' replay'
                if col == 'HNl': assert any(t in low and t in fl for t in eat), 'HNl replay'
            if col in ('HQW', 'HQWl', 'HQJ'):
                if col == 'HQWl': nx0 = lambda t: set()
                hoa = lambda c, e, t: all(le[e][L.join[F[t][T]][t]] for T in range(n) if le[L.join[lam(c)][lam(e)]][T] and le[F[t][T]][T])
                carr = lambda c, t: any(p0 in S0 and p0 != c and le[t][p0] and c in E[p0] for p0 in S0)
                nxt = lambda t: {t0 for t0 in eat if t0 != t and any(e0 in S0 and le[t][c0] and le[t0][c0] and le[t0][e0] for c0 in S0 for e0 in E[c0])}
                Qd = {x[0]: x[2] for x in info}
                bad = [(t, c, e) for t in eat for (c, e, t1) in edges if t1 == t and not carr(c, t)
                       and Qd[t] != top and le[e][L.join[F[t][Qd[t]]][t]]
                       and all(hoa(c2, e2, t2) for (c2, e2, t2) in edges if carr(c2, t2) and t2 in {t} | (nx0(t) if col == 'HQWl' else nxt(t)))]
                if col == 'HQJ':
                    hoj = lambda c, e, t: not le[F[t][J]][J] or le[e][L.join[F[t][J]][t]]
                    bad = [(t, c, e) for t in eat for (c, e, t1) in edges if t1 == t and not carr(c, t)
                           and Qd[t] != top and le[e][L.join[F[t][Qd[t]]][t]]
                           and all(hoa(c2, e2, t2) for (c2, e2, t2) in edges if carr(c2, t2) and t2 == t)
                           and all(hoj(c2, e2, t2) for (c2, e2, t2) in edges if carr(c2, t2) and t2 in nxt(t))]
                print('    HQW: (t, head c, e) HeadGapQ failures with window outputs =', bad, flush=True)
                assert bad, 'HQW replay'
            if col == 'FJPa':
                hoa = lambda c, e, t: all(le[e][L.join[F[t][T]][t]] for T in range(n) if le[L.join[lam(c)][lam(e)]][T] and le[F[t][T]][T])
                carr = lambda c, t: any(p0 in S0 and p0 != c and le[t][p0] and c in E[p0] for p0 in S0)
                assert all(hoa(c, e, t) for (c, e, t) in edges if carr(c, t)), 'FJPa replay: carried output'
                assert any(x[3] and not x[4] for x in fj), 'FJPa replay'
            if col == 'FJPp':
                prv = lambda t: {t0 for t0 in eat if t0 != t and any(e0 in S0 and le[t0][c0] and le[t0][e0] and le[t][e0] for c0 in S0 for e0 in E[c0])}
                print('    FJPp: (t, previous atoms) =', [(x[0], sorted(prv(x[0]))) for x in fj], flush=True)
                assert any(x[3] and not x[4] and all(cleanat(y) for y in {x[0]} | prv(x[0])) for x in fj), 'FJPp replay'
            if col == 'FJPo': assert any(x[3] and not x[4] and all(cleanat(y[0]) for y in fj if y[0] != x[0]) for x in fj), 'FJPo replay'
            if col == 'QJEl': assert any(x[2] != top and x[2] != J and cleanat(x[0]) for x in info), 'QJEl replay'
            if col == 'FJA': assert any(not x[4] for x in fj), 'FJA replay'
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
        models.append(dict(col=col, idx=idx, sets=L.S, F=F, k=k, S=LAST_S if col in ('RGU', 'RGE', 'RGB', 'JDJ', 'RGV', 'RGC', 'RGN', 'RGD', 'RG1', 'RGM', 'RGO', 'RGS', 'RGH', 'RGSH', 'HGL', 'NCR', 'NCS', 'HBC', 'TA2', 'TA3', 'NC3', 'OH1', 'OA1', 'OHO', 'OHQ', 'OHZ', *PCC) else None))
    print(f'  #{idx} n={L.n} H={L.height} ' + ' '.join(line) + f' {time.time() - t0:.0f}s', flush=True)
print('TOTAL', dict(T), flush=True)
if models: json.dump(models, open('cc401_' + '_'.join(COLS) + f'_{k}_{WORLD}_{CONC}_' + '_'.join(rest[:5]) + (f'_p{part[0]}' if part else '') + '.json', 'w'))
