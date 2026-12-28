# Brief run 61 (brief407): one column for the whole trace family

## Repository and pin

`/home/user/mordor` at commit **24f187c** ("§34.3z⁴⁰⁶ direct: JBridge(2) needs only HU_0 and HT at the trace atoms
(TraceJBridge, two encodings on four lattices)"). Nothing else was checked out. Everything this brief wrote is under
`experiments/amalgamation/brief407/`: brief.md, Prefix407.lean, probes/, runs/, cex/. No tracked file was touched;
nothing was committed.

## Mission

Prove TraceJBridge(2) through a statement about **every** F(·,J)-prefixed point of the one column J at once, namely
J ≤ b(J) with the column chain flat below J, instead of naming the atom, edge or hinge top at which HT is spent.

## Failure signature (recomputed)

Every refuted route **puts the HT use and the hinge top in different places for different atoms**:

1. *Naming where HT is spent*: one atom (SomeNextOutQ, FJ, WinOutQ, HighNext), one edge (carried edges RGS/RGSH, the hinge
   column HingeSide), one region (RegionJoinTop's [λ_c, U_ce(t)]), or a named set of atoms (JFlat with HT at atoms ≤ p,
   ≤ F(⊥,p), or the rest: JFP, JFQ, JFR, §⁴⁰⁶).
2. *Giving each atom its own top*: hinge outputs at U_ce(t), Q_t or P_t, or T_joint pushed to ⊤ (HingeGlue, refuted at
   width 23 by `s388_hingeglue_hu0_k2_c722_18`; JDO by `s401_stagec1p_bifixed_k2_gen28`; QE by `s401_qe_wpc_k2_gen28`).
   The outputs then sit at different columns and do not glue.

**This brief tested the obvious inversion and it fails.** Put every hinge at the *same* top T = J, by asking J to be
F_t-prefixed for the whole family t ∈ {⊥} ∪ trace atoms (JointPrefix; the §³⁹³ observation "J = T_joint in all
near misses", rounds/26-v3.7.md line 25506). It is refuted on gl_U8_R4_s3, and so is its restriction to atoms t ≤ p
(runs 2 and 4b). Only t = ⊥ survives (PJ, programme B). The inversion that survives is the column one: quantify over
all prefixed points x of F(·,J) (BJ: F(x,J) ≤ x ⟹ J ≤ x) and over all chain points (FlatCross). No atom or top is
chosen, and the calibrated mutant (HT only at the atoms ≤ p) fails, so the statement needs HT at the trace atoms jointly.

## Frontier

### Definitions (restated; checked in `JoinBridge.lean`, `StageNB.lean`, `HingeRegion.lean`, `Derived.lean`)

- k = 2. h = height (longest chain from ⊥; Lean `height H`). *High* B: h(B) ≥ 4 (`2 + 1 < height H B`).
- λ_q = the first point of height ≤ 3 on (F q)^i ⊤. A *row* is q with h(q) = 2 and q < λ_q. An *edge* c → e: e ≠ c,
  e ≤ λ_c, λ_e ≠ λ_c; then λ_c = c ⊔ e (`line_eq_sup`, ExitUp.lean:158). A *cycle set* S: a nonempty set of rows, each with
  an S-successor. *Closed*: in addition, each row has an S-predecessor. J = ⋁_{c∈S} λ_c (= ⋁S). p = F(⊥,J),
  u = F(⊥,⊤). *Trace atoms*: atoms below a row of S.
- HU_j (StageNB.lean:103): ∀ s with h(s) ≤ j, ∀ high B ≥ s, F(s,B) ≰ s. *HT at t*: ∀ high B ≥ t, F(t,B) ≰ t. *Trace HT*: HT at
  every trace atom.
- a(x) = gfp F(x,·), b(y) = lfp F(·,y) (Derived.lean:36–38: `col_b`, `b_le`, `le_a`). *Flat*: F(⊥,y) = ⊥
  (⟺ b(y) = ⊥, `b_eq_bot_iff`). *Column-J chain*: (col F J)^[i] ⊥ = ⊥, p, F(p,J), …, monotone (`colChain_mono`), reaching
  b(J) (`colChain_eq_b`, JoinStage3.lean:97).
- Stages R_j (`Rk F j`): R_0 = {⊥}, R_{j+1} = ↓(R_j ∪ a(R_j) ∪ {y : b(y) ∈ R_j}).
- **JBridge**: some flat y with J ≤ F(y,J). **TraceJBridge(2)**: HU_0 ∧ trace HT ∧ S ⟹ JBridge. **JFlat_tr**: same
  world, J ≠ ⊤ ⟹ p flat. **JoinPost0_tr**: same world ⟹ J ≤ F(p,J). **TopJoin(2)** (frontier §2b): HU_1 ∧ J = ⊤ ⟹
  ⊤ ∈ R_2. **T_joint** (frontier, JDO entry): the least T ≥ J that is F_t-prefixed for every trace atom.

### Established results used (all checked at source)

- JoinBridge.lean: `mem_two_of_joinBridge` (:110), `mem_three_of_joinBridge` (:114), `joinBridge_of_joinPost_flat` (:156),
  `c1World_of_joinBridge` (:162: needs **one** J above two distinct height-3 points and one flat w with J ≤ F(w,J)),
  `traceHyp_of_hu1` (:174), `mem_two_iff_of_aBot` (:75).
- JoinStage3.lean: `c1World_of_joinStage3` (:144), `colChain_eq_b` (:97), `colChain_mono`, `mem_succ_of_chainCross`.
- HingeRegion.lean: `hingeK_U` (:95), `hubHinge_region` (:177), `hingeTop` (:35), `jointPrefixTop_of_joinTop` (:190).
- TightPoly.lean: `land_capture_row` (:32). BiFixed.lean: `top_mem_two_iff_bridge` (:158: a⊥ = ⊥ ∧ b⊤ = ⊤ ∧ u ≠ ⊥ ⟹
  (⊤ ∈ R_2 ⟺ a flat r with F(r,⊤) = ⊤)), `top_mem_succ_iff_of_bTop` (:145), `b_eq_bot_iff` (:100).
- §34.3z⁴⁰⁶: TraceJBridge holds in two encodings on gen28, gl_U8_R4_s3, gl_U8_R2_s1, gl_U8_R2_s1_down48. JoinPost0_tr holds in
  two encodings (§⁴⁰³–⁴⁰⁴).

### Open targets (exact)

TraceJBridge(2); its halves JFlat_tr and JoinPost0_tr (J ≠ ⊤, witness p) and TopJoin (J = ⊤). Equally wanted: a
counterexample on more than 53 elements.

## Ladder audit

A1. **TraceJBridge's placement, re-derived.** traceHyp_of_hu1, then TraceJBridge ⟹ JBridge under HU_1 ⟹ J ∈ R_2 ⟹
   J ∈ R_3 ⟹ C1 (world) (`c1World_of_joinBridge` = `c1World_of_joinStage3` ∘ `mem_three_of_joinBridge`). Correct. But
   the payoff needs **one** J. So **TraceJBridge_closed(2)**, the same statement for closed cycle sets only, already
   gives C1. A finite cycle set contains a closed one: **`exists_closed_subcycle`** (proved here, via a periodic orbit of
   a successor choice, `closed_of_periodic`). Its trace atoms are among S's, so trace HT is inherited, and its edge
   c → e supplies two distinct height-3 lines. In Lean S may be infinite, so the corollary needs S finite.
A2. **JFlat_tr ∧ JoinPost0_tr ⟹ TraceJBridge (J ≠ ⊤)** (`joinBridge_of_joinPost_flat`): correct, but both halves fix
   the witness to p and the crossing step to 2. The weaker pair **BJ ∧ FlatCross** gives JBridge with any crossing step
   (**`joinBridge_of_bJ_flatCross`**). It is implied by the old pair (**`le_bJ_of_joinPost`**,
   **`flatCross_of_joinPost_flat`**), all proved here. This is the lead's rung.
A3. **A JBridge witness never lies below a row c with J ≰ λ_c** (**`joinWitness_le_line`**, proved, from
   `land_capture_row`). So no row and no trace atom is ever a witness. The frontier records "no witness is an atom" as an
   observation; it is a theorem.
A4. **TopJoin is not TraceJBridge's J = ⊤ half.** TopJoin's world is HU_1. The half that TraceJBridge needs is
   **TopJoin_tr** (HU_0 ∧ trace HT ∧ J = ⊤ ⟹ ⊤ ∈ R_2). The two agree under HU_1, which is enough for C1. ⊤ ∈ R_2 is
   weaker than JBridge at ⊤ (a flat full row; `mem_two_of_joinBridge`). They are equivalent under a⊥ = ⊥ ∧ b⊤ = ⊤ ∧ u ≠ ⊥
   (`top_mem_two_iff_bridge`). b⊤ = ⊤ is exactly BJ at J = ⊤. C1 needs only J ∈ R_3.
A5. **Pointless rungs.** (a) The T_joint = ⊤ line (JointPrefixTop/TraceJoinTop, `jointPrefixTop_of_joinTop`) is
   false on the J ≠ ⊤ branch whenever T_joint = J, which happens in every bank world pair with J ≠ ⊤ except the run-2 and run-4b models. It cannot lead to
   TraceJBridge. (b) Every J = ⊤ statement is silent on gen28 and gl_U8_R4_s3 (frontier §7, column JT). (c) The hinge at
   T = J is unavailable: J is not F_t-prefixed at some trace atoms, even atoms below p (runs 2, 4b). So
   `edge_le_traceImage_of_prefixed`, the cover assembly and `le_bJ_iff_cover` are conditional lemmas whose hypothesis
   is refuted. (d) PPre (F(p,J) ≤ J) and JFix (F(p,J) = J) are refuted by the bank. In both refuting run models
   F(p,J) = ⊤ = b(J), and the chain is ⊥, p, ⊤.
A6. **A missing room dimension: modularity.** All four TraceJBridge corpora are rings of sets, hence distributive
   (checked: gen28, gl_U8_R4_s3, gl_U8_R2_s1, gl_U8_R2_s1_down48 are union- and intersection-closed; so are gl_U7_R3_s4,
   gl_U8_R3_s2, gl_U7_R5_s5, gl_U8_R4_s3_downJ). In a modular lattice two distinct rows with a height-3 join meet in an
   atom, so on these corpora every S-edge carries a trace atom, and change edges (c ⊓ e = ⊥) have no room. At a change
   edge only HU_0 can act (`hubHinge_region`). The one frontier lattice that is not distributive and has J ≠ ⊤ cycle
   sets is closure 7 22 11 20 #18 (69 elements, H 7, width 23; `s388_hingeglue_hu0_k2_c722_18`, J = 67 ≠ ⊤ = 68). A
   vacuity search on 24 small non-modular lattices (`nm407.py`: three change rows on a 3-cycle, J below ⊤, 18–33
   elements) found no model of HU_0 ∧ trace HT ∧ J ≠ ⊤ ∧ a change edge inside S (24/24 unsat; not counted as a probe).

## Reuse

`colChain_eq_b`, `colChain_mono`, `mem_succ_of_chainCross`, `c1World_of_joinStage3` (JoinStage3.lean); `col_b`, `b_le`,
`le_a` (Derived.lean); `b_eq_bot_iff`, `top_mem_two_iff_bridge`, `top_mem_succ_iff_of_bTop` (BiFixed.lean);
`mem_two_of_joinBridge`, `joinBridge_of_joinPost_flat`, `c1World_of_joinBridge`, `traceHyp_of_hu1` (JoinBridge.lean);
`hubHinge_region`, `hingeK_U` (HingeRegion.lean); `land_capture_row` (TightPoly.lean); `pin_eq_botImage` (Hub.lean).
New: `brief407/Prefix407.lean` (14 declarations; see Formalization order).

## Lead programme: BJ(2) with FlatCross. Every prefixed point of column J lies above J

**Candidate (conjectural).** k = 2, finite lattice, F monotone in both arguments, S a cycle set, J = ⋁ λ_c. If HU_0
holds and HT holds at every trace atom of S, then

  **BJ(2):** J ≤ b(J), i.e. for every x, F(x,J) ≤ x ⟹ J ≤ x.

  At J = ⊤ this reads b(⊤) = ⊤. Its companion, for the payoff, is **FlatCross(2)** (J ≠ ⊤): every column-J chain
  point not above J is flat.

**Conditional payoff (proved, `Prefix407.lean`).**
- `joinBridge_of_bJ_flatCross`: J ≤ b(J) ∧ J ≠ ⊥ ∧ FlatCross ⟹ JBridge. Let i be the first chain index with
  J ≤ chain(i) (it exists because chain(i₀) = b(J), `colChain_eq_b`). Then i = j + 1, and y = chain(j) is flat with
  J ≤ F(y,J). With A1 and `c1World_of_joinBridge` this gives C1 (world).
- At J = ⊤: BJ is the b⊤ = ⊤ hypothesis of `top_mem_two_iff_bridge`. With a⊥ = ⊥ and u ≠ ⊥ (HU_0), TopJoin_tr becomes
  "some flat row r has F(r,⊤) = ⊤".

**Placement.** JoinPost0 ⟹ BJ (`le_bJ_of_joinPost`). JoinPost0 ∧ JFlat ⟹ FlatCross (`flatCross_of_joinPost_flat`:
the chain points not above J are ⊥ and p, and F(⊥,⊥) ≤ F(⊥,p) = ⊥). BJ ∧ FlatCross ⟹ JBridge. So the pair sits strictly
between the frontier's halves and JBridge. BJ alone is not necessary for JBridge: the run-6 mutant model has JBridge
witnesses 15, 20, 22 with J ≰ b(J).

**Testability:** finitely refutable (BJ: column BJn; FlatCross: bank only so far). **Hypothesis world:** TraceJBridge's,
both branches. It has models on gen28 (WS SAT) and on gl_U8_R4_s3 (the run-2 and run-4b models are world models).
Bank: 27 (model, S) world pairs with J ≠ ⊤ in 17 distinct models, 310 pairs with J = ⊤ in 22 models (299 distinct stored
models). BJ fails in none of them. FlatCross fails in none with J ≠ ⊤, and in 28 pairs at J = ⊤ (the stored #18 models
`s377_limitwitness_k2_c7_18`, `s382_hubbridge_hu1_k2_c7_18`, `s383_bandbridge_hu1_k2_c7_18`, `s384_resflat_hu1_k2_c7_18`
and the #14 model `s403_chaincross1_hu1_k2_c718_14`: a non-flat chain point below ⊤). So FlatCross is a J ≠ ⊤ statement only. At J = ⊤ the lead
goes through `top_mem_two_iff_bridge` instead.

**Counterexample anatomy.** A column-J fixed point b = b(J) (F(b,J) = b) with J ≰ b. Under the hypotheses b ≠ ⊥ (HU_0,
J high). If b ≤ J then b is not a trace atom: F(t,J) = t with t ≤ J violates HT at t. So a counterexample has b of
height ≥ 2 below J, b an atom below J that lies below no row of S, or b ≰ J. The refuted relatives show both shapes: `s406_jbridge_hu0_k2_U8R4`
(b(J) = p = 4, a trace atom with HT failing; J = 25), `s403_chaincross_hu0_k2_gen28` (b(J) = 23 of height 5,
incomparable with J = 25), and the run-6 mutant (b(J) = p = 1, an atom ≰ J = 31, HT failing at trace atom 2).
**Room:** the calibrated mutant fails on gl_U8_R4_s3 (48 elements, H 8, width 10), not on gen28 (28, H 7, width 7).
So the smallest corpus with room for the anatomy is gl_U8_R4_s3.

**Mode:** signature inversion (a universal statement over one column's prefixed points; no atom, edge or top chosen)
together with a ladder audit (A2). **Limit:** BJ does not give flatness; FlatCross is separate and fails at J = ⊤.
Neither is proved.

**Decisive open step.** Exclude a fixed point b = F(b,J) with J ≰ b and h(b) ≥ 2 (or b ≰ J). Under trace HT the low
cases (b = ⊥, b a trace atom ≤ J) are already excluded. What remains: some row c ∈ S has c ≰ b while b ⊓ c is a
trace atom or ⊥ (J = ⋁S, so J ≰ b means some row is not below b). A proof should apply HT at that meet atom t on a high column B above it (for instance B = b ⊔ J, high because J is),
so that the fixed-point equation F(b,J) = b is played against F(t,B) ≰ t. This is the step at which all trace atoms are used together, because the row c is not chosen in
advance.

## Other programmes

### B. PJ(2): the hub of column J lies below J (the surviving member of the joint-prefix family)

**Candidate.** HU_0 ∧ trace HT ∧ S ⟹ F(⊥,J) ≤ J (T_⊥ = J). **Payoff (proved):** `edge_meets_p_of_prefixed`: every
S-edge target c meets p (c ⊓ p ≠ ⊥), via `hubHinge_region` at T = J. On a closed sub-cycle (A1) every row meets p.
**Placement:** it is the t = ⊥ case of JointPrefix_p and JointPrefix (both refuted). Its relation to BJ and to JoinPost0 is
unknown. **Mode:** signature inversion (first reading). **Limit:** row ⊓ p ≠ ⊥ does not give J ≤ F(p,J). The
per-atom hinge outputs at T = J that would finish it are refuted (A5c). **Open step:** turn "every row meets p" into
JoinPost0 without F(t,J) ≤ J at the meet atoms. **Status:** provisional on gl_U8_R4_s3 (run 6 JPX0 unsat, mutant JPXp
SAT in run 2; bank 0/27, mutant 4 failing models), silent on gen28.

### C. The J = ⊤ branch needs trace HT (room for TopJoin_tr)

**Probed statement.** TopJoin_HU0: HU_0 ∧ S with J = ⊤ ⟹ ⊤ ∈ R_2 (TopJoin_tr without trace HT). **Refuted** on
gl_U8_R2_s1_down48 by run 3 (`cex/cex407_topjoin_hu0_down48.json`: S = [7,8,9,12,14,15], J = ⊤ = 47, ⊤ ∉ R_2, HU_0
holds, HT fails at trace atoms 4 and 5, u = 26 of height 3, no JBridge witness, not HU_1). Consequences: down48 has room
for TopJoin_tr in the configuration J = ⊤ ∧ ⊤ ∉ R_2 under HU_0. The §⁴⁰⁶ runs had shown it only under J = ⊤ ∧ u ≠ ⊥. The
J = ⊤ half uses trace HT, as the J ≠ ⊤ half does (`s406_jbt_noworld`). **Programme:** TopJoin_tr via BJ at ⊤
(b⊤ = ⊤) and `top_mem_two_iff_bridge`. **Owed:** a calibrated mutant (HT at all but one trace atom) on down48, and
a⊥ = ⊥ under HU_0 ∧ trace HT (`aBot_eq_bot_of_cycle_hu2` needs HU_1). **Mode:** room audit.

## Probe scripts

All in `brief407/probes/`, run from scratch dirs under `brief407/runs/` with
`PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation`. Log: `runs/runs.txt`.

- **cc407.py** = `direct406/cc406.py` + the columns in its docstring `NEW7`. One-hot F (with shadow U), world flag HU0,
  S one-hot and successor-closed, J one-hot pinned as the least upper bound of S's landings (cc406 machinery). Trace HT is
  the clause set "for every atom t, row c with t ≤ c, high B ≥ t and w ≤ t: ¬(S(c) ∧ F(t,B) = w)". Each column prints its
  SAT meaning and replays every SAT model by brute force (asserting S successor-closed, trace HT or the mutant HT, and the
  failure).
  - **BJn**: trace HT ∧ an exactly-one selector x with J ≰ x and F(x,J) ≤ x. SAT refutes BJ.
  - **BJp** (calibrated mutant of BJ): HU_0 with HT only at the atoms t ≤ p (any atom; JFP's hypothesis, relative
    `s406_jfp_hu0_k2_U8R4`) ∧ the same selector.
  - **JPX0**: trace HT ∧ F(⊥,J) ≰ J (SAT refutes PJ). **JPXp**: HT only at atoms ≤ p ∧ F(⊥,J) ≰ J (mutant of PJ).
  - **JPX**: trace HT ∧ a selected t ∈ {⊥} ∪ trace atoms with F(t,J) ≰ J (SAT refutes JointPrefix). **JPPn**: the same with
    t ∈ {⊥} ∪ {trace atoms t ≤ p} (refutes JointPrefix_p).
  - **RJTh**: world HU0+ST2, J = ⊤ ∧ ⊤ ∉ R_2 (cc405's two-way R_2 certificate), no trace HT (refutes TopJoin_HU0).
  - **PPn/PPp/JFX** (PPre, its mutant, JFix): written, not run, because the bank refutes PPre and JFix.
    **WS/WSN/WSC**: vacuity samplers.
- **bf407.py**: independent brute-force evaluator written from the statements (own lattice code: inclusion order,
  join/meet as least/greatest bounds, height by longest chain; λ, rows, edges, a, b, stages, HU_0, HT, trace atoms,
  JBridge).
- **rep407.py**: bank replay over every stored k = 2 model (`bank/`, `direct406/` dumps, brief407 dumps and cex) and every
  cycle set of its core (all subsets when the core has ≤ 12 rows), split by branch, with the closed sets tallied
  separately. Output: `runs/rep407_bank.txt`. Its counts include duplicates (a cex is a copy of a dump). The deduplicated
  counts are given in the lead.
- **chk407.py**: a second independent checker (no shared code; written from the statements) used on each cex file.
- **scan407.py** (samples only), **nm407.py**, **gen407.py** (non-modular lattice generators, vacuity only).

### Report lines

Budget: five counted exact runs on named lattices (r1, r2, r3, r4b, r6; r2, r4b and r6 for the lead family). Three more
(r4, r5, r5b) were stopped before producing any result, when an earlier run had refuted their candidate, and were
returned to the budget. Vacuity checks (not counted): WS on gen28 SAT (47 s); WSC on 24 nm407 lattices, all unsat; WSC
on closure 7 14 10 20 #18, stopped (frontier §7: #18 has no J ≠ ⊤ cycle set).

```
BJ(2) [lead] | bank, 299 distinct models | ∀ S: fails iff J ≰ b(J)
  J≠⊤: 27 pairs (17 models) | 0 | mutant (HT at atoms ≤ p) 0 in bank   J=⊤: 310 pairs (22 models) | 0 | 0
BJ(2) [lead] | gen28 (28 el., H7, w7) exact, r1 | ∃ S, x: F(x,J) ≤ x, J ≰ x; SAT refutes
  J≠⊤: models ≥ 1 (WS SAT) | BJn unsat | BJp unsat -> silent
BJ(2) [lead] | gl_U8_R4_s3 (48 el., H8, w10) exact, r6 | same
  J≠⊤: models ≥ 1 (r2/r4b world models) | BJn unsat | BJp SAT (S = [9,10,11], J = 31, b(J) = p = 1 ≰ J)
       -> holds with power: PROVISIONAL (J=⊤ branch: no room on this lattice)
FlatCross(2) [lead] | bank | fails iff a chain point not above J is not flat
  J≠⊤: 27 | 0 | (no mutant run) -> bank only;   J=⊤: 310 | 28 (JFlat(J=⊤) refutations) -> J≠⊤ statement only
PJ(2) [B] | bank | fails iff F(⊥,J) ≰ J
  J≠⊤: 27 | 0 | mutant (HT at atoms ≤ p): 4 models (s406_jfp_hu0_k2_U8R4, s403_joinpost0p_hu0_k2_c7_18, cc8b JFP dump, r2 JPXp)
PJ(2) [B] | gen28 exact, r1 | ∃ S: F(⊥,J) ≰ J
  J≠⊤: ≥ 1 | JPX0 unsat | JPXp unsat -> silent
PJ(2) [B] | gl_U8_R4_s3 exact, r6 (mutant from r2) | same
  J≠⊤: ≥ 1 | JPX0 unsat | JPXp SAT (r2: S = [5,9,10], J = 24, p = 4 ≰ J) -> holds with power: PROVISIONAL
JointPrefix(2) | gl_U8_R4_s3 exact, r2 | ∃ S, t ∈ {⊥} ∪ trace atoms: F(t,J) ≰ J
  J≠⊤: ≥ 1 | JPX SAT (S = [5,6,7,8,10,11,12], J = 39, p = 16, t = 3 ≰ p, F(3,J) = 37) | JPXp SAT -> REFUTED
       (also on its closed sub-cycle [5,7,8,10,11,12]; gen28 r1 had no room: JPX unsat, JPXp unsat)
JointPrefix_p(2) | gl_U8_R4_s3 exact, r4b (1791 s) | t ∈ {⊥} ∪ {trace atoms ≤ p}
  J≠⊤: ≥ 1 | JPPn SAT (closed S = [5,6,7,10,11,12], J = 39, p = 13, t = 3 ≤ p, F(3,J) = 35 ≰ J) | JPXp SAT (r2) -> REFUTED
PPre(2), JFix(2) | bank | F(p,J) ≰ J, resp. F(p,J) ≠ J
  J≠⊤: refuted by s403_ustage1_hu1_k2_gen28, s404_maxflat_hu1_k2_gen28, s405_crossstep2_hu1_k2_U8R4 (and both run models) -> REFUTED
ClosedCover(2) | bank | ∀ closed S, ∀ rows: some S-in-edge meets in an atom ≤ p
  J≠⊤: s401_topbandw_k2_U8R4 with S = [5,7,8,9,10,12]: row 8's only in-edge 12 → 8 meets in 4 ≰ p = 13 -> REFUTED
TopJoin_HU0(2) [C] | gl_U8_R2_s1_down48 (48 el., H6) exact, r3 (324 s) | ∃ S: J = ⊤, ⊤ ∉ R_2, HU_0
  J=⊤: SAT -> REFUTED; shows room for TopJoin_tr (cex407_topjoin_hu0_down48.json)
```

Every refuting model is saved in `cex/` with sets, F, k and S, and checked by `chk407.py`; the ⊤ ∉ R_2 claim of the TopJoin
model is checked by `bf407.py` (stages):
`cex407_jointprefix_U8R4.json`, `cex407_jointprefixp_U8R4.json`, `cex407_closedcover_U8R4.json`,
`cex407_topjoin_hu0_down48.json`. The mutant models are in `runs/r2/mutant_JPXp_U8R4.json` and
`runs/r6/mutant_BJp_U8R4.json`.

## Pushes owed

BJ (provisional on gl_U8_R4_s3): width (gl_U8_R2_s1, w 14), size and non-modularity (closure 7 22 11 20 #18, 69 el.,
A6), the J = ⊤ branch (down48 or gl_U8_R4_s3_downJ), and a lattice of height ≥ 9. A second encoding of BJn. FlatCross:
a search column. PJ: the same pushes. TopJoin_tr: the calibrated mutant on down48.

## Already failed (do not repeat)

- **JointPrefix(2)** (J F_t-prefixed for t = ⊥ and every trace atom, i.e. T_joint = J): refuted by run 2, also on a
  closed sub-cycle. **JointPrefix_p(2)** (atoms t ≤ p only): refuted by run 4b. So the hinge at T = J is not available.
- **PPre(2)** (F(p,J) ≤ J) and **JFix(2)** (F(p,J) = J): refuted by the bank (above).
- **ClosedCover(2)** (every closed cycle is entered at every row through an atom ≤ p), and its "every minimal cycle"
  form: refuted (bank model). The "some closed sub-cycle" form held in every bank world pair (samples only); it is useless
  without JointPrefix_p.
- **TopJoin_HU0(2)**: refuted by run 3.
- From the frontier: JFP/JFQ/JFR, the no-world forms (`s406_jft_noworld`, `s406_jbt_noworld`), JoinPost0_tr with only
  p ≠ ⊥, SomeNextOutQ, QE, FJ/FJoutAll/WinOutQ, JDO, HingeGlue, TopBandK at J ≠ ⊤, UStage2, CrossStep_2, and JFlat at J = ⊤.

## Hard constraints

Sharpness: HU_0 cannot be dropped (`s406_jbt_noworld_k2_U8R4`). Trace HT cannot be dropped at J ≠ ⊤
(`s406_jbridge_hu0_k2_U8R4`) or at J = ⊤ (run 3). HT at the atoms ≤ p alone fails for BJ (run 6) and for PJ (run 2).
Design rules on file: name no single atom, edge or region in advance; hinge outputs at different tops do not glue; use HT
at all trace atoms together. **New rule from this brief:** do not route through F(t,J) ≤ J at trace atoms, not even below p
(runs 2 and 4b). HT at an atom must enter through a column the atom lies below, such as b ⊔ λ_c, and not through a
prefix condition at J.

## Formalization order

1. Done (`brief407/Prefix407.lean`; `cd lean && lake env lean …` exits 0; `#print axioms` reports only propext,
   Classical.choice and Quot.sound; no sorry, no native_decide/bv_decide; output `runs/lean_out.txt`):
   `joinBridge_of_bJ_flatCross`, `flatCross_of_joinPost_flat`, `le_bJ_of_joinPost`, `exists_closed_subcycle`,
   `closed_of_periodic`, `joinWitness_le_line`, `edge_meets_p_of_prefixed`, and the conditional lemmas with a refuted
   hypothesis: `edge_le_traceImage_of_prefixed`, `joinPost_of_cover`, `joinBridge_of_cover`,
   `joinBridge_of_jointPrefix_cover`, `target_le_bJ`, `le_bJ_iff_cover`, `self_le_image_of_le_p`.
2. The finite corollary of A1 (TraceJBridge_closed ⟹ C1 (world)), from `exists_closed_subcycle` with the edge relation.
3. The low cases of the lead's anatomy (b(J) ≠ ⊥; b(J) is not a trace atom below J) as a lemma. Then the decisive step.

## Expected report

One verdict per programme, from: proves / conditional lemma / normal form / new conjecture / collapses onto X /
restatement / refuted / untestable here / vacuous here. Expected: lead = `normal form` (BJ ∧ FlatCross ⟹ JBridge,
implied by JoinPost0 ∧ JFlat, all proved) + `provisional` for BJ (one lattice with power). B = `conditional lemma`
(RowsMeetP) + `provisional`. C = `refuted` (TopJoin_HU0) with a room correction. The JointPrefix family is `refuted`
(banked).

## Frontier corrections

F1. §8 owes "a J = ⊤ lattice where ⊤ ∉ R_2 is reachable (none found)". Under HU_0 it is reachable on
    gl_U8_R2_s1_down48 (run 3, `cex407_topjoin_hu0_down48`). Under HU_0 ∧ trace HT it is TopJoin_tr itself, still open.
F2. §8 and §2b call TopJoin the J = ⊤ half of TraceJBridge, but TopJoin's world is HU_1. The half is TopJoin_tr (A4).
F3. The §34.3z⁴⁰⁶ TraceJBridge mutant ("HU_0 without trace HT") drops a world hypothesis, so it is a cheap mutant. On
    gl_U8_R4_s3 its model `s406_jbridge_hu0` has HT failing at 2 of 4 trace atoms. A calibrated mutant (HT at all but one
    trace atom, or at the atoms ≤ p as used here) should be run before the four-lattice result counts as evidence with
    power.
F4. "No JBridge witness is an atom or a row" is a theorem (`joinWitness_le_line`).
F5. All TraceJBridge corpora are distributive, so change edges have no room on them (A6). Add modularity to the room
    vector, and list closure 7 22 11 20 #18 as the non-modular lattice with J ≠ ⊤.
F6. Record the rung as C1 ⟸ TraceJBridge_closed, which is weaker (A1, `exists_closed_subcycle`).
F7. Ladder: JoinPost0 ∧ JFlat ⟹ BJ ∧ FlatCross ⟹ JBridge (A2). Add JointPrefix, JointPrefix_p, PPre, JFix,
    ClosedCover and TopJoin_HU0 to the refuted table with their cex files.
F8. The T_joint = ⊤ line (JointPrefixTop) is pointless on the J ≠ ⊤ branch (A5a). The §³⁹³ note "J = T_joint in all
    near misses" does not extend to TraceJBridge's world (run 2).
F9. A note for the J ≠ ⊤ branch on gl_U8_R4_s3: in both refuting run models (runs 2 and 4b) the column-J chain is
    ⊥, p, ⊤ (F(p,J) = ⊤ = b(J)). JoinPost0 holds there because F(p,J) = ⊤, not because J is F(p,·)-fixed.
