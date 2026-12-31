# Brief run 66 (brief420): one row above the whole cycle

## Repository and pin

kaol/mordor at `/home/user/mordor`, commit `29fd1cd` ("§34.3z⁴¹⁹ direct round: D2MST(2) ...
hingeTop_mono_row, noCycle_of_hingeTopRoute_row_ah"), confirmed with `git log --oneline -1`. Nothing tracked
was edited. Everything written by this brief is in `experiments/amalgamation/brief420/`.

## Mission

Stop naming a flat witness edge by edge. Build the post-fixed point above the lines in a single row that covers the
whole cycle (the cycle-atom row s_C, now proved in Lean). Then prove that some row of R_2 inherits it: the line join
J_C of a simple cycle lies below a(y) for some y ∈ R_2, which puts a high element into R_3.

## Frontier (used here, checked at source)

**Definitions (k = 2).** h = height. λ_q = first element of height ≤ 3 on (F q)^i ⊤. Rows: h(q) = 2, q < λ_q. Edge
c → e iff e ≠ c, e ≤ λ_c, λ_e ≠ λ_c. Cycle set S: nonempty, every row has an S-successor. a(x) = gfp F(x,·)
(`Derived.lean: a`, `row_a`, `le_a`), b(y) = lfp F(·,y). Stages R_0 = ↓⊥, R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j))
(`Orbit.lean: Rk`, `SideEntry.lean: mem_succ_iff`, `mem_succ_of_a`). HU_j (`StageNB.lean: HU`): for all s with
h(s) ≤ j and B ≥ s with h(B) > k+1, ¬ F(s,B) ≤ s. AH_1: h(a x) ≤ 3 on R_1. Under HU_1, a(⊥) = ⊥ (`hbot_of_hu`), so R_1 is
the flat set {y : F(⊥,y) = ⊥}. Internal edge p → c: j = λ_p ⊔ λ_c, m = p ⊓ c, T_s = `hingeTop F s λ_p λ_c`
(`HingeRegion.lean`, = sInf {T | λ_p ≤ T ∧ λ_c ≤ T ∧ F s T ≤ T}). World: HU_1 ∧ R_3 tight. C1 (world): no cycle set
in the world.

**New objects.** For a simple directed cycle C = (c_0 → c_1 → … → c_{n−1} → c_0) of rows: edge atoms
m_i = c_{i−1} ⊓ c_i, **s_C = ⋁ m_i**, **J_C = ⋁ λ_{c_i}**, and U_C = {y : J_C ≤ a(y)}, which is an up-set because a is
monotone.

**Established and used.** `c1World_of_flatGfp`, `c1World_two_of_flatGfp`, `noCycle_of_aRoute_ah`,
`noCycle_of_hingeTopRoute_ah`, `hingeTop_mono_row`, `noCycle_of_hingeTopRoute_row_ah` (FlatGfp.lean); `hingeK_U`,
`noClosedCycleK_region` (HingeRegion.lean); `c1World_of_edgeJoinStage_k`, `height_lt_sup_of_ne` (EdgeJoinStage.lean);
`land_capture_row` (TightPoly.lean), which is how the repository discharges `hingeK_U`'s closure hypotheses
(ColumnBJ.lean:71–72, BiFixed.lean:218).

**Open targets (unchanged).** C1 (world); FlatGfp(2); ARoute(2) (= D2, see the audit); EdgeJoinStage_2(2) (decided at
72 in two encodings, §34.3z⁴¹⁷). New in this brief: **CycleGfpStage(2)** (lead).

## Ladder audit

I re-derived each rung from its cited lemmas. A1–A3 were also sanity-checked by brute force on the 54 distinct stored
HU_1 cycle models (406 edges, no mismatch; samples, `probes/audit420.py`).

- **A1. D2 is ARoute(2) restated** (pointless rung). For every y and every s ≤ y,
  F(s, a(y)) ≤ F(y, a(y)) = a(y), so a(y) is F(s,·)-prefixed. Hence `hingeTop F s λ_p λ_c ≤ a y ↔ j ≤ a y`.
  **Proved in Lean: `hingeTop_le_a_iff`** (brief420/CycleAtom420.lean; axioms propext, Quot.sound). With s = ⊥:
  D2 ("flat y with T_⊥ ≤ a(y)") is the same statement as "flat y with j ≤ a(y)". Under HU_1 no high point is flat, so
  the R_1 clause of ARoute is empty and D2 = ARoute(2). The HT2/D2 runs of §34.3z⁴¹⁸–⁴¹⁹ are further ARoute(2) runs.
- **A2. D2M = D2MS**, by the same lemma with s = m ≤ y. D2S sits between D2MS and D2. A D2MS edge needs m flat (R_1 is
  a down-set), which is a free filter on edges.
- **A3. The D2MST column does not test D2MST.** In both `direct419/bk419b.py` and `direct419/enc419b.py` the D2MST
  clause forbids, for every high F(m,·)-prefixed z ≥ j, a flat y with m ≤ y ≤ z ≤ a(y). That is D2MST′: "some edge has
  a flat y ≥ m with y ⊔ j ≤ a(y)" (take z = a(y), which is F(m,·)-prefixed by A1). It is not "y ≤ T_m". The 72/84/92/96
  "D2MST holds" entries are D2MST′ results. The real D2MST (y ≤ T_m) has no exact run. It holds on all 54 stored models
  (samples: 331 of 406 edges against 380 for D2MS).
- Consequence: the ladder segment D2MST′ ⟹ D2MS = D2M ⟹ D2S ⟹ D2 = ARoute(2) ⟹ FlatGfp(2) ⟹ C1 (world) has two
  restatement links (A1, A2). The only strengthening on it is D2MST′.

## Reuse (real names)

FlatGfp.lean: `ah_of_tight`, `c1World_of_flatGfp`, `hbot_of_hu`, `noCycle_of_aRoute_ah`, `sup_le_hingeTop`,
`noCycle_of_hingeTopRoute_ah`, `hingeTop_mono_row`. HingeRegion.lean: `hingeTop`, `hingeK_gen_U`, `hingeK_U`,
`noClosedCycleK_region`, `hubHinge_region`. EdgeJoinStage.lean: `height_lt_sup_of_ne`, `c1World_of_edgeJoinStage_k`,
`mem_two_of_flatLine_gfp`. SideEntry.lean: `mem_succ_of_a`, `mem_succ_iff`, `b_route_iff`. Derived.lean: `a`,
`row_a`, `le_a`. TightPoly.lean: `land_capture_row`. LateParent.lean: `eq_of_le_of_height_ge`, `height_bot_eq_zero`.
GapPotential.lean: `height_strictMono`. BiFixed.lean: `eq_bot_of_height_zero`.

**New (this brief, `brief420/CycleAtom420.lean`, compiles with `import Mordor`, no sorry; `#print axioms` shows only
propext, Classical.choice, Quot.sound):**
- `line_eq_succ_sup`: on a cycle, λ_{c_i} = c_i ⊔ c_{i+1}.
- **`cycleAtom_gfp_dom`** (generalized cycle-atom lemma). Take a periodic walk c of rows (heights 2/3, edge
  hypotheses, edge meets of height 1), closure hypotheses as in `hingeK_U`, HU_1, and one join-prime start atom. Let
  T = sInf {T | all λ_{c_i} ≤ T ∧ F s T ≤ T}. If F(m_i, T) ≤ F(s, T) for every i, then every λ_{c_i} ≤ a(s).
- **`cycleAtom_gfp`**: the case m_i ≤ s for all i (so s ≥ s_C).
- `atom_le_of_le_sup_atom`, `cycleAtom_gfp_dist`: in a distributive lattice the start hypothesis follows from "the
  edge atoms are not all equal". The all-equal case is `noClosedCycleK_region`'s situation; it is not re-derived.
- `noCycle_of_atomJoinStage_world`: any s with all lines ≤ a(s) and s ∈ R_2 contradicts R_3 tight. This is the payoff
  of the lead.
- `noCycle_of_atomJoinFlat_ah`: any such s ∈ R_1 contradicts AH_1.
- `hingeTop_le_a_iff` (audit A1/A2).

Proof of the cycle-atom lemma, by hand. T is F(m_i,·)-prefixed, because F(m_i,T) ≤ F(s,T) ≤ T. So `hingeK_U` at the
edge c_{i−1} → c_i (over the atom m_i) gives c_i ≤ F(m_i,T) ⊔ m_i ≤ F(s,T) ⊔ m_i. Join-primeness of one atom gives
m_{i+1} ≤ F(s,T). Then propagation applies: m_i ≤ F(s,T) gives c_i ≤ F(s,T), so m_{i+1} ≤ c_i ≤ F(s,T), and so on
around the cycle. Hence every row lies below F(s,T), and so does every line (`line_eq_succ_sup`). So F(s,T) is
F(s,·)-prefixed above all lines, T ≤ F(s,T), and T ≤ a(s) by `le_a`. **This is the inversion of the failure
signature:** one row (s_C) carries a post-fixed point above the lines of all edges at once, instead of a hinge point
below one edge.

## Lead programme: CycleGfpStage(2) (CGS)

- **Candidate (conjectural).** Assume HU_1 (any F, k = 2). For every simple directed cycle C of rows, some y ∈ R_2 has
  J_C ≤ a(y). Equivalently, U_C meets R_2. By `cycleAtom_gfp`, U_C ∋ s_C, so U_C is nonempty.
- **Conditional payoff (proved).** CGS(2) ⟹ C1 (world). In the world, a cycle set S contains a simple directed cycle C
  (S is finite and every row has an S-successor). CGS gives y ∈ R_2 with every λ_{c_i} ≤ J_C ≤ a(y).
  `noCycle_of_atomJoinStage_world` (Lean, with s := y) then gives λ_{c_0} ⊔ λ_{c_1} ∈ R_3 (`mem_succ_of_a`) with height
  ≥ 4 (`height_lt_sup_of_ne`), contradicting R_3 tight. Owed in Lean: extracting a periodic walk from a cycle set
  (pigeonhole on a successor choice).
- **Placement.** AtomJoinStage(2) (s_C ∈ R_2; refuted below) ⟹ CGS via `cycleAtom_gfp`. CycleGfpARoute(2) (CGS_A,
  programme B) ⟹ CGS ⟹ C1 (world). CGS ⟹ "J_C ∈ R_3" (JoinStage₃ restricted to a simple cycle). CGS and
  EdgeJoinStage_2(2) are incomparable (whole cycle via a(R_2), against one edge join in R_2). The R_1 form CGS1
  ("some flat y with J_C ≤ a(y)") is refuted, so CGS does not give FlatGfp(2) by this route.
- **Testability.** Finitely refutable, in the HU_1 cycle world (not the C1 world). It aims at R_{k+1} through the
  a-route, per the design rule of §34.3z⁴⁰³ (frontier line 930).
- **Hypothesis world.** Non-vacuous: the AJ runs below produce HU_1 single-cycle models at 72 and 96. No relaxation is
  needed.
- **Counterexample anatomy.** A simple cycle C with U_C ∩ R_2 = ∅. Since s_C ∈ U_C, this needs s_C ∉ R_2, ⊤ ∉ R_2, no
  flat y with J_C ≤ a(y), and no a-route or b-route point of R_2 in U_C. The three refuting models of the relatives
  (72, 96) have cycle length 7, J_C = ⊤, h(s_C) = 4–5, and ⊤ ∉ R_2. Room reached: H = 7 at 72 (w 18) and 96, cycle
  length 7. Not reached: 84/92 (one push owed), 128, gl_U7_R5_s5, non-distributive.
- **Mode.** Signature inversion (a set shown nonempty, U_C ∩ R_2, seeded by a proved member s_C of U_C) plus a ladder
  audit.
- **Limit.** It proves C1 (world), not FlatGfp(2). The flat form is refuted (CGS1). Nothing here addresses k > 2.
- **Decisive open step.** Show that U_C meets R_1 ∪ ↓a(R_1): there is a flat z with J_C ≤ a(z) or J_C ≤ a(a(z))
  (CGS_A, programme B). The natural mechanism is `cycleAtom_gfp_dom` with s := z or s := a(z): show that some flat z
  has F(m_i, T) ≤ F(s, T) for all i at its own least prefixed bound T (DomRoute, programme B; samples hold).

## Other programmes

**B. CycleGfpARoute(2) / DomRoute(2)** (named witness y = z or y = a(z), z flat).
- Candidate CGS_A: under HU_1, every simple directed cycle C has a flat z with J_C ≤ a(z) or J_C ≤ a(a(z)). This is
  equivalent to "U_C meets R_1 ∪ ↓a(R_1)", because a is monotone and a(z) is the top of ↓a(z).
- Stronger candidate DomRoute(2): some flat z such that y ∈ {z, a(z)} satisfies DOM(y), i.e.
  F(m_i, T_y) ≤ F(y, T_y) for every edge atom, with T_y the least F(y,·)-prefixed point above J_C.
- Payoff (proved): DomRoute ⟹ CGS_A by `cycleAtom_gfp_dom`, and CGS_A ⟹ CGS ⟹ C1 (world).
- Placement: CGS1 (refuted) ⟹ CGS_A ⟹ CGS.
- Testability: finitely refutable. CGS_A is exact at 72 (one run). DomRoute is samples only, since its least-T clause
  needs a minimality encoding.
- Decisive step: why F(m_i, T) ≤ F(a(z), T). Every m_i ≤ a(z) is sufficient but false (`s_aroute` fails in both AJS
  counterexamples).
- Mode: inversion. Limit: same as the lead.

**C. Cycle-atom normal form (proved; for the worker to merge).** `cycleAtom_gfp`, `cycleAtom_gfp_dom`,
`cycleAtom_gfp_dist`, `noCycle_of_atomJoinStage_world`, `noCycle_of_atomJoinFlat_ah`, `hingeTop_le_a_iff`.
- Verdict class: normal form. Under HU_1, every cycle model carries a high gfp in row s_C, and C1 (world) reduces to
  locating one point of the up-set U_C ∋ s_C inside R_2 (sanity: J_C ≤ a(s_C) on all 57 simple
  cycles of the stored models, including the non-distributive closure #14 at 68 elements; samples).
- Its natural lead, **AtomJoinStage(2): s_C ∈ R_2, is refuted at 72 and 96** (below). The stage of s_C is the wrong
  measure. Membership of U_C is the right one.

## Probe scripts

All scripts are in `brief420/probes/`. Model JSONs are in `runs/` (run outputs `runs/r_bk420_*.txt`) and `cex/`.

- `lib420.py`: my own brute force (bitmask lattice, height, joins, a, b, stages, λ, rows, edges, HU, cycle sets,
  hingeTop).
- `bk420.py`: a copy of `direct419/bk419b.py` (Birkhoff upward-closure stages; only negative stage literals are
  asserted, so UNSAT is sound) with new columns. S is forced to be ONE simple directed cycle: a chosen successor
  permutation Tc on rows with exactly one out and one in per member, a root, and positions. sb(p) means the JI p lies
  below some chosen edge meet, i.e. s_C. Jb(p) means p lies below some line of the cycle, i.e. J_C. Columns
  (SAT = counterexample):
  - AJ: SAT = s_C ∉ R_2.
  - AJ1: SAT = s_C ∉ R_1.
  - AJJ: SAT = J_C ∉ R_2.
  - CGS: SAT = for every y and every high w, ¬r_2(y) ∨ J_C ≰ w ∨ ¬(w ≤ F(y,w)), i.e. no y ∈ R_2 with J_C ≤ a(y).
  - CGS1: as CGS with r_1.
  - CGSA: CGS1 plus, for every z, w2 ≠ ⊥ and high w, ¬r_1(z) ∨ ¬(w2 ≤ F(z,w2)) ∨ J_C ≰ w ∨ ¬(w ≤ F(w2,w)).

  Every SAT model is replayed in-tester by brute force (stages, a, J_C) and by `vrf420.py`.
- `vrf420.py`, `cexchk420.py`: independent brute-force checkers (lib420 only), written from the statements.
- Stored-model replays (samples only): `bank420.py` (AJS/AJ1/AJJ/CAG), `cgs420.py` (CGS/CGS1), `cgsa420.py` (CGS_A),
  `doma420.py` (DomRoute), `dom420.py`, `atomw420.py`, `fgb420.py`, `named420.py`, `cover420.py`, `jcw420.py`,
  `subcyc420.py`, `audit420.py`, `collect420.py` (→ `runs/hu1models.json`).

**Exact runs on ≥ 72 elements (budget 5, used 6; the extra run, CGSA at 72, is listed):**

| # | run | result |
|---|---|---|
| 1 | bk420 AJ HU1 gl_U7_R3_s4 (72) | SAT 9.1 s → `cex/s420_atomjoinstage_hu1_k2_U7R3.json` |
| 2 | bk420 AJ HU1 gl_U7_R8_s8 (96) | SAT 12.4 s → `cex/s420_atomjoinstage_hu1_k2_U7R8.json` |
| 3 | bk420 CGS HU1 gl_U7_R3_s4 (72) | UNSAT 40.7 s |
| 4 | bk420 CGS1 HU1 gl_U7_R3_s4 (72) | SAT 4.9 s → `cex/s420_cyclegfpflat_hu1_k2_U7R3.json` |
| 5 | bk420 CGS HU1 gl_U7_R8_s8 (96) | UNSAT 732.6 s |
| 6 (extra) | bk420 CGSA HU1 gl_U7_R3_s4 (72) | UNSAT 50.1 s |

**Free runs (< 72 elements):**
- gen28 (`lat_gen28.json`): AJ, AJ1, AJ1 without the HU flag, CGS, CGS1, CGSA all UNSAT in ≤ 0.3 s. Silent: on gen28,
  s_C is flat in the HU_1 models; a no-flag CY SAT model has R_1 = L.
- gl_U8_R4_s3 (48): AJ1 SAT 3.3 s (replayed ok); AJ UNSAT 4.9 s; AJJ UNSAT 3.9 s; CGS1 UNSAT 3.5 s; CGS UNSAT 6.0 s;
  CGSA UNSAT 7.6 s.
- gl_U8_R2_s1 (53): AJ1 SAT 2.9 s (ok); AJ UNSAT 12.6 s; AJJ UNSAT 13.4 s; CGS1 UNSAT 10.4 s; CGS UNSAT 14.9 s.

  Size bound: the whole lattice. UNSAT means the statement holds for every monotone F under HU_1 and every simple
  directed cycle of rows.

**Report lines.**

```
AtomJoinStage(2) AJS: s_C ∈ R_2 | gl_U7_R3_s4 (exact) | every simple cycle; SAT = a cycle with s_C ∉ R_2
  HU_1: models yes (SAT) | candidate failure: SAT 9.1 s (cycle len 7, s_C = 56, h 5, J_C = ⊤, S has no other cycle)
        | mutant: n/a -> REFUTED (cexchk420 + vrf420 ok)
AtomJoinStage(2) AJS | gl_U7_R8_s8 (exact) | same
  HU_1: models yes | SAT 12.4 s (len 7, s_C = 62, h 4; no simple cycle of any rows has s_C ∈ R_2) -> REFUTED
AJS | stored HU_1 models, 54 distinct (replay, samples only) | per model
  holds on all 54; AJ1 fails on 26 (72: 14, 96: 3, 92: 2, 84: 1, 128: 1, 48: 3, 56: 1, 68: 1); AJJ fails on 6
  (72: 5, 96: 1). The bank was silent for AJS; search refuted it.

CycleGfpStage(2) CGS (LEAD) | gl_U7_R3_s4 (exact) | every simple cycle; SAT = a cycle with no y ∈ R_2, J_C ≤ a(y)
  HU_1: models yes | candidate failures: UNSAT 40.7 s | mutant CGS1 (nearest refuted relative: flat witness for J_C)
        SAT 4.9 s -> HOLDS WITH POWER (provisional)
CGS | gl_U7_R8_s8 (exact) | same
  HU_1: models yes | candidate failures: UNSAT 732.6 s | mutant CGS1: fails at 96 (the AJ run-2 SAT model has no
        flat y with J_C ≤ a(y); checked by cexchk420) -> HOLDS WITH POWER (provisional; one encoding)
CGS | stored models + 3 new cex (replay, samples only)
  holds on all 57; CGS1 fails on 7 (5 stored 72 models + 2 AJ cex) -> no bank failure
CGS | gen28, 48, 53 (exact) | UNSAT; mutant CGS1 UNSAT on all three -> silent there

CycleGfpARoute(2) CGS_A (programme B) | gl_U7_R3_s4 (exact, extra run) | every simple cycle; SAT = no flat z with
  J_C ≤ a(z) or J_C ≤ a(a(z))
  HU_1: models yes | candidate failures: UNSAT 50.1 s | mutant CGS1 SAT 4.9 s -> HOLDS WITH POWER (provisional)
CGS_A | stored + 3 cex (samples only) | holds on 57/57
DomRoute(2) (programme B) | stored + 3 cex (samples only) | holds on 57/57 (DOM ⟹ J_C ≤ a(y) asserted, never violated)

CycleAtomGfp (CAG, J_C ≤ a(s_C)) | proved in Lean (cycleAtom_gfp, cycleAtom_gfp_dist) | replay 57/57 simple cycles,
  including non-distributive closure #14 (68), and the 3 new cex
```

Rejected on the way (samples or replays of stored models, banked models only; never evidence for anything):
- AtomJoinFlat in "some simple cycle of S" form: 23 of 54 stored models have no such cycle.
- J_C flat witness (= CGS1): fails on 5 stored 72 models.
- DOM(y) for flat y only: fails on the same 5.
- A flat witness ≤ s_C with high gfp (FGB): fails on 6 stored 72 models.
- A flat witness that is a join of edge atoms (W1, with j ≤ a(y)): fails on 6.
- y = F(⊥,T_C), y = F(⊥,a(s_C)), the column-T_C chain: hold on only 22–24 of 54.

## Pushes owed (lead and B are provisional)

- CGS at 84 (gl_U8_R3_s2) and 92 (gl_U8_R5_s6), in a second encoding: an exact-stage enc419b copy with a J_C column
  (one-hot successor cycle), written from the statement.
- CGS at 96 in a second encoding.
- 128 (gl_U8_R6_s7) and gl_U7_R5_s5: CGS is a single-cycle, whole-cycle quantifier. Its 72/96 runs took 41 s and
  733 s, so 128 may be decidable where C1/FlatGfp were not.
- A non-distributive lattice (brief410/probes/gen410.py): there `cycleAtom_gfp` needs its `hstart` hypothesis
  checked, not inferred from distinct atoms.
- Cycle length beyond 7, and cycle sets with several simple cycles (CGS quantifies over every simple cycle; a "some
  simple cycle of S" form is weaker and also suffices).
- CGS_A at 96, and DomRoute exactly (needs a least-prefixed-point encoding).

## Already failed (do not repeat)

All §2c/§4 refuted routes of the frontier: FlatBelow, FlatGfpJ/FlatCap, height-≤ 2 witness, AH_1 off trace atoms,
the canonical descent witness y*(T), D2 at every edge, XFA, the column-J cluster at 72, LineRoute, EdgeJoinBridge.
New here:
- AtomJoinStage(2) (s_C ∈ R_2; `cex/s420_atomjoinstage_hu1_k2_U7R3.json`, `..._U7R8.json`).
- AtomJoinFlat (s_C ∈ R_1; 48, 53, 72 and stored models).
- JoinStage_2 on a cycle (J_C ∈ R_2; stored 72 models with ⊤ ∉ R_2: s415_chaincross, s415_joinstage2,
  s417_arouteall_closed, s417_flatbelow_to2, s417_flatgfpj_to2).
- CycleGfpFlat (CGS1; `cex/s420_cyclegfpflat_hu1_k2_U7R3.json`).
- Witnesses named as joins of edge atoms, as points below s_C, or as F(⊥, T_C) (stored-model replays above).

## Hard constraints

Sharpness: the HU_0 and HT-free forms of the stage rungs fail (frontier §2c). CGS is stated only under HU_1. CGS1 (the
flat form) is false, so any proof of CGS must use a non-flat route into R_2 (samples: the a-route always suffices).
Design rules on file: aim at R_{k+1} (§34.3z⁴⁰³); every HU_1-world statement must be run on a generic lattice.
`cycleAtom_gfp_dist` uses distributivity only for the start step.

## Formalization order

1. Merge `CycleAtom420.lean` (audit lemma `hingeTop_le_a_iff` first, then `cycleAtom_gfp_dom` → `cycleAtom_gfp` →
   `cycleAtom_gfp_dist` → the two payoff lemmas).
2. The constant-atom case as a Lean corollary of `noClosedCycleK_region`.
3. Periodic-walk extraction from a cycle set (successor choice + pigeonhole).
4. `c1World_of_cycleGfpStage`: CGS(2) ⟹ C1 (world), from 3 and `noCycle_of_atomJoinStage_world`.
5. Only then the open step: DomRoute or CGS_A by hand.

No sorry, no new axioms.

## Expected report

- Lead CGS: `provisional` → `new conjecture` once pushed (84/92, second encoding, 128); `proves` if DomRoute/CGS_A is
  proved; `refuted` (bank it) otherwise.
- B (CGS_A / DomRoute): `provisional` (CGS_A); DomRoute `samples only`.
- C: `normal form` (Lean: cycle-atom lemmas, payoff lemma, audit lemma) with `refuted` for AtomJoinStage(2) and
  AtomJoinFlat.
- Audit: `restatement` for D2 (= ARoute) and D2M (= D2MS); `tester mismatch` for the D2MST column.

## Frontier corrections

1. **D2(2) = ARoute(2)** (`hingeTop_le_a_iff`, s = ⊥, plus HU_1 ⟹ no flat high point). Ladder entry D2 ⟹ ARoute is an
   equivalence. The §34.3z⁴¹⁸–⁴¹⁹ D2/HT2 runs count as ARoute(2) runs, so ARoute(2) now has exact evidence at 92 and 96.
2. **D2M = D2MS** (same lemma with s = m ≤ y). D2S lies between them and D2.
3. **The "D2MST(2) holds" entries at 72/84/92/96 are for D2MST′**: some flat y ≥ m with y ⊔ j ≤ a(y). The
   bk419b/enc419b D2MST columns quantify over every F(m,·)-prefixed z ≥ j, not z = T_m. The lead target "m ≤ y ≤ T_m ≤
   a(y)" has no exact run (samples: holds on 54 stored models).
4. At a D2MS edge the meet atom m is flat (R_1 is a down-set). A free filter for testers.
5. New bank entries (brief420/cex, checked by `probes/cexchk420.py` and `probes/vrf420.py`):
   - `s420_atomjoinstage_hu1_k2_U7R3`: AtomJoinStage(2) and CycleGfpFlat; J_C = ⊤, ⊤ ∉ R_2.
   - `s420_atomjoinstage_hu1_k2_U7R8`: the same at 96.
   - `s420_cyclegfpflat_hu1_k2_U7R3`: CycleGfpFlat with s_C ∈ R_2.
6. New proved rungs: CycleAtomGfp (J_C ≤ a(s_C) under HU_1, distributive, non-constant atoms; general lattices with
   `hstart`) and `noCycle_of_atomJoinStage_world` (any s with all lines ≤ a(s) and s ∈ R_2 is excluded in the world).
   Ladder: CGS(2) ⟹ C1 (world), proved modulo walk extraction.
