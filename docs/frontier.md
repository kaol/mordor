# Frontier — kaol/mordor @ §34.3z⁴⁴⁰

Self-contained frontier for an outside briefer. It is a summary of `docs/rounds/26-v3.7.md` §34.3z³⁴³–§34.3z⁴⁴⁰, rebuilt
from the log, `README.md`, `lean/README.md`, `experiments/amalgamation/README.md` and `experiments/amalgamation/bank/index.json`
(466 entries). Check every entry at source. Each one names its section, and each Lean name was found by grep in
`lean/Mordor/*.lean` with its file given.

## 0. Build, trust, evidence

- Build: `export PATH=/opt/lean/lean-4.28.0-linux/bin:$PATH; cd lean; lake build` (Lean 4.28.0, Mathlib v4.28.0; 1587
  jobs as of §34.3z⁴⁰⁷; PointerCycle imports Mathlib.Data.ZMod.Basic). Mathlib's cache comes from `lakecache.blob.core.windows.net`. Without it Mathlib builds from source.
- Trust: every file in this lineage (EnvViolProof, LineDipLine, DiagBackGood, PhiBase, LateCover, LevelKCut, LevelKTransfer,
  CellExit, ExitUp, TightPoly, TightCycle, MeetCycle, MeetCycleMin, EdgeCycle, StageHinge, StageNB, HUCycle, EdgePolygon, TripleCell, PointerCycle, TopEntry, BTopWlog, BiFixed, EdgeJoin, HingeSide, Hub, HubSplit, …, QDom, EdgeJoinStage) uses only `propext`,
  `Classical.choice` and `Quot.sound`, with no `sorry` and no `native_decide`. Older generated certificate files (Height4/5,
  CutHeight4/5, OHHeight4, OHHeight4R, OHCube4*) use `bv_decide`, which adds `Lean.ofReduceBool`. The log reports
  standard axioms for every lineage theorem. The lineage takes its lower heights from `ohAt_lt_four` (FeederStage.lean)
  and never from `ohAt_lt_five` (OHRigid.lean, §34.3z³⁴⁷).
- Evidence rule: only exact (SAT/UNSAT) runs count. A run counts only if the hypothesis has models on the corpus and a
  deliberately false mutant fails on the same corpus ("holds with power"). Every SAT model is replayed by brute force.
  Two independent encodings make a claim evidence. One encoding makes it **Unverified**. Samples over stored models are
  never evidence.
- Tags: [P] proved in Lean · [p] paper only · [O] open · [R] refuted (exact, banked) · [U] unverified (one encoding or
  samples) · [V] vacuous or untestable here · [N] normal form or restatement (proved equivalent, so no progress in itself).
- Protocol: after two direct rounds in a row with no new rung, the next round is a brief (§34.3z³⁵², §34.3z³⁵⁶). Brief runs
  37–54 were §34.3z³⁴⁴, ³⁴⁶, ³⁴⁸, ³⁵¹, ³⁵³, ³⁵⁷, ³⁶⁰, ³⁶², ³⁶⁷, ³⁷⁰, ³⁷³, ³⁷⁵, ³⁷⁷, ³⁸⁰, ³⁸², ³⁸⁵, ³⁸⁸ and ³⁹⁰. The next brief is run 55 (due now: §34.3z³⁹¹ and ³⁹² added rungs but no proof step, and the Lean attempt found the crux is J ≠ ⊤).

## 1. Definitions (as in the log)

- **Lattice.** L is a complete lattice with `NoChain α (H+1)` (edge-height ≤ H). h = `height H` is the edge-height rank,
  with h ⊥ = 0. A column y is **high** at level k when h y ≥ k + 2.
- **Map.** `F : α →o α →o α` is monotone in both arguments. Row x is y ↦ F(x, y) and column y is x ↦ F(x, y).
  - a(x) = νy.F(x, y) is the gfp of row x. b(y) = μx.F(x, y) is the lfp of column y (Derived.lean).
  - A **rise** is q < a q.
  - A **lower cell** of x at y is F(x, y) ≤ x. An **upper cell** is y ≤ F(x, y).
- **Stages.** R_0 = ↓⊥ and R_{k+1} = ↓(R_k ∪ a(R_k) ∪ b⁻¹(R_k)) (`Rk`, `step`, Orbit.lean). The stages are increasing down-sets.
  The a-route is `mem_succ_of_a` (SideEntry.lean).
  - R_k is **tight** when every z ∈ R_k has h z ≤ k.
  - An **ahead** element lies in R_j with h > j. It is never good when R_{j+1} is tight (`not_good_of_ahead`, LateParent.lean).
  - q is **on time** when q ∈ R_k and h q = k.
- **OHAt H** (HeightInduction.lean): for every lattice of edge-height ≤ H and every G, ⊤ ∈ R_H.
  - Proved with standard axioms for H < 4 (`ohAt_lt_four`). H = 4 is proved only with `bv_decide` (`ohAt_4'`).
  - "OHAt below k" (∀ H' < k, OHAt H') is the height-induction hypothesis that every level-k lemma carries.
  - Its `_le_four` corollaries are unconditional for k ≤ 4.
- **Top target.** `CutMaps F` (Cut.lean): every nonempty down-set closed under a and under b-preimages is all of L. The
  target is CutMaps for every F at every edge-height. It is proved at H ≤ 5 (with `bv_decide` trust) and open at 6
  (§34.3z³⁴⁷).
  - Chain to the target: `cutMaps_of_restartGood` (RestartGood), `restartGood_of_backGood1` (BackGood1). `BackGood1`,
    `RestartGood` and `IsGood` are in LateParent.lean; `BackGood1At` is in DiagBackGood.lean.
- **Good** (`IsGood`): p ≤ a p, or (F p)^i ⊤ = p for some i, i.e. row p's descent from ⊤ meets p.
- **Descent and landing.** The descent of row q is d_i = (F q)^i ⊤. The **landing** λ_q = λ_k q is the first d_i with
  h ≤ k + 1. Row q's **own cell** is q ≤ F(q, λ_q).
- **World W(k).** ⊤ ∉ R_{k+1}, R_{k+1} tight, R_k not tight (brief346/brief.md; carried as hypotheses in `BackGood1At`,
  `PhiCert`, `CertAtomK`). Several Lean lemmas use only the first two clauses ("level-k world").
- **DiagFree(k)** (`DiagFree F H k`): no r ∈ R_i with 1 ≤ i < k, i ≤ h r and r ≤ F(r, r). The **residue** is W(k) ∧ DiagFree(k).
  In it a ⊥ = ⊥ (`a_bot_of_diagFree`), and no on-time x ∈ R_i with i + 1 < k rises (`not_rise_of_diagFree`).
- **ResGood(k), k ≥ 2.** In the residue, some g ∈ R_k with g ≠ ⊤ and h g ≥ k is good, so g is on time. This is exactly the
  hypothesis `hres` of `cutMaps_all_of_diagFree`.
- **Level-k normal forms.**
  - **CellK / CellProduction:** some on-time q has q ≤ F(q, λ_q).
  - Φ_q(y) = ⨆_{r ⋖ q} F(r, y) (`phiK`).
  - **PhiCert(k)** (`PhiCert`): some on-time q rises or has Φ_q(λ_q) = q.
  - **CellFix:** for on-time q, F(q, λ_q) = q ⟹ Φ_q(λ_q) = q.
- **Level-k violators and cuts.**
  - **Full base:** every lower cover of q lies in R_{k−1}.
  - **LateCfg / LateCover:** see `LateCfg` and `LateCover` (LateCover.lean).
  - **Dip** at q: λ_q ⊓ Φ_q(⊤) ≤ q.
  - **Cut** w: w ≠ ⊤, h w ≥ k + 2, and F(x, w) ≤ w for every x ∈ R_k ∩ ↓w.
  - **Φ-cut:** a cut with Φ_x(⊤) ≤ w for the on-time x ≤ w.
- **HT conditions** (all at level k).
  - **HT at s:** ∀ B with h B ≥ k + 2, ¬ F(s, B) ≤ s. In the world HT holds on R_k (`tbK`, PhiBase.lean).
  - **ZT** (level 1) is HT at ⊥ with k = 1. **Ta / AH_j:** h(a x) ≤ k + 1 for x ∈ R_j.
  - **HT_j:** HT at every x with h x ≤ j, at every high column.
  - **HU_j** (`HU F H k j`): HT at every s with h s ≤ j, but only at high columns B ≥ s. HU_j is weaker than HT_j.
  - **TK_j** (`TK F H k j`): HT on the stage R_j, at every high column. Its normal form is `tk_iff_bstage`: every y with
    b y ∈ R_j has h y ≤ k + 1.
- **Top-entry flags** (ex45–ex47).
  - **TO_j:** ⊤ ∉ R_j.
  - **TA_j:** no r ∈ R_j has F(r, ⊤) = ⊤, i.e. ⊤ ∉ a(R_j).
  - **TH_j** (`TH F H k j`): TA_j restricted to r with h r ≥ k. **TL_j:** TA_j restricted to h r ≤ k − 1.
  - **TB_j:** b ⊤ ∉ R_j.
  - **NB_j:** every u with b u = u and h u ≤ j lies in R_{h u}.
- **Exit-up digraph** (§34.3z³⁵³).
  - Vertices X: on-time q ∈ R_k with q < λ_q, λ_q ≠ q and λ_q ∉ R_k.
  - Edge c → e iff e ≤ λ_c and λ_e ≠ λ_c. Then λ_c = c ⊔ e (`line_eq_sup`), and there are no 2-cycles
    (`exitUp_no_twoCycle`). A **sink** has no out-edge.
  - Rows split into **riser** (F(q, λ) = λ), **fed** (F(q, λ) = q = b λ) and **sideways** (F(q, λ) ∥ q)
    (`exitUp_trichotomy_ohBelow`). Only sideways rows lack the cell.
  - From §34.3z³⁶¹ on, "cycle" usually means a cycle of the same edge relation among **any** height-k rows q < λ_q, with no
    R_k membership (tester column NCCr, flag `noworld` or flagged worlds).
- **Statements about the digraph.**
  - **C1** (NoClosedCycle_k): no directed cycle.
  - **C2** (SinkCert_k): some sink is good.
  - **SinkCell:** some sink is a riser or fed.
  - **ExitUpExists:** X ≠ ∅.
- **Cycle shape.**
  - A cycle is **chordless** when it is a minimal nonempty successor-closed set (`SuccClosedK`, MeetCycleMin.lean).
  - Its **meet** is ⨅C. An **edge meet** is c_i ⊓ c_{i+1}.
  - **depth** := k − h(⨅C). Depth 1 is the common-lower-cover case.
  - **DepthBound:** every minimal successor-closed subfamily has depth ≤ 2.
- **Named conjectures.** "No cycle of height-k rows" under each hypothesis:
  - **StageC1(k):** TK_{k−1}.
  - **UpBandC1(k):** HU_{k−1} (∧ NB_{k−1}).
  - **TopBand(k):** HU_{k−1} ∧ ⊤ ∉ R_{k−1}.
  - **TopBandH(k):** HU_{k−1} ∧ TH_{k−2}.
  - **HTK(3):** HU_2 ∧ TK_1. **TopStage:** TK_{k−2} ∧ ⊤ ∉ R_{k−1}. **ATK:** R_{k−1} of height ≤ k + 1.
  - **D1′:** a cycle under HU_{k−1} puts ⊤ into R_{k−1}. This is TopBand's contrapositive.
  - **D1″:** a cycle under HU_{k−1} gives r ∈ R_{k−2} with h r ≥ k and F(r, ⊤) = ⊤. This is TopBandH's contrapositive.

## 2. Buckets

### 2a. Established [P]

- **Level 1 is closed (§34.3z³⁴³, EnvViolProof.lean, LineDipLine.lean).**
  - `trap_seq`, `line_selfLand_seq`, `envViol_fixed_gen`, `envViolFix_W0`.
  - **`certAtom_all`**: CertAtom for every map, via `certAtom_of_envViolFix2` and `certAtom_of_reduceN_IH`.
  - `cert1_of_certAtom`, **`goodAtom1_all`**, `backGood1_one_all`, `no_dipLine`, `lineDip_of_lineDip0`.
- **Ladder audit and stage collapse (§34.3z³⁴⁴, DiagBackGood.lean).**
  - `backGood1At_zero`, `restartGood_one_all`, `goodBase_one_all`, `goodBaseAt_of_backGood1At`,
    `restartGoodAt_of_backGood1At`.
  - The diagonal stage collapse `backGood1At_of_diag`, with `isGood_of_restr` and `height_val_Icc`, plus `diagPostInv` and
    `Rk_restr` (IntervalOrbit.lean).
  - `topGood_of_backGood1_below`, **`backGood1_all_of_diagFree`**, **`cutMaps_all_of_diagFree`**: Cut for every map ⟸ ResGood.
  - `isGood_of_landCell`, `good_of_certAtomK`, `cutMaps_all_of_certAtomK`.
- **Normal forms of ResGood [N].** All of these are proved equivalences, so none counts as progress.
  - `isGood_iff_cellK` (§34.3z³⁴⁶): ResGood ⟺ CellK. `certK_up`: CKox ⟺ CKmox.
  - `isGood_iff_exitCell` with `landExit_of_ownCell` and `cellExit_world` (§34.3z³⁵¹): an own cell forces λ_q ∉ R_k and
    h λ_q = k + 1.
  - **CellFix** (`cellFix_world_ohBelow`, `cellFix_world_le_four`) and **PhiCert ⟺ ResGood** (`phiCert_of_resGood_ohBelow`,
    `_le_four`, `good_of_phiCert`), both §34.3z³⁵¹.
  - `isGood_iff_raiseCell`: every raise, envelope or meet-of-descents programme is a search for one DL point.
  - `isGood_iff_feeder_ohBelow`: q is good iff it rises or b(λ_q) = q. `exitUp_trichotomy_ohBelow` (§34.3z³⁵³).
  - `exitRow_of_good` (§34.3z³⁵⁷): ResGood ⟹ ExitUpExists.
- **Conditional certificates.** Each is proved, but its existence hypothesis is refuted (§2c).
  - The violator lemma `envViol_goodK` (full base, §34.3z³⁴⁶) and `envViol_goodK_ohBelow` (no full base, via
    `lateCover_of_ohBelow` and `lateCover_le_four`, §34.3z³⁴⁷).
  - The dip certificate `violator_of_dip` and `good_of_dip` (§34.3z³⁴⁸).
  - The restriction lemmas `Rk_restrict_sub`, `restrict_tight`, `restrict_top_not_mem`, `diagFree_restrict`, `aGood_restrict`
    (§34.3z³⁴⁸).
  - The transfer across a Φ-cut `good_of_phiTransfer` and `good_restrict_phi` (§34.3z³⁴⁹).
  - The second line `good_of_secondLine_ohBelow` (§34.3z³⁶⁰).
- **C1 rungs.**
  - Triangles: `noTriangleK_core`, `noTriangleK`, `noTriangleK_world` (TightPoly.lean, §34.3z³⁵⁴).
  - Depth 1, cycles over a common s of height k − 1: `noClosedCycleK`, `noCycleK_cover`, `noCycleK_world` (TightCycle.lean,
    §34.3z³⁵⁵). The general hinge `hingeK_gen` gives some s < ψ ≤ b (§34.3z³⁵⁶).
  - Payoffs, each from a conjecture to C1 in the world on a finite L: `noCycleK_world_of_meetCycle` (§34.3z³⁵⁷),
    `meetCycle_of_mcc` and `noCycleK_world_of_mcc` (§34.3z³⁵⁸), `lmcc_of_mcc` and `noCycleK_world_of_lmcc` (§34.3z³⁵⁹),
    `noCycleK_world_of_edge` from EdgeMCcK ∧ DepthBound (§34.3z³⁶⁰).
  - **Pointer form (§34.3z³⁷³, PointerCycle.lean).** φ = F t, T least φ-prefixed above the cycle lines, D = φ T ⊔ t,
    "z dominated by z′" = z ≤ φ T ⊔ z′. `closing_at` (the closing of `noClosedCycleK_upI` at ANY closed c ≤ T),
    `le_of_two_points`, `edge_le_of_nonflat` (a non-flat line puts its edge meet below D), `arrow_of_psi`, `row_pointer`
    (a non-D row with no triple is dominated by a neighbour), `hingeK_gen_w`, `cycle_pointer`, `all_dom_fwd`,
    `pointer_closing`; the assembly **`pointerForm`** (for every closed c, t ≤ c ≤ T, T ≰ c, a peak: adjacent rows not
    dominated by c dominating each other), **`twoPeaks`** (two peaks on disjoint row pairs, rows not below D) and
    **`lineGap_of_onePeak`** (overlapping peaks only ⟹ no triple-free LH cycle). Hinge form: `row_hinge`,
    **`pointerFormHinge`** (the peak is the brief's PEAK: each row has a hinge column on the line whose point is not
    below the other row), **`peak_flat`** (a PEAK line through a non-D row is flat: F t λ ≤ t) and **`twoFlatPeaks`**
    (two PEAKs on disjoint row pairs, rows not below D, both lines flat).
  - Tools: `closed_sInf`, `closed_point`, `lineStep`, `tallCap_world` (MeetCycle.lean; caps have h ≥ k + 3), `splitClose_collapse`,
    `exists_pendantK`, `line_image_le_edge`.
- **Stage versions (§34.3z³⁶²–³⁶³).**
  - `diagPre_mem_Rk`: F t t ≤ t ⟹ t ∈ R_{h t}, given NB.
  - `htUp_of_tk`: TK_j ∧ NB_j ⟹ HU_j. `meet_diagPre`; `flatLine_mem` and `exitLine_not_flat` say no exit line is flat over
    its meet.
  - **`nb_of_ohBelow`** (D2) and `nb_le_four`.
  - `noCycleK_cover_stage_ohBelow`, `noTriangleK_stage_ohBelow`, `noCycleK_cover_stage_le_four`: StageC1 at depth 1 and for
    triangles, for any height-k rows, from OHAt below k alone.
  - `ohAt_of_nbTop`: OHAt below H plus NB at ⊤ gives OHAt H.
- **Placements (§34.3z³⁶⁴–³⁶⁵, StageNB.lean).**
  - **`hu_topOut_of_tk`**: TK_{k−1}, OHAt below k and h ⊤ ≥ k + 2 give HU_{k−1} ∧ ⊤ ∉ R_{k−1}. So TopBand ⟹ StageC1.
  - **`th_of_topOut`**: ⊤ ∉ R_{j+1} ⟹ TH_j, so TopBandH ⟹ TopBand.
  - `th_zero`: TH_0 holds for k ≥ 1.
- **HUCycle.lean extras (§34.3z³⁶⁷).** `top_mem_of_flatFull` (a diagonal-prefixed s of height ≤ k − 1 with a point
  flat over it and full puts ⊤ into R_{k+1}); `hu_iff_bcol` (normal form of HU).
- **TopEntry.lean (§34.3z³⁷⁵, brief run 48).**
  - **`tight_succ_iff`**: R_{k+1} tight ⟺ (R_k of height ≤ k + 1) ∧ AH_k ∧ TK_k. Two entry clauses and one HT clause.
  - `top_mem_succ_iff_of_tk`, `top_not_mem_iff_noFull_of_tk`: under TK_j, ⊤ ∈ R_{j+1} ⟺ some full r ∈ R_j.
  - `top_mem_two_of_bridge`, `noBridge_of_top_not_mem`: a bridge puts ⊤ into R_2.
  - Placements: `topBandK_hyp_of_world`, `topBand_hyp_of_topBandK_hyp`, `topBandK_hyp_of_topBandW_hyp`,
    `topBandK_hyp_of_topStageK_hyp`, `topStageK_hyp_of_tk`, `noBridge_of_topBandK_hyp`, `c1World_of_topBandK`.
  - Payoff of MeetFlatFull: `top_mem_of_meetFlatFull` (⊤ ∈ R_{h t + 2}), `line_prefixed`, `noMeetFlatFull_world`,
    `top_mem_k_of_meetFlatFull`, **`noFlatFull_cycle_world`** (in the world no point flat over a cycle's meet is full).
- §34.3z³⁷⁷ (`BTopWlog.lean`, `BiFixed.lean`; brief run 49 plus four worker lemmas):
  - **b ⊤ = ⊤ is free on the CutMaps chain**: `cutMaps_all_of_diagFree_bTop` (induction on edge-height; if b ⊤ ≠ ⊤, Cut
    on [⊥, b ⊤] gives Cut for F, `cutMaps_of_bTop_restr`), with `restr_post_bTop`, `mem_of_cut_diagPre`,
    `backGood1At_all_of_diagFree_bTop`. With `a_bot_of_diagFree` the residue is the bi-fixed world a ⊥ = ⊥ ∧ b ⊤ = ⊤.
  - `aBot_eq_bot_of_cycle_hu2` (k = 2: HU_1 and a cycle force a ⊥ = ⊥), `aBot_height_of_cycle_hu`, `rows_above_aBot`.
  - `mem_one_iff_flat_of_aBot` (R_1 = Φ_⊥), `top_mem_two_iff_of_aBot` (⊤ ∈ R_2 ⟺ F ⊥ ⊤ = ⊥ ∨ ∃ bridge ∨ F(⊥, b ⊤) = ⊥).
  - `top_mem_succ_iff_of_bTop`, `top_mem_iff_full_of_bTop`, `top_mem_two_iff_bridge`, `topBandK2_iff_bridge`.
  - `noFull_of_top_not_mem`, `top_not_mem_of_noFull`, `topBandA_hyp_of_world`, `c1World_of_topBandA` (TopBandA rung),
    `bTop_eq_top_of_joinTop` (JoinTop ⟹ a cycle meeting ↓b ⊤ forces b ⊤ = ⊤).
  - Tools: `desc_le_bTop`, `edge_below_bTop`, `prefixed_bTop`, `row_meets_topDesc`, `prefixed_topDesc_sup`,
    `top_mem_two_of_botDescFull`, `exists_le_height_eq`, `eq_bot_of_height_zero`, `b_eq_bot_iff`, `a_eq_top_iff`.
- §34.3z³⁸⁰ (`EdgeJoin.lean`, brief run 50): `join_height_ge`, `tightJoin_hinge`, `tightJoin_le_edge`,
  `middle_le_edgeMeet`, `atomPin_contra`, `edgeJoinFull_top_iff`.
- §34.3z³⁸¹ (`HingeSide.lean`): `hinge_both` (`hingeK_gen_w` in both orientations at an edge: hinge columns in
  [λ_e, T] and in [λ_c, T], each with ⊥ < F(⊥,w) ⊔ ⊥ ≤ e), `sidePin_contra` (HU_1 forbids a pin at any high column;
  places SidePin and HingeSide under EJB).
- §34.3z³⁸² (`Hub.lean`, brief run 51): `hub_meet` (every edge target meets u = F(⊥,⊤) above ⊥; `row_meets_topDesc` at
  t = ⊥, which is the one proved fact tying every cycle row to one global point), `pin_eq_botImage` and `pin_le_hub`
  (under HT at ⊥ a pin (a, B) has F(⊥,B) = a ≤ u: HU_1 ⟺ HU_0 ∧ HT at the atoms below u), `hub_line` (k = 2
  pigeonhole: rows all meeting a height-2 u and no sub-cycle above an atom ⟹ some line above u), `traceHull_line`
  (VLine when the trace hull ⋁ (c ⊓ u) has height 2), `hub_line_hu`, `ejb_of_hubBridge2` (EJB(2) when u is a bridge
  of height 2; no stored HU_1 model has h u = 2), `prefixed_of_hub_le`, `hub_edge_hinge` (at an edge whose join
  contains u the hinge column lies in [λ_e, J] with ⊥ ≠ F(⊥,w) ≤ e).
- §34.3z³⁸³ (`HubSplit.lean`): `topBandA2_of_fullU_resLine` (FullU(2) ∧ ResLine(2) ⟹ TopBandA(2): flat u is a bridge by
  FullU, otherwise ResLine gives a bridge line; both land in R_1 by `flat_bot_mem_one`), `c1World_of_fullU_resLine`
  (C1 in the world at k = 2 from the two conjectures). §34.3z³⁸⁴: `edge_le_hubImage` (at an edge whose meet contains t of
  height k − 1 with t ≤ u and HT at t above the source line, the target lies below F(t,⊤) ≤ F(u,⊤): the hinge point of
  `row_meets_topDesc` is the target by height). It needs t only in the edge meet (t ≤ p ⊓ c), and certifies only
  targets of trace-meet edges; change edges (c ⊓ e ⊓ u = ⊥) occur (4 of 7 in `s384_resflat`). Under HU_0 every cycle
  row has a trace atom (`hub_meet`).
- §34.3z³⁸⁵ (`TraceClose.lean`, from brief run 52): `changeLine_flat`, `changeLine_flat_land` (a change edge's line is
  flat: F(⊥,λ_c) ≤ c ⊓ e ⊓ u), `bridgeLine_of_changeLine_full` (a full change line is a bridge line), `edge_le_hubDesc`
  (`edge_le_hubImage` at any F_u-prefixed bound T of the two lines), `fullU_of_rowsW_hubPrefixTop`,
  `hubPrefixTop_of_joinTop`, `fullU_of_certified` (FullU from HubPrefixTop when every row lies below W = F(u,⊤) or is
  the target of a trace-meet edge with HT at its trace atom).
- §34.3z³⁸⁸ (`HingeRegion.lean`, from brief run 53): `hingeTop F s L₀ L₁` (the least F_s-prefixed bound U of two lines),
  `hingeK_gen_U`, `hingeK_U` (the hinge with HT at s only on the region {B high, L₀ ≤ B ≤ U}: its proof applies HT at one
  column w ∈ [L₀, U]), `noClosedCycleK_region`, `noCycleK_cover_region` (the one-atom case of RegionJoinTop: no set of
  height-k rows over one s of height k − 1, each with a successor and a predecessor, with HT at s only on the hinge
  regions of its edges; no acyclicity clause), `hubHinge_region` (HT at ⊥ on the region ⟹ e ⊓ F(⊥,T) ≠ ⊥ at every
  F_⊥-prefixed T above the lines: HU_0 ⟹ HB), `jointPrefixTop_of_joinTop`, `hubPrefixTop_of_jointPrefixTop` (JoinTop ⟹
  JointPrefixTop ⟹ HubPrefixTop for atoms below u). Worker: `edge_le_hubImage_region`, `fullU_of_certified_region`
  (certification needs HT only on the in-edge's hinge region).
- §34.3z³⁹⁰ (`TwoAtom.lean`, from brief run 54): `junction_eq_sup` (a height-k point above two distinct points of height
  k − 1 is their join), `noCycleK_twoAtom_region` and `noCycleK_twoAtom_region_land` (no cycle whose every edge meet lies
  above s₁ or s₂, with HT at s₁, s₂ only on the hinge regions, no world: RegionJoinTop(2) for change-free sets with ≤ 2
  edge atoms, without HU_0), `runCover_region` (P ≤ F(s,P) ⊔ c₀ ⊔ λ_{c_m} on a run), `certCover_region` (junction
  identity P_x ≤ F(x,P_x) ⊔ x ⊔ D), helpers `per_mul`, `per_mod`.
- §34.3z⁴⁰⁷ (`ColumnBJ.lean`, brief run 61): `le_bJ_iff`, `bJ_ne_of_not_prefixed`, `le_bJ_of_joinPost`,
  `edge_meets_p_of_prefixed`, `closed_of_periodic`, `exists_closed_subcycle`, `joinBridge_of_bJ_flatCross`,
  `flatCross_of_joinPost_flat`.
- §34.3z⁴¹⁰ (`DarkCycle.lean`, brief run 62; uses `hingeTop_spec`, `hingeTop_le` of `QDom.lean`): `hingeOut_iff_top`
  (the hinge outputs at every F_t-prefixed T ≥ λ_p ⊔ λ_c ⟺ the one output at T = hingeTop), `jout_of_low`, `le_of_jout`,
  `prefixed_of_le_below`, `p_le_of_prefixed`, `noClosedCycle_of_hingeOut` (hinge outputs exclude a closed sub-cycle over
  one atom: OAF), `rows_le_of_jout_closed` and `lines_le_of_jout_closed` (the dark-cycle collapse: closed finite S, meet
  atoms on edges, JOut, hub, ≤ 2 atoms per row, OAF ⟹ every line below every column-J prefixed x).
- §34.3z⁴¹¹ (`DarkGlue.lean`): `exists_atom_le_of_ne_bot`; `lines_le_of_hingeOut_closed` (closed finite S of height-2
  rows with lines of height ≤ 3, HU_0, the hinge outputs at hingeTop, a meet atom on every edge, ≤ 2 atoms below each row,
  HingeAllLow, HingePJ ⟹ every line below every column-J prefixed x); `le_bJ_of_hingeOut_closed` (J the join of the lines
  ⟹ J ≤ b(J)); `top_le_bTop_of_hingeOut_closed` (**the J = ⊤ branch of HingeOut-BJ_closed(2), with no HingeAllLow or
  HingePJ**). The two distributive facts (meet atom on every edge, ≤ 2 atoms per row) are hypotheses; both hold in a
  distributive lattice (by hand, §34.3z⁴¹⁰) and on all four corpora (checked). With `hingeK_U` the J = ⊤ branches of
  EdgeBJ_closed(2) and BJ_closed(2) follow under the same two hypotheses.
  (`le_bJ_of_hingeOut_closed` stays proved but its hypotheses HingeAllLow, HingePJ are refuted, §34.3z⁴¹².)
- §34.3z⁴¹² (`FSharp.lean`, brief run 63): `fsharp` (the greatest monotone map through given values) and
  `fsharp_reduction` (with the row descents as data: same descents, lines, edges, items, J; above F; carries HU_0 and HO);
  `anti_of_height`; `hingeTop_le_of_cross`, `botJ_le_of_cross` (+ descent forms); `phub_of_rowFloor`, `rowFloor_of_le`,
  `le_bJ_of_jout_phub` (HingeJOut ∧ PHub ∧ OAF ∧ closed ⟹ J ≤ b(J), the two distributive facts as hypotheses),
  `le_bJ_of_jout_rowFloor`.
- §34.3z⁴¹³ (`FSharp.lean`): `rowFloor_of_edgeFloor`, `le_bJ_of_jout_edgeFloor` (HingeJOut ∧ EdgeFloor ∧ OAF ⟹ J ≤ b(J)).

### 2b. Open [O]

| statement | status / evidence | § |
|---|---|---|
| **ResGood(k), k ≥ 2** (= CellProduction) | the target. Holds with power in two encodings (resgood.py one-hot, rg2.py order) at k = 2, 3, 4; mutants RGo, CKb fail on every lattice | §34.3z³⁴⁴, ³⁵¹ |
| C2 SinkCert | two encodings with power (brief pc8, ex2); "some source good" fails | §34.3z³⁵³ |
| SinkCell | must stay a disjunction: SKr (no sink rises) and SKf (no sink is fed) are each SAT on 24/24 lattices (ex4, one encoding) | §34.3z³⁵⁵ |
| C1 in the world | k = 2: two encodings. k = 3: #11 full world unsat (ex5), #18 full world hit the time cap. Implied on both by StageC1(3). **k = 2 on gl_U7_R3_s4 (72), §34.3z⁴¹⁵:** direct search ej401 HU1+T3_3 (R_3 tight) NCCr stopped unfinished at ~5.9 h, owed; mutant (tightness dropped) = the s415 HU_1 cycle models (R_3 = L). **§34.3z⁴¹⁶ (ej416, slices by least row of S):** least row ≥ 15 unsat (2968 s); least rows 12–14 stopped at 7.9 h; rows 6–11 not run **§34.3z⁴¹⁷: k = 2 decided on every generic distributive lattice 72–96 in two encodings** (brief bk417 and worker enc417, exact stages): gl_U7_R3_s4 (72) unsat 51.8 s / 153.6 s, gl_U8_R3_s2 (84) 1444 s / 2989 s, gl_U8_R5_s6 (92) 1361 s / 4098 s, gl_U7_R8_s8 (96) 1453 s / 5592 s; mutant HU_1 alone has replayed cycle models on all four and on 128. **128: holds on both by implication (§34.3z⁴²⁵ audit): CycleGfpStage(2) is decided on gl_U8_R6_s7 (§34.3z⁴²⁰) and on gl_U7_R5_s5 (via HJ2, symmetry cubes, two encodings), and `c1World_of_cycleGfpStage` is per F.** So k = 2 holds on every generic lattice in the corpus. Equivalent to StageTight(2) (`c1World_iff_stageTight_two`). | §34.3z³⁵³, ³⁶¹, ⁴¹⁵, ⁴¹⁶ |
| **CycleGfpStage(2)** (brief run 66, §34.3z⁴²⁰): under HU_1 every simple directed cycle C of rows has some y ∈ R_2 with J_C ≤ a(y) (J_C = join of its lines) (⟹ C1 (world): `c1World_of_cycleGfpStage`) | two encodings (enc420 / bk420) at 72 (54 s / 41 s), 84 (788 s / 506 s), 92 (837 s / 411 s), 96 (1004 s / 733 s), **128 gl_U8_R6_s7 (2330 s / 2511 s)**; mutant (y ∈ R_1) fails at 72, 96, 128 (`s420_atomjoinstage_hu1_k2_U7R8`, `s420_cyclegfpflat_hu1_k2_U8R6`) and on gl_U7_R5_s5, holds at 84 and 92 (silent there) | §34.3z⁴²⁰ |
| **HingeCoverStage-X(2) = HJ2** (brief run 67, §34.3z⁴²³): under HU_1 every simple cycle C has y ∈ R_2 with y ≤ F(y, J_C ⊔ y) and J_C ≤ y ⊔ ⋁{b1 : b0 → b1 an edge of the full row graph, atom b0 ⊓ b1 ≤ y, λ_b0 ⊔ λ_b1 ≤ J_C ⊔ y} (⟹ CGS: `cgs_of_hingeCoverX`; ⟹ C1 (world): `c1World_of_hingeCoverX_land`, HingeCover.lean, no closure hypothesis: lines are landings, `landing_closed` §34.3z⁴²⁴). Not true at every CGS witness: the diagonal fails at one at 72, the cover at one on gen28 (`s424_hxd_*`, `s424_hxc_*`); CGS ⟹ HJ2 open | two encodings (enc423 / bk423) at 72 (36.8 s / 45.1 s), 96 (1110 s / 515 s), 128 gl_U8_R6_s7 (2744 s / 2764 s); **gl_U7_R5_s5 decided (holds), §34.3z⁴²⁵: S_7 × rotation cubes A5/A9/A20/A24/B′, bk425 and enc425w (worker units) UNSAT in every cube (178.8–817.0 s); HJF mutant SAT per cube.** Mutant (flat y) fails at 72 and 96 by search in both encodings, at 128 on banked models (vrf423w). Brief: unsat at 84, 92 (silent) | §34.3z⁴²³ |
| **CycleAtomGfp** (proved, §34.3z⁴²⁰): under HU_1 and the line-closure hypothesis (automatic: lines are landings, `hcl_of_landing` / `landing_closed` from `land_capture_row`, §34.3z⁴²⁴), every simple cycle has J_C ≤ a(s_C), s_C = join of its edge atoms (distributive with non-constant atoms; `hstart` in general) | `cycleAtom_gfp`, `cycleAtom_gfp_dom`, `cycleAtom_gfp_dist` (CycleAtom.lean) | §34.3z⁴²⁰ |
| **EdgeAtomFlat** (proved, §34.3z⁴²¹, no world): every edge atom c_i ⊓ c_{i+1} of a cycle of rows is in R_1 (rows on two F(⊥,·)-closed lines are closed; F(⊥, λ_c) ≤ edge atom) | `edgeAtom_mem_one` (CycleAtom.lean) | §34.3z⁴²¹ |
| **SomeRowFlat** (proved, §34.3z⁴²¹): under HU_1 every periodic cycle of rows has a row in R_1; without the world, every row whose two edge atoms differ has F(⊥, c) = ⊥ | `someRow_mem_one`, `row_mem_one_of_atoms_ne` (CycleAtom.lean) | §34.3z⁴²¹ |
| **CycleGfpARoute(2)** (CGA, §34.3z⁴²⁰–⁴²¹): under HU_1 every simple cycle has a flat z with J_C ≤ a(a(z)) (or a flat y with J_C ≤ a(y)) (⟹ CGS) | two encodings (enc421 / bk421) at 72 (45 s / 50 s), 96 (1004 s / 798 s) and 128 gl_U8_R6_s7 (2038 s / 3242 s); mutant (flat y only) fails at 72, 96, 128 | §34.3z⁴²¹ |
| LineGfpRow(2) (§34.3z⁴²²; **anatomy, not a proof target**: no lemma consumes its extra conjunct, §34.3z⁴²³ audit): some CGA witness z (flat, J_C ≤ a(z) or a(a(z))) has λ_c ≤ a(z) for a flat row c of C (⟹ FlatRowGfp ⟹ RowGfp ⟹ CGA) | two encodings (enc422b / bk422b) at 72 (45 s / 63 s) and 96 (788 s / 734 s); and 128 (2248 s / 2875 s); mutant (a(z) above every row) fails at 72, 96, 128 | §34.3z⁴²² |
| FlatRowGfp(2) / RowGfp(2) (§34.3z⁴²²; anatomy, as LineGfpRow): the same with c ≤ a(z) for a flat row c / any row c | FlatRowGfp: two encodings at 72, 96 (729 s / 563 s), 128 (2312 s / 2825 s); RowGfp: two at 72, worker's at 96 | §34.3z⁴²² |
| **FlatGfp(2)** (lead of brief run 65, §34.3z⁴¹⁷): HU_1 ∧ AH_1 (every x ∈ R_1 has h(a x) ≤ 3) ⟹ no cycle set. Contrapositive: under HU_1 (a ⊥ = ⊥, R_1 = flat set) every cycle set forces a flat y with a high post-fixed point (⟹ C1 (world): `c1World_two_of_flatGfp`; ⟸ ARoute(2): `noCycle_of_aRoute_ah`) | two encodings with power: gen28 (bk417 0.4 s, enc417 0.7 s); 72 (44.7 s / 62.4 s); 84 (1009 s / 657 s); 92 (753 s / 1438 s); 96 (1353 s / 2014 s); also bk417 on 48, 53. Mutants: HU_1 alone (cycle models on all), AH_1 alone SAT at 72, bk417's anchored relatives (FlatGfpJ, FlatCap, FlatCap-join, FlatBelow) SAT at 72–96. Open step: produce the flat witness without placing it relative to the cycle (every anchored form refuted, §2c). 128: not decided | §34.3z⁴¹⁷ |
| **TraceFlatGfp(2)** (§34.3z⁴¹⁸): HU_1 ∧ AH_1 at the flat points above a trace atom (an atom below a row of S) ⟹ no cycle; the flat witness can be taken above a trace atom (⟹ FlatGfp, weaker hypothesis) | two encodings with power: 72 (enc418 68 s, bk418 61 s), 84 (1408 s / 700 s), 92 (1093 s / 499 s), 96 (3055 s / 1029 s); mutant (AH_1 only above no trace atom) SAT on gen28, 72, 84, 92, 96 (`s418_flatgfpna_hu1_k2_U7R3`) | §34.3z⁴¹⁸ |
| D2 HingeTopRoute(2) — **= ARoute(2) restated** (`hingeTop_le_a_iff`, §34.3z⁴²⁰; the D2/HT2 runs are ARoute(2) runs) (brief run 65, tested §34.3z⁴¹⁸): some internal edge p → c has hingeTop F ⊥ λ_p λ_c (least F(⊥,·)-prefixed point ≥ λ_p ⊔ λ_c) in R_1 ∪ ↓a(R_1) (⟹ ARoute ⟹ FlatGfp: `noCycle_of_hingeTopRoute_ah`) | two encodings at 72 (enc418 106 s, bk418 73 s), 84 (2197 s / 945 s), 92 (1981 s / 849 s), 96 (3085 s / 1718 s). Power at 72 and 96: the every-edge form is SAT at 72 and 96 (`s418_d2all_hu1_k2_U7R8`) but unsat at 84 and 92 | §34.3z⁴¹⁸ |
| D2MST′(2) (§34.3z⁴¹⁹, renamed §34.3z⁴²⁰): under HU_1 some internal edge p → c has a flat y ≥ m = p ⊓ c with y ⊔ j ≤ a(y). **This is what the §34.3z⁴¹⁹ "D2MST" columns tested** (they quantify over every F(m,·)-prefixed z ≥ j, and a(y) is one); the stated D2MST (y ≤ T_m) has no exact run | two encodings (enc419b / bk419b): 72 (35 s / 37 s), 84 (1053 s / 851 s), 92 (1477 s / 1013 s), 96 (2948 s / 1352 s); every-edge mutant fails at 72 and 96 on stored models | §34.3z⁴¹⁹, ⁴²⁰ |
| D2MS(2) (= D2M, `hingeTop_le_a_iff`): some flat y ≥ m with j ≤ a(y); D2T, D2S (weaker, §34.3z⁴¹⁹) | D2MS two encodings 72–96 (96: 3438 s / 2778 s); D2T, D2M, D2S two encodings at 72 | §34.3z⁴¹⁹ |
| **EdgeJoinStage_2(2)** (lead of brief run 58, §34.3z⁴⁰¹): under HU_1 every nonempty successor-closed set S of height-2 rows (q < λ_q, any stage) has an internal edge c → e with λ_c ⊔ λ_e ∈ R_2 (⟹ C1 (world): `c1World_of_edgeJoinStage_k`; ⟹ "HU_1 ∧ EH_2 ⟹ no cycle": `entryC1_of_edgeJoinStage`) | two encodings with power: gen28 (cc8b HU_1 100 s, ej401 26–36 s, also under HU_0 and without HT), gl_U8_R4_s3 (cc8b 3699 s, ej401 1771 s) and closure 7 14 10 20 #18 (cc8b 8279 s, ej401 4770 s); one encoding on gl_U8_R2_s1 (cc8b 7476 s; ej401 run killed, owed); mutant JE1 fails on all four in both encodings (ej401 with F fixed). HT-free and HU_0 forms refuted (`s401_ejs2_noworld_k2_U8R4`, `s401_ejs2_hu0_k2_U8R4`). Open step LineRoute(2) **§34.3z⁴¹⁵, gl_U7_R3_s4 (72, the lattice where every column rung fails):** brief enc415 one-hot unsat (D1, 8797.3 s, assumes a(⊥) = ⊥; HU_0 mutant SAT 87.9 s); worker ej401 order (no a(⊥) = ⊥): HU_0 mutant SAT 341 s (`verdict415/m_ej401_JE2_HU0mut_U7R3.json`, replayed by vrf405), HU_1 run stopped unfinished at ~5.9 h, owed. Every internal edge join lies in R_2 in all nine s415 models (samples) **§34.3z⁴¹⁷: 72 decided in two more encodings** (bk417 unsat 179.4 s, enc417 96.3 s); 84 enc417 unsat 1713 s (one encoding). | §34.3z⁴⁰¹, ⁴¹⁵ |
| **ARoute(2)** (worker, §34.3z⁴⁰¹): under HU_1 every cycle set S has an internal edge whose join lies in ↓(R_1 ∪ a(R_1)) (⟹ EdgeJoinStage_2 by `mem_succ_of_a`) | two encodings: gen28 (ej401b 57 s, cc8c 148 s), gl_U8_R4_s3 (ej401b 2117 s, cc8c ~5600 s); #18 order unsat 8993 s; no-world sibling SAT on all three. Replaces LineRoute(2), refuted (`s401_lineroute_hu1to2_k2_gen28`). **§34.3z⁴¹⁶: at 72 (ej416 JA2, three least-row slices) stopped unfinished at ~5.6 h; holds at every edge of `s416_lineroute_hu1_k2_U7R3` (trivially, ⊤ ∈ R_2)** **§34.3z⁴¹⁷: 72 decided in two encodings** (bk417 unsat 116.2 s, enc417 88.7 s); 84 enc417 unsat 2104 s, one encoding); the for-every-edge form is refuted (§2c). | §34.3z⁴⁰¹–⁴⁰², ⁴¹⁶ |
| HubRoute(2) ⟸ **LineHub(2)** ⟸ **JoinPost(2)** (§34.3z⁴⁰²): some internal join ≤ a(u) ⟸ every line λ_c ≤ a(u) ⟸ J ≤ F(u, J), u = F(⊥,⊤), J = ⋁_{c∈S} λ_c | HubRoute: gen28 two enc, U8R4 one-hot; LineHub: gen28 two enc, U8R4 order 2566 s; JoinPost: gen28, U8R4 order 2172 s. HU_0 siblings SAT on gen28 **§34.3z⁴¹⁵: JoinPost(2) refuted at 72 under HU_1 (`s415_jbridge_hu1_closed_k2_U7R3`); LineHub, HubRoute and ARoute hold in the eight 72-element s415 models (samples only)** | §34.3z⁴⁰², ⁴¹⁵ |
| *pointless since §34.3z⁴¹⁵ (its only payoff, J ≤ b(J), is false at 72; it holds in both s415 BJ counterexamples)* **RowFloor(2)** (lead of brief run 63, §34.3z⁴¹²): S closed, J ≠ ⊤, HU_0 ∧ HO ⟹ for every row c of S some y ≤ J with h(y) ≥ 4 has every atom a with a ≤ F(t,y) for all atoms t below c. With HU_0 it gives **PHub** (every row of S has an atom below F(⊥,J), `phub_of_rowFloor`), which is all the payoff needs; RowFloor transfers down from F♯ (`rowFloor_of_le`, `fsharp_reduction`), so it is a statement about row descents. HingeJOut ∧ RowFloor ∧ OAF ⟹ J ≤ b(J) (`le_bJ_of_jout_rowFloor`, distributive facts as hypotheses) | two encodings with power: brief desc412 (descents) and my ej412 ZQr (order, full F): gl_U8_R4_s3 64 s / 2155 s, gl_U8_R2_s1 190 s / 6146 s, sm_U7_R2_s13 181 s / 5896 s; mutants: S open SAT exact on 53 and 56 (source rows), HOtop closed model `brief410/runs/r4/m_lowmut` fails it on 48 (ZQrt SAT with F fixed); gen28 silent | §34.3z⁴¹² |
| *pointless since §34.3z⁴¹⁵ (its only payoff, J ≤ b(J), is false at 72; it holds in both s415 BJ counterexamples)* **EdgeFloor(2)** and **AdjFloor(2)** (§34.3z⁴¹³): same world; every row c of S has a floor witness of the form y = λ_a ⊔ λ_b for an edge a → b of S (EdgeFloor), and one may take c ∈ {a, b}, b → c or c → a (AdjFloor ⟹ EdgeFloor ⟹ RowFloor, `rowFloor_of_edgeFloor`; payoff `le_bJ_of_jout_edgeFloor`). PredFloor (in-edge joins only), OwnFloor (own descent) and incident edges only are refuted by the banked s412_alllow (rows 9, 14) | both hold with power in two encodings on 48 / 53 / 56: EdgeFloor ej413 ZQf 3608 / 8429 / 7541 s, desc413 NEF 77 / 567 / 348 s; AdjFloor ej413a ZQa 3294 / 5998 / 7186 s, desc413b NAF 81 / 460 / 369 s; mutants: S open SAT exact in both encodings on 53, 56; outputs only at T = ⊤ SAT on 53, 56 (s413_rowfloor_hotop: one HO failure, OAF holds) and on 48 (m_lowmut) | §34.3z⁴¹³ |
| *pointless since §34.3z⁴¹⁵ (its only payoff, J ≤ b(J), is false at 72; it holds in both s415 BJ counterexamples)* AdjFloor(2) and EdgeFloor(2) are **not local** (§34.3z⁴¹⁴): every form with the outputs only at items adjacent to the failing row c, over atoms ≤ c, incident to c, or the complements of these, with or without OAF, and OAF alone, is refuted on 56 and 53 (48 separates none of the OAF forms) | descent encoding desc414/desc414b exact; every model replayed by vrf414 and vrf412; s414_adjfloor_honb (one missing output two steps from c, OAF holds), s414_edgefloor_oaf_hoco, s414_edgefloor_oaf | §34.3z⁴¹⁴ |
| *pointless since §34.3z⁴¹⁵ (its only payoff, J ≤ b(J), is false at 72; it holds in both s415 BJ counterexamples)* **JOutClosed-BJ(2)** (programme 3 of brief run 62, §34.3z⁴¹⁰): HU_0 ∧ JOut ∧ S closed ⟹ J ≤ b(J) (no OAF, no two-atom or hub hypothesis; with HingeJOut ⟹ HingeOut-BJ_closed in every lattice) | two encodings with power on gen28 and gl_U8_R4_s3 (ej410 ZQc 2680 s / enc410 330.7 s); gl_U8_R2_s1 enc410 unsat 2186 s (ej410 run owed); mutant (S not closed, JOut-BJ) SAT in both encodings on all three; closed-JOut world has models on all three | §34.3z⁴¹⁰ |
| *J = ⊤ branch only; its J ≠ ⊤ partners (JFlat≠⊤, JBridge, ChainCross_2) are refuted at 72 (§34.3z⁴¹⁵)* ~~**TopJoin(2)**~~ **REFUTED by the bank (§34.3z⁴³¹: s423_ajd_hu1_k2_U7R3, s423_goa / hc2 / hca / hja_hu1_k2_U7R5, s425_hj2a_hu1_k2_U7R5 (and _b), s428_auat_hu1_k2_U7R3: HU_1, a single cycle, J_C = ⊤, ⊤ ∉ R_2; banked §⁴²³–⁴²⁸ and missed)** (§34.3z⁴⁰⁵): HU_1 ∧ a cycle set with J = ⊤ ⟹ ⊤ ∈ R_2 (⟹ UStage2⊤: `uStage_of_top_mem`; with JFlat≠⊤ ⟹ PStage2: `pStage2_of_topJoin`). The J = ⊤ restriction of TopBandK, untouched by §⁴⁰¹ (every refutation there has J ≠ ⊤) | gl_U8_R4_s3_downJ (36 el.): two encodings with power (cc405 171 s, ej405 60 s; mutant J = ⊤ ∧ u ≠ ⊥ SAT in both); gl_U8_R2_s1_down48 (48 el., H 6): two encodings with power (ej405 2336 s, cc405 1687 s), §34.3z⁴⁰⁶; #18: TopBandK's two encodings (every #18 cycle set has J = ⊤); #14 one encoding | §34.3z⁴⁰⁵ |
| *J = ⊤ branch only; its J ≠ ⊤ partners (JFlat≠⊤, JBridge, ChainCross_2) are refuted at 72 (§34.3z⁴¹⁵)* **UStage2⊤(2)** (§34.3z⁴⁰⁴): HU_1 ∧ a cycle set S with J = ⋁ λ_c = ⊤ ⟹ u = F(⊥,⊤) ∈ R_2 (UStage2 restricted to J = ⊤; with JFlat≠⊤ ⟹ p ∈ R_2: `pStage2_of_split`; with JoinPost0 ⟹ ChainCross_2: `chainCross_of_split`; implied by TopJoin). Unrestricted UStage2 is refuted (§2c) | §34.3z⁴³¹: ROOM on 72 and 128 (the eight TopJoin-refuting bank models have u ∈ R_2 and ⊤ ∉ R_2); holds as its weaker-world form HubStage_d in two worker encodings (enc431w / bk431w) and the brief's two at 72, 96, 2⁷ (all five cubes), with power; ⟹ C1 (world) on J_C = ⊤ [P `c1World_of_uStage2top`, UF discharged inside]. Stale (§34.3z⁴⁰⁵): [stale since §34.3z⁴³¹: the bank gives room on 72 and 128] formerly: NO ROOM ON ANY CORPUS: the #18/#14 U2 runs are true for free (⊤ ∈ R_2 there), and no J = ⊤ model with ⊤ ∉ R_2 exists on gl_U6_R1_s2, gl_U6_R2_s2, gl_U8_R4_s3_downJ; gen28 and gl_U8_R4_s3 have no J = ⊤ cycle set | §34.3z⁴⁰³–⁴⁰⁴ |
| **EntryC1(2)**: R_2 of height ≤ 3 (EH_2) ⟹ no cycle; no HT (⟹ StageTight(2) ⟹ C1 (world): `c1World_of_entryC1`) | gen28: cc8b unsat 100 s, ej401 unsat 28 s; gl_U8_R4_s3: cc8b unsat 3186 s, ej401 unsat 1778 s; hypothesis models on both; mutant EH_1 fails on both in both encodings (U8R4 via s401_topbandw); **gl_U7_R3_s4 (72), §34.3z⁴¹⁵:** ej401 NCCr under T2_3 stopped unfinished at ~5.9 h, owed (the s415 models have R_2 of height 6–7 and do not test it) **§34.3z⁴¹⁷: 72 decided in two encodings** (bk417 unsat 35.3 s, enc417 107.8 s; mutant TK_2 SAT). | §34.3z⁴⁰¹, ⁴¹⁵ |
| **AHC1(2)**: TK_2 ∧ AH_2 ⟹ no cycle (⟹ StageTight(2): `c1World_of_ahc1`; ⟸ TopBandW(2): `topBandW_hyp_of_ahc1`) | gen28: cc8b unsat 93 s, ej401 unsat 33 s; gl_U8_R4_s3: cc8b unsat 3279 s, ej401 unsat 2107 s; mutant TK_2 alone (StageC1⁺) SAT on both in both encodings; **gl_U7_R3_s4 (72), §34.3z⁴¹⁵:** ej401 NCCr under TK2+AH2 stopped unfinished at ~5.9 h, owed **§34.3z⁴¹⁷: 72 decided in two encodings** (bk417 unsat 89.8 s, enc417 136.3 s; mutant TK_2 SAT). | §34.3z⁴⁰¹, ⁴¹⁵ |
| StageTight(2): R_3 tight ⟹ no cycle (the three clauses of `tight_succ_iff`) | gen28: cc8b RT3 unsat, ej401 T3_3 unsat (and full world W unsat); mutant StageC1⁺ SAT **Pointless since §34.3z⁴¹⁷: at k = 2 it is C1 (world) restated** (`c1World_iff_stageTight_two`: R_3 tight gives HU_1). | §34.3z⁴⁰¹ |
| ~~**TopBandK(k)**: HU_{k−1} ∧ ⊤ ∉ R_k exclude cycles~~ **REFUTED at k = 2 at J ≠ ⊤, §⁴⁰¹** (its J = ⊤ restriction is open as TopJoin(2), §2b) (gen28: `s401_topbandk_k2_gen28` (HU_1, TK_1, ⊤ ∉ R_2, a 6-cycle); bi-fixed too; the corpus lattices #18/#14/72-small had no room) | k = 2, closure 7 14 10 20 #18: two encodings with power (ej375 unsat 5162 s, cc8 unsat 4718 s; mutant TopBand(2) SAT in both). Push: closure 7 18 10 20 #14 (w 21): mutant SAT 955 s, TopBandK(2) unsat 7542 s (ej375, one encoding) | §34.3z³⁷⁵ |
| ~~**TopBandA(k)**: HU_{k−1} ∧ no full row in R_{k−1} exclude cycles (⟹ TopBandK; ⟺ under b ⊤ = ⊤)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_stagec1p_bifixed_k2_gen28`: HU_1, no full row in R_1, a 6-cycle; the corpus lattices #18/#14/72-small had no room) | k = 2 on #18: follows from TopBandK(2) and DualAB(2), each in two encodings on #18 (with a cycle, b ⊤ = ⊤, so no full row in R_1 gives ⊤ ∉ R_2) | §34.3z³⁷⁷ |
| ~~**DualAB(k)**: HU_{k−1} and a cycle force b ⊤ = ⊤ (not needed on the main line: b ⊤ = ⊤ is free)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_dualab_hu1_k2_gen28`: HU_1, a 6-cycle, b ⊤ = 26 ≠ ⊤; the corpus lattices #18/#14/72-small had no room) | two encodings with power: #18 k = 2 (ej377 unsat 5380 s, cc13 unsat 4932 s), #11 k = 3 (ej377 384 s, cc13 3239 s); #14 w 21 k = 2 (ej377 6699 s; cc13 unsat 6354 s); mutant BCN (every coatom has b w = ⊤) SAT in both encodings everywhere | §34.3z³⁷⁷ |
| ~~**EdgeJoinBridge(2)**: under HU_1 every cycle has an edge c → e with a bridge below λ_c ⊔ λ_e (⟹ BridgeAny(2) ⟹ TopBandK(2))~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_stagec1p_bifixed_k2_gen28`: HU_1, a 6-cycle, no bridge at all; the corpus lattices #18/#14/72-small had no room) | #18: cc17 unsat 4319 s, ej377e unsat 3924 s; mutant (single line) SAT 2225 s / 2216 s, checked by vrf378. Ablation: SAT under HU_0 with no cycle above an atom (`s378_edgejoinbridge_hu0_k2_c7_18`). #14 (width 21): cc17 unsat 8591 s, ej377e unsat 10771 s, mutant EJL SAT 8427 s (`s379_edgejoinline_hu1_k2_c718_14`; on #14 the mutant was run in cc17 only) §34.3z³⁷⁹. Holds in all three brief run 50 models; no strengthening survives (§34.3z³⁸⁰). closure 7 22 11 20 #18 (w 23): cc17 unsat 9896 s, ej377e unsat 12356 s, but the line mutant EJL is unsat too (6366 s): silent there (§34.3z³⁸¹); in fact vacuous: no HU_1 cycle exists on that lattice (cc382w CY unsat 6319 s, §34.3z³⁸², one encoding) | §34.3z³⁷⁸ |
| ~~**UJB(2)**: under HU_1 every cycle has an edge c → e with u = F(⊥,⊤) ≤ J = λ_c ⊔ λ_e and a bridge below J (⟹ EJB(2), trivially; = UJoin ∧ HEB on the selected edges)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_stagec1p_bifixed_k2_gen28` (no bridge); the corpus lattices #18/#14/72-small had no room) | #18: cc382 UJB unsat 5786 s (brief run 51), ej382 NCCo unsat 7214 s; mutant HubBridge SAT in both (`s382_hubbridge_hu1_k2_c7_18`). #14 (w 21): cc382 unsat 7241 s, ej382 unsat 10 538 s; mutant ULine-bridge fails on every stored #14 HU_1 model (no row has u ≤ λ_c). Two encodings with power on both | §34.3z³⁸² |
| ~~**FullU(2)**: under HU_1 a cycle forces F(u,⊤) = ⊤, u = F(⊥,⊤) (column-⊤ ascent ⊥ → u → ⊤; with u flat, u is then a bridge, so BridgeAny(2) holds when row ⊥'s descent has length 2)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_stagec1p_bifixed_k2_gen28`: HU_1 (so HT at every atom), a cycle, F(u,⊤) = 26 ≠ ⊤; the corpus lattices #18/#14/72-small had no room) | #18: ej382f NCCg unsat 5162 s, cc382w UFL unsat 6410 s; mutants: HU_0 alone SAT (48 s, cycle above an atom), the relaxed world fails it on stored #18 models (`s378_edgejoinbridge_hu0_k2_c7_18`, `s380_atompin_hu0_k2_c7_18`). #14 (w 21): cc382w UFL unsat 6654 s, ej382f NCCg unsat 9460 s; the relaxed world fails it on the stored #14 model `s380_intervalpin_hu0_k2_c718_14`. Two encodings with power on #18 and #14. **Ablation (§34.3z³⁸³, TraceFullU)**: HT is needed only at the trace atoms (atoms t ≤ u below a row of the cycle set): no cycle above an atom ∧ HU_0 ∧ HT-up at the trace atoms ⟹ F(u,⊤) = ⊤; ej383 NCCT unsat #18 4196 s, #14 9154 s; cc383c UFT unsat #18 6334 s, #14 7359 s; mutant (trace HT dropped) fails on both lattices (stored relaxed models). Its relaxed companion FullEJB is refuted (`s382_fullejb_hu0_k2_c7_18`) | §34.3z³⁸² |
| *(pointless, §⁴⁰¹: its only payoff (FullU ∧ ResLine ⟹ TopBandA) has FullU and TopBandA refuted)* **ResLine(2)**: under HU_1, a cycle with u = F(⊥,⊤) not flat (F(⊥,u) ≠ ⊥) has a row whose line is a bridge (with FullU ⟹ TopBandA(2): `topBandA2_of_fullU_resLine`) | #18: cc383d RLB unsat 5966 s, ej383c NCCL unsat 9426 s. #14: cc383d RLB unsat 7829 s, ej383c NCCL stopped unfinished at ~5.4 h (owed). Mutants: "u not flat" dropped fails on #18 (`s376_linebridge_k2_c7_18`) and #14 (`s379_edgejoinline_hu1_k2_c718_14`); HT at the atoms dropped fails on #18 (`s382_fullejb_hu0_k2_c7_18`) and #14 (cc383e RLBc SAT 3187 s, `s383_resline_hu0_k2_c718_14`). **Ablation (TraceResLine)**: HT only at the trace atoms suffices: #18 cc383f RLT unsat 6126 s, ej384 NCCR unsat 6905 s; #14 cc383f RLT unsat 9128 s (one encoding there); mutants s382_fullejb (#18) and s383_resline (#14) fail trace HT. Two encodings with power on #18. | §34.3z³⁸³ |
| *(pointless, §⁴⁰¹: feeds only UJB, refuted)* **TraceFull(2)**: under HU_1 the traces c ⊓ u of every cycle span u (with it UJoin = VJoin under HU_1) | #18: ej382f NCCf unsat 5636 s, cc383 TRF unsat 3307 s; mutant HU_0 SAT in both. #14: cc383 TRF unsat 6298 s, mutant HU_0 SAT 478 s (one encoding) | §34.3z³⁸²–³⁸³ |
| ~~**SidePin(2)**: under HU_0 with no cycle above an atom, every all-bare cycle (no bridge below any edge join) has an edge c → e, an atom a and a column B with a ≤ B, h B ≥ k+2, B ≤ J = λ_c ⊔ λ_e, λ_c ≤ B or λ_e ≤ B, and F(a,B) ≤ a (⟹ EJB: `sidePin_contra`)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_stagec1p_bifixed_k2_gen28`: HU_0 ∧ no cycle above an atom ∧ an all-bare cycle (no bridge), and HU_1 forbids every atom pin; the corpus lattices #18/#14/72-small had no room) | closure 7 22 11 20 #18 (w 23): cc22 IPU unsat 4927 s, ej381u NCCu unsat 12743 s, mutant TargetPin SAT (`s381_targetpin_hu0_k2_c722_18`). #18 and #14: implied by TargetPin unsat there, two encodings each (§34.3z³⁸⁰); mutants AtomPin SAT #18, IntervalPin SAT #14. Uses "no cycle above an atom" (SAT without it: `s381_targetpin_cc_hu0_k2_c7_18` has no side pin) | §34.3z³⁸¹ |
| ~~**HingeSide(2)**: the SidePin pin at a hinge column of either orientation of `hinge_both`: w ≤ J, h w ≥ k+2, λ_c ≤ w or λ_e ≤ w, a = F(⊥,w) an atom ≤ λ_c ⊓ λ_e, F(a,w) ≤ a (⟹ SidePin)~~ **REFUTED at k = 2, §⁴⁰¹** (as SidePin (`s401_stagec1p_bifixed_k2_gen28`); the corpus lattices #18/#14/72-small had no room) | cc25 IHS unsat #18 4225 s, #14 4637 s, closure 7 22 11 20 #18 5417 s; ej381s NCCs unsat #18 5566 s, closure 7 22 11 20 #18 9564 s, #14 7915 s; closure 7 26 10 20 #19 (w 23): cc25 unsat 4336 s, all-bare cycles there (EXB SAT 3859 s), but silent: the one-sided mutants HingePin (4308 s) and IntervalPin (4382 s) hold there too; mutants: one orientation (HingePin) SAT on closure 7 22 11 20 #18, pin at J SAT on #18 (`s380_atompin`), λ_c-orientation alone SAT on #14 (`s380_intervalpin`). Correction §34.3z³⁸² (brief run 51): the #18 and #14 mutants are refuted relatives, not strengthenings (neither forces F(⊥,B) ≤ e), so HingeSide has power only on closure 7 22 11 20 #18; its clause a = F(⊥,w) is automatic (`pin_eq_botImage`) | §34.3z³⁸¹ |
| ~~**TraceJoinTop(2)**: relaxed world ∧ HT-up at the trace atoms ∧ a cycle set S ⟹ the lines of S join to ⊤ (⟹ JoinTop(2) and HubPrefixTop(2); with ChangeRowW(2) ⟹ TraceFullU(2): `fullU_of_certified`)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_stagec1p_bifixed_k2_gen28`: HU_1 gives trace HT, J = 26 ≠ ⊤; the corpus lattices #18/#14/72-small had no room) | #18: brief cc385 unsat 4134 s, brief ej385 unsat 2263 s, worker cc386 unsat 3943 s. #14: brief cc385 unsat 5359 s, worker cc386 unsat 5355 s. Mutant (trace HT dropped) fails on s377_jointop, s378, s382_fullejb, s385_ufw (#18), s383_resline (#14). Width 23 (closure 7 22 11 20 #18): vacuous, the hypothesis has no model (cc386v TVC unsat 5803 s, one encoding). | §34.3z³⁸⁵ |
| ~~**TraceHingeJoinTop(2)**: HU_0 ∧ HT-up at each trace atom t only above the source line λ_c of each S-edge c → e with t ≤ c ⊓ e ⟹ the lines of S join to ⊤ (no acyclicity clause; `hingeK` itself reads only the region [λ_c, U_ce], `hingeK_U`; gluing the hinge OUTPUTS with HU_0 is refuted, `s388_hingeglue`)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_stagec1p_bifixed_k2_gen28` (HU_1, J = 26); the corpus lattices #18/#14/72-small had no room) | With acyclicity (JTM): unsat in two encodings on #18 (ej 2798 s, cc 3271 s) and #14 (cc 3725 s, ej 5739 s). Without it (JTMn): cc unsat on #18 (3599 s), #14 (5287 s); implied by RegionJoinTop, so two encodings via JTMU (§³⁸⁸). Mutant JTMb (above λ_c ⊔ λ_e only) fails on #18 (s386_jte) and #14 (s387_jtmb). Target-line twin JTMt: two encodings on both lattices | §34.3z³⁸⁷ |
| ~~**RegionJoinTop(2)** (JTMU): HU_0 ∧ no pin F(t,B) ≤ t at high B with λ_c ≤ B ≤ U_ce(t) = hingeTop t λ_c λ_e, for each trace-meet edge (c,e,t) of S ⟹ the lines of S join to ⊤ (⟹ TraceHingeJoinTop(2); its hypothesis is exactly what `hingeK_U` reads; one-atom case proved, `noCycleK_cover_region`)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_trianglereg_hu0_k2_gen28`: HU_0, region HT at all six edges, J = 26 ≠ ⊤; the corpus lattices #18/#14/72-small had no room) | #18: brief cc395 unsat 5084 s, brief ej390 unsat 4912 s, worker cc396 unsat 5165 s. #14: brief cc395 unsat 6441 s, worker ej391 unsat 7326 s. Mutant JTMUe (region cut to [λ_c, λ_c ⊔ λ_e]) SAT on the fixed s386_jte (#18) and s387_jtmb (#14), both encodings' testers; hypothesis models: s382_hubbridge (#18), s379_edgejoinline (#14). Width 23: vacuous (cc397 RGV unsat 8781 s, one encoding) Room (§³⁹⁰): HingeGlue (refuted at width 23) is unsat on #14 and #18 too, so neither lattice separates JTMU from it in the hinge-output direction; power on #14 from carried-only mutants found by search (RGS, RGSH); on #18 carried-only is unsat (RGS 3162 s, RGSH) and power rests on JTMUe (s386_jte) | §34.3z³⁸⁸, ³⁹⁰ |
| ~~**RegionHubPrefixTop(2)** (RHP): JTMU's hypothesis ⟹ T_u = ⊤ (the rung the chain reads: JTMU ⟹ RHP by `hubPrefixTop_of_joinTop`; RHP ∧ hcert ⟹ TraceFullU by `fullU_of_certified_region`)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_trianglereg_hu0_k2_gen28` (T_u = 26); the corpus lattices #18/#14/72-small had no room) | implied by JTMU's runs | §34.3z³⁹⁰ |
| ~~**TriangleRegion(2)** (NC3): no world; S successor-closed with no change edge and ≤ 3 edge atoms; region HT at every edge ⟹ J = ⊤ (two-atom case proved, `noCycleK_twoAtom_region`; open case: the change-free atom triangle)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_trianglereg_hu0_k2_gen28`; the corpus lattices #18/#14/72-small had no room) | #14: brief cc401 unsat 4063 s, worker ej393 unsat 1637 s; mutant (carried-only, ≤ 3 atoms, no world) fails by b390_rgsh (search, brief R1). #18: ej393 unsat 728 s, silent (no triangle mutant fails on #18). Width 23 and closure 6 12 9 8: hypothesis has no model (ej394 NCV3 unsat 1197 s; 8/8). Fails at 4 atoms without a world (s390_ncr*) | §34.3z³⁹⁰ |
| ~~**SomeNextOutQ(2)** (brief run 57 lead): W_PC on the 6-cycle triangle ⟹ some edge atom t has Q_t = ⊤ or the next atom's carried output at Q_t (j′ ≤ F(t′,Q_t) ⊔ t′)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_somefull_wpc_k2_gen28` (n = 28: above the brief397 search bound N ≤ 26); the corpus lattices #18/#14/72-small had no room) | brief ej412 and worker cc414 SNQ (one-hot), exact over all F on 72 small lattices (n = 19–34): 0 failures; mutant SNQe fails on 10 in both. Brief abstract all-lattice search: UNSAT N = 23–26 (one encoding), vacuous N ≤ 22, N = 27 timed out. #14 silent. Payoff proved: `jointPrefixTop_of_nextOutQ` | §34.3z³⁹⁷ |
| ~~**SomeHeadGapQ(2)**: W_PC on the triangle ⟹ some edge atom has HeadGapQ~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_someheadgapq_wpc_k2_gen28`; the corpus lattices #18/#14/72-small had no room) | implied by SomeNextOutQ (`headGapQ_of_nextOutQ`); not searched separately | §34.3z³⁹⁷ |
| ~~**QDom(2)**: W_PC on the triangle ⟹ some edge atom t has Q_t = ⊤ or Q_{t′} ≤ Q_t for its next atom t′ (implies SomeNextOutQ by `nextOutQ_of_dom`)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_somefull_wpc_k2_gen28`: Q_t = (23, 25, 24) pairwise incomparable; the corpus lattices #18/#14/72-small had no room) | cc419 QD (one-hot) and ej413 NCQD (order), exact over all F on the 72 small lattices: 0 failures; mutant (some atom fails) fails on 10 in both. **Also holds with no region HT** (cc419 QDn, unsat 72, one encoding) | §34.3z³⁹⁸ |
| ~~**SomeHigh(2)**: W_PC on the triangle ⟹ some edge atom has Q_t ∈ {J, ⊤}~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_somefull_wpc_k2_gen28`: no Q_t in {J, ⊤}; the corpus lattices #18/#14/72-small had no room) | cc415 SH and ej413 NCSH, 72 lattices: 0 failures; mutant (some atom low) fails on 10 in both; also holds with no HT (cc418 SHn, one encoding) | §34.3z³⁹⁸ |
| *(pointless, §⁴⁰¹: feeds only SomeNextOutQ, refuted)* **HighNext(2)**: W_PC ⟹ every edge atom with Q_t = J has NextOutQ | cc415 HN and ej413 NCHN, 72 lattices: 0 failures; mutant (a low atom) fails on 10 in both | §34.3z³⁹⁸ |
| *(pointless, §⁴⁰¹: feeds only QDom, refuted)* QLE(2): W_PC ⟹ Q_t ≠ ⊤ implies Q_t ≤ J (with SomeHigh gives QDom) | cc418 QLE unsat 72 (one encoding); without HT it fails on s_61 (n = 24) | §34.3z³⁹⁸ |
| ~~**SomeFull(2)**: W_PC on the triangle ⟹ some edge atom has J_t = J (J_t = join of the lines of the S-rows above t)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_somefull_wpc_k2_gen28`: J_t = (23, 25, 24), J = 26; the corpus lattices #18/#14/72-small had no room) | cc422 SF and ej414 NCSF, 72 small: 0 failures; mutant (every J_t = J) fails on 10 in both; also holds with no HT (cc422 SFn, one encoding) | §34.3z³⁹⁹ |
| ~~**QE(2)**: W_PC ⟹ every edge atom's J_t is F_t-prefixed (Q_t = J_t)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_qe_wpc_k2_gen28`: J_1 = 23, Q_1 = 26; the corpus lattices #18/#14/72-small had no room) | cc422 QE and ej414 NCQE, 72 small: 0 failures; fails without HT on s_61 (s399_qe_noht_k2_abs24); J in place of J_t fails (b397_someqjp_abs27) | §34.3z³⁹⁹ |
| ~~**QMax(2)**: W_PC ⟹ some edge atom's Q_t lies above every Q_s~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_somefull_wpc_k2_gen28`; the corpus lattices #18/#14/72-small had no room) | cc421 QM and ej414 NCQM, 72 small: 0 failures; QDom's mutant fails on 10; also with no HT (cc421 QMn, one encoding) | §34.3z³⁹⁹ |
| *(pointless, §⁴⁰¹: feeds only QDom, refuted)* HighDom(2): a high atom's next atom has Q ≤ J | cc421 HD unsat 72, with and without HT (one encoding) | §34.3z³⁹⁹ |
| ~~**QEoth(2)**: QE at t with region HT only at the other edge atoms' carried edges~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_qe_wpc_k2_gen28` (cc423 QEx FIX SAT); the corpus lattices #18/#14/72-small had no room) | cc423 QEx and ej415 NCQEx, 72 small: 0 failures; own-only sibling fails on s_61 in both (s400_qeown_k2_abs24) | §34.3z⁴⁰⁰ |
| ~~QE-next(2), QE-prev(2): QE at t with region HT only at t's next (resp. previous) atom's carried edges~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_qe_wpc_k2_gen28` (cc424 FIX SAT); the corpus lattices #18/#14/72-small had no room) | cc424 QEn1, QEp1 unsat 72 (one encoding); power from s_61 only | §34.3z⁴⁰⁰ |
| ~~**OneHead(2)**~~ **REFUTED in general, §³⁹⁷** (fails at a low atom on a small abstract lattice; the #14 evidence below had no room):: TriangleRegion's world; region HT at every carried trace-meet edge and at ≥ 1 run head ⟹ J = ⊤ (implies TriangleRegion) | #14: ej395 NCH1 unsat 2543 s (order), cc402 OH1 unsat 5852 s (one-hot); mutant (no head: NCH0/RGSH) SAT by search in both encodings (ej395 1155 s, brief R1). Two heads: ej395 NCH2 unsat 2286 s | §34.3z³⁹¹ |
| ~~**PlaneCapE(2)**~~ **REFUTED in general, §³⁹⁷** (fails at a low atom on a small abstract lattice; the #14 evidence below had no room):: no world; S min1 (one S-successor, ≥ 1 S-predecessor), change-free, ≤ 3 edge atoms, J ≠ ⊤, region HT at every carried trace-meet edge ⟹ some edge atom t is capped: F(t,Q_t) ⊔ t ⊔ Π has height ≤ 3 (Π = join of the edge atoms) | #14: brief ej403 NCPE unsat 1690 s, worker cc407 PCE unsat 7037 s; hypothesis models b390_rgsh, s393_planecap_all; J ≠ ⊤ dropped fails by s377_dualab_bcn in both; world vacuous at width 23 (cc407 PCH 7340 s) and on closure 6 12 9 8 | §34.3z³⁹³ |
| ~~**PlaneCapQ(2)**~~ **REFUTED in general, §³⁹⁷** (fails at a low atom on a small abstract lattice; the #14 evidence below had no room):: same world ⟹ every edge atom with Q_t ≠ ⊤ is capped (= the brief's CarriedCap) | #14: ej403 NCPQ unsat 1900 s, cc407 PCQ unsat 7048 s; same mutants | §34.3z³⁹³ |
| ~~**QJ(2)**~~ **REFUTED in general, §³⁹⁷** (fails at a low atom on a small abstract lattice; the #14 evidence below had no room):: PlaneCap's world ⟹ every edge atom with Q_t ≠ ⊤ has Q_t = J; **QJloc(2)**: the same with region HT only at the carried edges over t | #14: QJ ej404 1618 s, cc408 7644 s; QJloc ej405 1455 s, cc409 7128 s, all unsat; mutants: J ≠ ⊤ dropped fails on s377_dualab_bcn (both encodings), no HT at t fails on s394_fjpl (atom 1) | §34.3z³⁹⁴ |
| ~~**FJ(2)**~~ **REFUTED in general, §³⁹⁷** (fails at a low atom on a small abstract lattice; the #14 evidence below had no room):: PlaneCap's world, J F_t-prefixed ⟹ F(t,J) ⊔ t ⊔ Π lies below a point of height ≤ 3 (QJ ∧ FJ ⟹ PlaneCapQ, `planeCapQ_of_split`) | #14: ej404 NCFJP 1639 s, cc408 FJP 6789 s, both unsat; mutant J ≠ ⊤ dropped fails on s377 in both; the local form fails (s394_fjpl) | §34.3z³⁹⁴ |
| ~~**FJnxt(2)**~~ **REFUTED in general, §³⁹⁷** (fails at a low atom on a small abstract lattice; the #14 evidence below had no room):: FJ with region HT only at the carried edges over t and over the next atom t′ (the atom whose run starts at t's exit junction t ⊔ t′) | #14: brief ej407 NCFJPn unsat 1613 s; cc411 FJPn unsat 6080 s; mutant FJprv (previous atom) SAT (brief 789 s; cc411 on the fixed model) | §34.3z³⁹⁵ |
| ~~**FJoutAll(2)**~~ **REFUTED in general, §³⁹⁷** (fails at a low atom on a small abstract lattice; the #14 evidence below had no room):: FJ with region HT replaced by the hinge outputs e ≤ F(t0,T) ⊔ t0 at every carried edge and every F_t0-prefixed T ≥ λ_c ⊔ λ_e | #14: brief ej407 NCFJPa unsat 1616 s; cc411 FJPa unsat 5970 s; mutant FJoutJ (outputs at T = J only) SAT (brief 129 s) | §34.3z³⁹⁵ |
| ~~**WinOutQ(2)**~~ **REFUTED in general, §³⁹⁷** (fails at a low atom on a small abstract lattice; the #14 evidence below had no room):: PlaneCap's frame, t's hinge outputs at every F_t-prefixed T ≥ λ_a ⊔ λ_j on its carried edge (a,j,t) and the next atom's output at J on its carried edge (a′,j′,t′) ⟹ HeadGapQ at t (Q_t ≠ ⊤ ⟹ a ≰ F(t,Q_t) ⊔ t; also HeadGap) | #14: ej411 NCHQxoyj unsat 1160 s, NCHGxoyj 1062 s; cc413 HQJ unsat 5714 s (both-outputs form: ej410 1000 s, cc412 HQW 5703 s); mutants: t's output at J only refuted (s396_hgxj); nothing at t′ fails (s394_fjpl, s395_fjprv; one-hot HQWl) | §34.3z³⁹⁶ |
| ~~**RunJoinEq(2)**~~ **REFUTED in general, §³⁹⁷** (fails at a low atom on a small abstract lattice; the #14 evidence below had no room):: TriangleRegion's world with region HT at carried edges only ⟹ every edge atom's run join J_t = J | #14: ej401 unsat 2575 s, cc405 unsat 7001 s; mutants: no HT SAT on closure 6 12 9 8 in both encodings (s392_runjoin_noht); J ≠ ⊤ dropped fails by s377_dualab_bcn on #14 | §34.3z³⁹² |
| *(pointless, §⁴⁰¹: the triangle programme it localizes is refuted at its top)* **TA2(2)**: HU_0 ∧ region HT ⟹ the trace-meet edges of S carry ≥ 3 atoms (no J clause; change-free half proved) | #14: brief cc401 unsat 4885 s, worker ej393 NCT2 unsat 6483 s; mutant TA3 (≤ 3 atoms) SAT by search (ej393 NCT3 1045 s, edge atoms 1, 4, 6, three change edges) | §34.3z³⁹⁰ |
| ~~**JTMUB(2)**: JTMU with HU_0 replaced by HB (every S-edge c → e, every F_⊥-prefixed T ≥ λ_c ⊔ λ_e: e ⊓ F(⊥,T) ≠ ⊥), no world (⟹ JTMU by `hubHinge_region`)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_stagec1p_bifixed_k2_gen28`: HB holds, J = 26 (verdict401 vrf401 part2); the corpus lattices #18/#14/72-small had no room) | #18: brief cc395 unsat 4096 s, worker cc396 unsat 4570 s. #14: worker cc396 unsat 6802 s (one encoding). Mutant (HB dropped) fails: s387_jtl (#18), s388_jtmu_none_k2_c718_14 (#14) | §34.3z³⁸⁸ |
| ~~**JDO(2)**: HU_0 ∧ HO (e ≤ F(t,T) ⊔ t at every F_t-prefixed T ≥ λ_c ⊔ λ_e, each trace-meet edge) ∧ JDu (no pin at the high points B ≥ t of the F_t-descent from T_joint, the least T ≥ J that is F_t-prefixed for every trace atom) ⟹ J = ⊤ (⟹ TraceJoinTop(2); incomparable with TraceHingeJoinTop)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_stagec1p_bifixed_k2_gen28`: HU_0, HO, JDu hold, J = T_joint = 26 (vrf401 part2); the corpus lattices #18/#14/72-small had no room) | #18: brief cc395 unsat 5039 s, worker cc396 unsat 5292 s. #14: worker cc396 unsat 7603 s (one encoding). Mutants: HU_0 dropped (s387_jtlu #18, s388_jtmu_none #14), HO weakened to JTMb (s388_jdb), JDu dropped (s388_hingeglue, width 23) | §34.3z³⁸⁸ |
| ~~**TraceLineJoinTop(2)**: relaxed ∧ HT-up at each trace atom t only at columns above the line of a row of S containing t ⟹ the lines of S join to ⊤ (⟹ TraceJoinTop(2); its hypothesis is the per-row input of `edge_le_hubImage` and the hinge lemmas)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_stagec1p_bifixed_k2_gen28`; the corpus lattices #18/#14/72-small had no room) | #18: ej388 NCCH unsat 2099 s, cc389 JTL unsat 3775 s. #14: cc389 unsat 4661 s (one encoding). Mutant JTJ (columns above the join J only) has counterexamples on #18 and #14 (stored models, vrf388) | §34.3z³⁸⁶ |
| *(pointless, §⁴⁰¹: feeds only TraceResLine ⟹ ResLine, whose payoff is dead)* **TraceResChange(2)**: relaxed ∧ trace HT ∧ S ∧ u not flat ⟹ some edge c → e inside S with c ⊓ e ⊓ u = ⊥ has a full line (⟹ TraceResLine(2): `bridgeLine_of_changeLine_full`) | #18: brief cc385 unsat 5593 s, worker ej386 unsat 6219 s. #14: worker cc386 unsat 6475 s (one encoding). Mutants fail: trace HT dropped (s382_fullejb, s383_resline), u flat allowed (s376_linebridge, s379_edgejoinline) | §34.3z³⁸⁵ |
| ~~**JoinTop(2)**: under HU_1 the lines of every cycle set join to ⊤ (⟹ PrefixTop(2), which kills DualAB's inside case)~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_stagec1p_bifixed_k2_gen28`: HU_1, the lines of the 6-cycle join to 26; the corpus lattices #18/#14/72-small had no room) | #18: cc14 PTm unsat 3007 s; ej377j NCCj unsat 3228 s (two encodings with power). Calibrated mutant (HU_0, no cycle above an atom) SAT: cc16 1676 s (`s377_jointop_hu0_k2_c7_18`), ej377j NCCk SAT 205 s (a different 5-cycle, meet ⊥) | §34.3z³⁷⁷ |
| ~~**Bridge(2) at height 3**: HU_1 ∧ no bridge of height ≥ 3 exclude cycles (implies BridgeAny(2) = MeetFlatFull(2))~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_stagec1p_bifixed_k2_gen28`: HU_1, no bridge, a cycle; the corpus lattices #18/#14/72-small had no room) | #18: two encodings (ej375 unsat 4546 s, cc8 unsat 4830 s); height-2 form CycleBridgeK(2) refuted (`s375_cyclebridgek_k2_c7_18`) | §34.3z³⁷⁵ |
| ~~StageC1⁺(k): TK_k excludes cycles~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_stagec1p_k2_gen28`, `s401_stagec1p_k2_U8R4`: TK_2 and a 6-cycle; the corpus lattices #18/#14/72-small had no room) | #18: two encodings with power (ej375 5013 s, cc8 4865 s; mutant TK_1 SAT in both). Collapses onto TopStageK ⟸ TopBandK | §34.3z³⁷⁵ |
| C1 in W⁺(2) (tightness at height k + 2) | #18 one encoding (ej375 unsat 5773 s); implied by TopBandK where TopBandK holds | §34.3z³⁷⁵ |
| **StageC1(k)** beyond depth 1 and triangles | k = 2: TK1 unsat 8/8, mutant TK0 SAT 7/8 (cc3; ex3 earlier). k = 3: TK2 unsat on #11 and #18 in two encodings (ex5 §34.3z³⁶¹; cc3 3510 s, 4732 s); TK1 mutant SAT | §34.3z³⁶¹, ³⁶⁴ |
| **TopBand(k)** (= D1′) | **refuted at k = 2** (`s374_edgegap_hu1_k2_c7_18`, length 6). k = 3: unsat on #11 in two encodings (ex45 249 s, cc3 3054 s) and on #18 in one (ex45 557 s). Each half alone gives a cycle. k = 2 is UpBandC1(2) plus ⊤ ∉ R_1 (TopBandH(2) is UpBandC1(2); correction §34.3z³⁷⁵) | §34.3z³⁶⁴ |
| **TopBandH(k)** (= D1″) | **refuted at k = 2** (`s374_edgegap_hu1_k2_c7_18`; TH_0 is free). k = 3: two encodings on #11 and #18 (ex46 371 s / 794 s; cc4 3553 s / 5094 s). Mutants TL1 (both encodings), TB1 SAT on #11; on #18 power comes from HU2-alone SAT. k = 2 is UpBandC1(2) (`th_zero`) | §34.3z³⁶⁵–³⁶⁶ |
| **Bridge(3)**: HU_2 and no height-k bridge (F(⊥,r) = ⊥, F(r,⊤) = ⊤, h r = k) exclude cycles | ex47 unsat on #11 and #18; cc4 unsat on #11 (2318 s) and #18 (3366 s). Mutant (forbid only height-k+1 bridges) SAT on #11 (`s366_hubk_k3_h6`). Placed above TopBandH(3) by `noBridge_of_th` | §34.3z³⁶⁶ |
| **BridgeLand(3)**: the same with only bridges r ≤ λ_q for some height-k q < λ_q forbidden | one encoding (ex47 #11 272 s, #18 582 s); implies Bridge(3) | §34.3z³⁶⁶ |
| FullLand(3) (not placed on the ladder by any lemma): HU_2 and no landing λ_q with F(λ_q,⊤) = ⊤ exclude cycles | one encoding (ex47 #11 246 s, #18 554 s); the stage-restricted form (LF1) is refuted (`s366_hulf_k3_h6`) | §34.3z³⁶⁶ |
| **MaxDepth(3)**: under HU_2 every cycle of height-3 rows has meet ⊥ | two encodings with power: ex367 and cc5 unsat on #11 (cc5 1743 s) and #18 (cc5 2577 s); mutant HU_1 SAT on both (cc5; `s367_hu1_depth_mutant_k3_h6/h7`), HT at {0, 2} SAT on #11 (`s367_hx02_depth2_mutant_k3_h6`) | §34.3z³⁶⁷ |
| **RelUpBand(3)**: a cycle of height-3 exit rows above atom t is excluded by HT at x ≥ t, h x ≤ 2, high y ≥ x (nothing else); implies MaxDepth(3) | two encodings: ex49 unsat on #11 (114 s) and #18 (234 s); cc7 unsat on #11 (1610 s), #18 (2746 s); mutant RU1 (HT at t only) SAT on both in both (`s369_ru1_mutant_k3_h6`) | §34.3z³⁶⁹ |
| CycleBridge(3) | ex367 and cc5 unsat on #11 and #18 (cc5 #18 3178 s, §34.3z³⁶⁹); mutant (height k+1) SAT on #11 in both (`s367_cbm_mutant_k3_h6`); on #18 the cc5 mutant HU_1 is SAT (`s369_cbm_hu1_k3_h7`) | §34.3z³⁶⁷, ³⁶⁹ |
| **FlatLineGap(3)**: HT-up at t only above FLAT cycle lines excludes triple-free depth-2 cycles (all Lean needs: `lineColumn`, `twoFlatPeaks`) | ej4 TQ4,5 unsat on #11 (112 s), #18 (191 s), mutant TR SAT on both; tg5 FB5 unsat on #11 (3263 s), FR5 SAT: two encodings on #11 at length ≤ 5. Silent beyond length 5 (k = 2 needed length 6). Refuted at k = 2 (`s374_linegap_k2_c7_18`, length 6) | §34.3z³⁷⁴ |
| SomeSinkWitness(k): an LH cycle with a SINK has a SINK whose triple point fails HT-up | samples only (both SinkWitness counterexamples); exact run owed | §34.3z³⁷³ |
| EdgeMCcK, depth ≤ 2 | **refuted at k = 2** (`s374_stagec1_k2_c7_18`, §3); the earlier k = 2 runs were on narrower lattices. k = 2 had: two encodings (brief edge.py 89/89; em.py EM unsat 39/39, meet-only mutant 39/39 SAT, edge-only mutant 19/39 SAT). k = 3, depth 2: one encoding (22/22, closure 7 14 10 20). Open steps TF and TripleReduction | §34.3z³⁶⁰ |
| DepthBound | HT-only forms refuted at depth 3. HTTa (HT and Ta at every element of height ≤ k) unprobed. StageC1 took its role (§34.3z³⁶¹) | §34.3z³⁶⁰ |
| LMCcK at k = 2 | **refuted** (`s374_stagec1_k2_c7_18`: every element below a cycle row lies in R_1, where TK_1 holds). Earlier, on narrower lattices, it held in two forms: ex5 with global HT₁ unsat 40/40, mutant 2/40; abs3 LH1/LH2 unsat on 39/39 configurations | §34.3z³⁵⁹ |
| ~~CycCover at k = 2~~ **REFUTED at k = 2, §⁴⁰¹** (`s401_cyccover_ht0_k2_gen28`: HT_0, a 6-cycle, no cycle above any atom; the corpus lattices #18/#14/72-small had no room) | two encodings (ex4 rank functions, cc2 strict orders) under HT at ⊥ | §34.3z³⁵⁵–³⁵⁶ |
| CKox (= CKmox) | two encodings (rg3, pc2), but CertAtomK = CellK plus an unused row, so it asks for more than the target | §34.3z³⁴⁵–³⁴⁶ |

### 2c. Refuted or exhausted [R]

Bank files are in `experiments/amalgamation/bank/`. Each was re-checked by a brute-force `verify3NN.py`.

| statement | reason | bank / § |
|---|---|---|
| **The column-J cluster, refuted at 72 (§34.3z⁴¹⁵)**: the target HingeOut-BJ_closed(2) at J ≠ ⊤ (J ≤ b(J)), BJ(2), EdgeBJ(2), JoinPost0(2), JoinPost0_tr(2), FlatCross(2), EdgeFlatCross(2), HingeJOut(2), TraceJBridge(2), JBridge(2), JoinPost(2), JoinStage₂(2) (= GfpBridge), PJ(2), JFlat≠⊤(2), JFlat_tr(2), ChainCross_2(2); brief forms LowReach(2), ReachHT(2) | gl_U7_R3_s4 (72 elements, H 7, w 18, distributive), closed cycles, J a coatom, R_3 = L. `s415_bj_hu1_closed_k2_U7R3` (HU_1: J = 70, x = 69 prefixed with J ≰ x; only JOut failure at the high item (16→14, t = 4)); `s415_jbridge_hu1_*` (JBridge, JoinPost); `s415_joinstage2_hu1_*` (J ∉ R_2, ⊤ ∉ R_2, PJ, JFlat); `s415_chaincross_hu1_*` (chain [⊥,33,68,⊤], 68 ∉ R_2); HU_0 ∧ HO forms `s415_bj_hu0ho_*`, `s415_jout_hu0ho_*`, `s415_joinstage2_hu0ho_*`. Replayed by brief vrf415 and worker vrf415w. Earlier "two encodings with power" came from ≤ 56-element lattices and #18/#14 | §34.3z⁴¹⁵ |
| FlatBelow(2) as stated (brief run 64's next step: under HU_1 some internal edge join j has a flat y, y ≤ j ≤ a(y); not §34.3z⁴⁰¹'s LineRoute) | gl_U7_R3_s4: ej416 LB SAT at the least-row-6 cube, 12 883 s, S = [6,7,8,10,11,12,13,17]; vrf416: no edge has a witness. Degenerate: flat 25, 27 have a = ⊤, so ⊤ ∈ R_2 = L, ARoute and EdgeJoinStage_2 hold for free, R_3 not tight. `s416_lineroute_hu1_k2_U7R3` | §34.3z⁴¹⁶ |
| FlatBelow_TO2(2): under HU_1 ∧ ⊤ ∉ R_2 some internal edge join j has a flat y with y ≤ j ≤ a(y) | gl_U7_R3_s4: ⊤ ∉ R_2, R_3 = L, no edge has such y (bk417 SAT 15.9 s; replayed by vrf417w) | `s417_flatbelow_to2_hu1_k2_U7R3` §34.3z⁴¹⁷ |
| Anchored flat witnesses for FlatGfp(2): FlatGfpJ (some flat y ≤ J has a high gfp), FlatCap (some flat y above two rows of S), FlatCap-join (y = c ⊔ e); each also under ⊤ ∉ R_2 (FlatGfpJ, FlatCap-join) | gl_U7_R3_s4, HU_1, every anchored flat y has h(a y) ≤ 3 while AH_1 fails elsewhere (bk417; replayed); also gen28: y below / equal to a line, below a row, y = u (brief, not banked); DescJ by banked models | `s417_flatgfpj_*`, `s417_flatcap_hu1_k2_U7R3`, `s417_flatcapjoin_*` §34.3z⁴¹⁷ |
| ARoute-for-all(2): every internal edge join in R_1 ∪ ↓a(R_1); also for every edge on a directed cycle of S | gl_U7_R3_s4, HU_1: an escaping edge (16→17 on a cycle) | `s417_arouteall_hu1_k2_U7R3`, `s417_arouteall_closed_hu1_k2_U7R3` §34.3z⁴¹⁷ |
| FlatGfp_h≤2(2), FlatGfp_h≤1(2): AH_1 only at flat y of height ≤ 2 (≤ 1) | gl_U7_R3_s4 and gen28, HU_1: every flat y of height ≤ 2 has low gfp, the witnesses have height 3 (both encodings) | `s418_flatgfph2_hu1_k2_U7R3` §34.3z⁴¹⁸ |
| DescT / DescJe: the last nonzero point y* of row ⊥'s descent from the hinge top T (from j) is a witness, T ≤ a(y*) at some edge | fails on 54 (58) of the 59 stored HU_1 cycle models (direct418/desct418.py) | bank s401–s418 §34.3z⁴¹⁸ |
| FlatAtomLow(2): under HU_1 every flat atom has a low gfp (§34.3z⁴¹⁸ sample pattern) | gl_U7_R3_s4: HU_1 cycle model with a flat atom of high gfp (enc419, replayed) | `s419_flatatomhigh_hu1_k2_U7R3` §34.3z⁴¹⁹ |
| AtomJoinStage(2): s_C ∈ R_2 for a simple cycle (the natural CycleAtomGfp witness) | gl_U7_R3_s4 and gl_U7_R8_s8, HU_1: s_C of height 5 / 4 outside R_2, J_C = ⊤ ∉ R_2 (bk420; replayed) | `s420_atomjoinstage_hu1_k2_U7R3`, `_U7R8` §34.3z⁴²⁰ |
| CycleGfpFlat(2): some flat y has J_C ≤ a(y) | gl_U7_R3_s4 in both encodings (bk420, enc420), and at 96 | `s420_cyclegfpflat_hu1_k2_U7R3` §34.3z⁴²⁰ |
| CycleGfpBRoute(2): some y with b(y) flat (F(x, y) ≤ x for a flat x) has J_C ≤ a(y) (the b-route into R_2) | gl_U7_R3_s4 (enc421; replayed): CGS and CGA hold there | `s421_cgbroute_hu1_k2_U7R3` §34.3z⁴²¹ |
| Gap-one and cycle-edge hinge covers (brief run 67, §34.3z⁴²³): GOA (flat z ≤ a(z), a(z) misses no two consecutive edge atoms), GO2 (y ∈ R_2, y ≤ F(y,y), gap ≤ 1), HCA (flat z ≤ a(z), J_C ≤ a(z) ⊔ ⋁{c_{i+1} : m_i ≤ a(z)}), HC2 (y ∈ R_2, y ≤ F(y,y), same cover), and HJA (flat z ≤ a(z) with the full-graph cover at a(z)) | gl_U7_R5_s5 (bk423; replayed by vrf423w): cycles of length 8–9, one edge atom on three consecutive edges; CGS, CGA (and HJ2) hold in each model. Payoff lemmas proved (`gapOne_gfp`, `hingeCover_gfp`, brief423/GapOne423.lean) | `s423_goa_*`, `s423_hca_*`, `s423_hc2_*`, `s423_hja_*` §34.3z⁴²³ |
| DomRoute (§34.3z⁴²³): a flat z with F(m_i, T_y) ≤ F(y, T_y) at every edge atom, y = z or a(z), T_y the least F(y,·)-prefixed bound of J_C (⟹ CGA by `cycleAtom_gfp_dom`) | collapses onto CGA when J_C = ⊤; refuted on gl_U8_R6_s7's room branch h(J_C) = H − 2 (bk423; replayed) | `s423_dma_hu1_jh6_k2_U8R6` §34.3z⁴²³ |
| Named CGA witnesses (§34.3z⁴²²): z a row of C or below one; z ≤ s_C (also with a(z) above a row); z above a row of C; z above both edge atoms of a flat row c with c ≤ a(z) | gen28 / gl_U7_R3_s4 (enc422, enc422b; replayed by vrf422) | `s422_cwb_hu1_k2_gen28`, `s422_cws_*`, `s422_cwu_*`, `s422_cwm_*` §34.3z⁴²² |
| BackGood(1,2), BackGood(2,2), hence BackGood(j, m ≥ 2) of §34.3z²⁵⁷ | goodness cannot be certified backwards across a non-tight stage | `s344_backgood12_closure6_h6`, `s344_backgood22_tall9_h9` §34.3z³⁴⁴ |
| DiagTopK; AheadGood | no diagonal element of R_k in the residue | `s344_diagtopk_tall8_h8` §34.3z³⁴⁴ |
| CertAtomK with r = ⊥ (CKb) | fails on every lattice in both encodings (runs only) | §34.3z³⁴⁴ |
| DGC, EDG, CKA, CKl | no descent-good base row at level k | `s345_dgc_h8`, `s345_edg_h6`, `s345_cka_h8`, `s345_ckl_h8` §34.3z³⁴⁵ |
| PreDiagCollapse (i): R^G_2 ⊆ R_{i+2} | the rounded interval breaks the second stage | `s345_prediag_r2_h8` §34.3z³⁴⁵ |
| canonical roundings F ∨ ρ, F ∨ (ρ ⊓ y) | break the world or the transfer | `s346_roundv1on_world_h6`, `s346_roundv2on_world_h6`, `s346_roundv1all_transfer_h6` |
| anchoring at the tops of R_k | the tops carry nothing | `s346_topcovergood_h6`, `s346_goodbelowtoplanding_h8` §34.3z³⁴⁶ |
| PhiCertB/BR (full base); PhiFix (mutant); a direct violator on L | full base is not available | `s346_phicertb_h8`, `s346_phicertbr_h8`, `s346_phifix_h6`, `s346_violk_direct_h6` |
| FullBaseExists | 31/32 lattices | `s347_fullbase_absent_h6` §34.3z³⁴⁷ |
| SelfDip (= violator on L, O2) | two encodings (rg6, pc4) | `s348_selfdip_k2_h8`, `s348_selfdip_k3_h9` §34.3z³⁴⁸ |
| Dip ∨ Cut; Rise ∨ Dip ∨ (Φ-)Cut | the no-cut world is the main case: Φ* = ⊤ in 13/23 models | `s348_diporcut_k2_h8`, `_k3_h9`, `s350_noRiseDipCut_k2_h6` §34.3z³⁵⁰ |
| CutTransfer | row 9 leaks: F(9, ⊤) ≰ w | `s349_cuttransfer_k2_h8` §34.3z³⁴⁹ |
| CommonLanding ⟹ good (also CLn, CLc) | necessary, not sufficient | `s351_commonlanding_k2` §34.3z³⁵¹ |
| CollapseExists, RCollapseExists, PairCollapseExists; ZTExists | no collapse meets the level-1 world | on `s346_phifix_h6`; `s346_violk_direct_h6` §34.3z³⁵¹ |
| ExitLandingGood, MaxLandingGood | named landings | `s352_exitlanding_k2`, `s352_maxlanding_k2` §34.3z³⁵² |
| EverySinkGood; shared-landing NCC mutant | — | `s353_everysinkgood_k2`, `_k3`, `s353_ncc_sharedlanding_k2` §34.3z³⁵³ |
| C1 with only R_1 tight; C1 (m ≥ 4) with HT_{k−2} only | needs HT below R_{k+1}, beyond the row ⊥ | `s353_polygon_tight1_k2`, `s355_polygon_girth5_k2` |
| CycCover with no world; CycCover with HT only at k = 3 | — | `s355_cyccover_noworld_k2`; `s360_lmcc_k3_h6` §34.3z³⁶⁰ |
| MeetCycle (simple, closed-set, succ/pred forms); MC at k = 3 | a chord closes a triangle | `s357_meetcycle_k2_h8_w8`, `s357_meetcycle_closedset_k2_h8`, `s358_meetcycle_k3_h9` |
| GoodIsSink | exact; 53 samples had misled | `s357_goodissink_k2` §34.3z³⁵⁷ |
| AbsMCc, MCc (so `noCycleK_world_of_mcc` has a false hypothesis) | HT at the meet alone | `s359_mcc_k2_h6` §34.3z³⁵⁹ |
| LMCcK at k = 3, hereditary MeetCycle, HTPoly (HT_{k−1}, all m) | depth 3 with HT at every element of height ≤ 3 | `s360_lmcc_k3_h6` §34.3z³⁶⁰ |
| EdgeMCc without the depth bound; edge-only mutant | — | `s360_edgemcc_k3_h7`, `s360_edgeonly_k2_h6` |
| XSecondLine | the only exit row is fed and on no second line | `s361_xsecondline_k2` §34.3z³⁶¹ |
| TopStage(2), ATK(2) | girth-5 model | `s355_polygon_girth5_k2` (annotated) §34.3z³⁶² |
| UpBandC1(3): HU_2 ∧ NB_2 | TK_2 fails, so StageC1 stands | `s362_upband_k3_h6`, `s362_upband_k3_h7` |
| NB proof lemmas CHi, CHs, CHh, NBA, NBE, G4 | not needed: `nb_of_ohBelow` | `s363_chain_k4_h6`, `s363_chainh_h6`, `s363_nbminwit_h6`, `s363_g4_h6` |
| HTK(3) = HU_2 ∧ TK_1; TopStage(3) = TK_1 ∧ ⊤ ∉ R_2 | ⊤ ∈ R_2; triangle 27–30–31 with HU_2 failing | `s364_hutk_k3_h7`, `s364_topstage_k3_h6` |
| HU_2 ∧ TB_1; HU_2 ∧ TL_1 | the b-side and the low rows are not the mechanism | `s365_hutb_k3_h6`, `s365_hutl_k3_h6` §34.3z³⁶⁵ |
| HU_2 ∧ no height-(k+1) bridge; HU_2 ∧ no full landing in R_1 | height-k+1 bridges and stage-restricted full landings are not the channel | `s366_hubk_k3_h6`, `s366_hulf_k3_h6` §34.3z³⁶⁶ |

| **UpBandC1(2)**, GapTwo(2), EdgeGap(2), TopBandH(2), TopBand(2) | closure 7 14 10 20 #18, length 6: chordless depth-2 6-cycle with HT-up at every element of height ≤ 1 (HU_1; NB_1 vacuous) and st(⊤) = 2, so ⊤ ∉ R_1 (direct375 ej5 EG6 SAT 2874 s, EG5 unsat; brute force + `rstages.stages`). TK_1 fails at atom 1 (a high column not above 1) and ⊤ ∈ R_2: StageC1(2), TopBandW(2), EdgeMCcK (full HT) and C1 in the world stand. Earlier support (hu.py 39/39, ex44 0/40) never reached length 6 at width 18 | `s374_edgegap_hu1_k2_c7_18` §34.3z³⁷⁴ |
| **TripleGap(2)**, **TripleExists(2)**, FlatTriple(2) | closure 7 14 10 20 #18, length 6: triple-free chordless 6-cycle, meet 0, all lines flat, FULL HT-up at t (ej4 TX6/TA6/TD6 SAT 1204 s, TX5 unsat; brute-force re-check). HT fails at edge meets 1, 6, 7. Earlier support (two encodings, lengths ≤ 6 on narrower lattices, k = 3 lengths ≤ 5) did not reach width 18 | `s374_tripleexists_k2_c7_18` §34.3z³⁷⁴ |
| **LineGap(2)**, FlatLineGap(2), PeakSink(2), TwoPeak/OnePeak(2), "≤ 2 PEAKs" | closure 7 14 10 20 #18, length 6: triple-free chordless 6-cycle, meet 0, all six lines flat, LH holds, 3 PEAKs, 0 SINKs (direct374 ej4 TQ6; re-checked by verify374 and dom373). Full HT-up at t fails only at y = 43, 44, 49, each above one row and no line, so TripleExists stands. Earlier support (27 lattices, m ≤ 6) needed width 18 to fail | `s374_linegap_k2_c7_18` §34.3z³⁷⁴ |
| SinkWitness(2): under LH every SINK fails HT-up at its triple point | length 6: two sinks, HT-up holds at one triple point (brief373 ej373 SW6; re-checked by dom373) | `s373_sinkwitness_k2_c7_0`, `_11` §34.3z³⁷³ |
| PeakDominator(2): under LH some closed c (t ≤ c ≤ T, below a line) dominates every row of every PEAK | no closed dominator in two LH models with two sinks (verdict373/dom373.py); on triple-free cycles it contradicts `pointerForm` | `s373_sinkwitness_k2_c7_11`, `s370_m3_triple_k2_c12_m36` §34.3z³⁷³ |
| #PEAK ≤ #SINK; ValleyWitness (mutants of PeakSink, SinkWitness) | brief373 ej373 PM5, SV5/SV6; re-checked by dom373 | `s373_peakLeSink_k2_c40_10`, `s373_valleywitness_k2_c40_12`, `_m6` §34.3z³⁷³ |
| NoPeak, PX, EdgeD; "some row ≤ D" as the open step | bank replay (10/10 LH cycles have two peaks, no D-row); not needed by `closing_at` | samples, §34.3z³⁷³ |
| LimitWitness(2) (p, last nonzero point of row ⊥'s descent, is full), its dual (u flat), F(⊥, ⊤) a bridge | brief377 ej377 r3 (HU1+AB0+PNF, 3751 s); re-checked by vrf375 | `s377_limitwitness_k2_c7_18` §34.3z³⁷⁷ |
| HU_1 ∧ a ⊥ = ⊥ ∧ b ⊤ = ⊤ ⟹ bridge (no cycle) | 6-element chain | `s377_chaingap_k2` §34.3z³⁷⁷ |
| BCN: every coatom w has b w = ⊤ in an HU cycle model (DualAB's mutant) | ej377 and cc13 on #18, #14, #11 | `s377_dualab_bcn_*` §34.3z³⁷⁷ |
| EdgeJoinBridge(2) with every edge; EJB under HU_0 with no depth-1 cycle | exact replay of `s374_stagec1`, `s376_linebridge`, `s376_linefull` (a cycle edge with no join-bridge); cc18 EJBc SAT 1688 s | `s378_edgejoinbridge_hu0_k2_c7_18` §34.3z³⁷⁸ |
| BareIsolation(2): under HU_1 no simple cycle has two consecutive bare edges | brief380 cc380 BP2 SAT 2368 s on #14 (6-cycle, bare 9 → 14, 14 → 15); re-checked by vrf380 and vrf380w | `s380_bareisolation_k2_c718_14` §34.3z³⁸⁰ |
| TallJoinBridge(2): every bare edge join has height k + 2 | brief380 cc380 TJ SAT 5394 s on #14 (edge 22 → 11, join height 5, both lines full) | `s380_talljoin_k2_c718_14` §34.3z³⁸⁰ |
| HighFull(2): every x < ⊤ of height ≥ k + 2 is full in an HU_1 cycle model | brief380 cc380 HF SAT 2080 s on #18 (43 not full) | `s380_highfull_k2_c7_18` §34.3z³⁸⁰ |
| AtomPin(2): under HU_0 with no cycle above an atom, every all-bare cycle has an edge with an atom a ≤ J, F(a,J) ≤ a | cc21 APX SAT 4211 s on #18 (5-cycle; HT fails only at atom 1, never at a join); vrf380w | `s380_atompin_hu0_k2_c7_18` §34.3z³⁸⁰ |
| IntervalPin(2): the same with a pin at a column B, λ_c ≤ B ≤ J | cc22 IPX SAT 5167 s on #14 (7-cycle; holds on #18, unsat 4254 s); vrf380w, anat380x | `s380_intervalpin_hu0_k2_c718_14` §34.3z³⁸⁰ |
| TargetPin(2): the same with λ_e ≤ B ≤ J | cc22 IPE SAT 7610 s on closure 7 22 11 20 #18 (w 23; all-bare 6-cycle [8,19,18,20,16,15], meet ⊥; HT fails only at (3,52), (4,59); 52 ∈ [λ_c, J] of edge 8 → 19); vrf381, vrf380w. Held on #18 and #14 in two encodings | `s381_targetpin_hu0_k2_c722_18` §34.3z³⁸¹ |
| HingePin(2): the TargetPin pin at a hinge column with L₀ = λ_e | the same model (no hinge pin of that orientation; the pin is a hinge pin with L₀ = λ_c) | `s381_targetpin_hu0_k2_c722_18` §34.3z³⁸¹ |
| HubBridge(2): under HU_1 a cycle forces a bridge below u = F(⊥,⊤) (with it fall "u is a bridge" and "u full and flat") | cc382 HBU SAT 3404 s (brief run 51), ej382 NCCq SAT 3110 s: 7-cycle [8,16,20,21,18,17,9] on #18, u = 38 (h 3) full, not flat, row-⊥ descent 62 → 38 → 6 → 0; EJB, UJB hold (bridges at lines and joins); vrf382, vrf382w | `s382_hubbridge_hu1_k2_c7_18` §34.3z³⁸² |
| BandBridge(2): under HU_1 a cycle forces a bridge r with p = F(⊥,u) ≤ r ≤ F(p,⊤) (= HubBridge at row-⊥ descent 2, where FullU gives it) | cc383b BND SAT 3257 s on #18: 7-cycle [8,9,17,18,21,20,16], u = 38 full, descent ⊤ → 38 → 6 → ⊥, band [6, 52] bridge-free; bridges at five of the seven lines; vrf383 | `s383_bandbridge_hu1_k2_c7_18` §34.3z³⁸³ |
| ResFlat(2): under HU_1, u not flat ⟹ every line of a successor- and predecessor-closed row set is flat (true in every banked model with u not flat, relaxed ones included) | cc384 RFL SAT 6396 s on #18: 7-cycle [8,9,17,18,21,20,16], u = 38, F(⊥,u) = 6, line 24 of row 8 not flat; the other six lines are bridges | `s384_resflat_hu1_k2_c7_18` §34.3z³⁸⁴ |
| TraceFullU↓W(2): relaxed world with HT at the trace atoms only at columns between a line and W = F(u,⊤) ⟹ W = ⊤ (brief run 52, Programme B) | brief cc385 UFW SAT 2602 s on #18: 5-cycle [8,9,17,23,19], u = 38, W = 50; HT at the trace atoms fails only at (1,45), (7,52), (7,53), (7,58), none in [line, W]; brief vrf385 and worker brute force agree | `s385_ufw_hu0_k2_c7_18` §34.3z³⁸⁵ |
| JT4 / JTE / JTX / JTLJ: TraceJoinTop(2) with HT at the trace atoms only at columns of height k+2 (JT4); above an edge join of S (JTE); equal to an edge join (JTX); above the line of a row containing the atom and below the join J of all lines (JTLJ) | JT4: cc387 SAT 2106 s on #18, set [8,11,12,15,20,21,23], lines join to 61, the only trace-HT failure is (7,58) with h 58 = 5. JTE/JTX/JTLJ: ej387 NCCE SAT 880 s on #18, S = [11,13,14,15,17,18], J = 57, u = 9 (h 2); failures (1,42), (1,45), (1,47), (1,50), (3,51), (3,54), none above an edge join, those above an own line incomparable with J. Brute force agrees on both | `s386_jt4_hu0_k2_c7_18`, `s386_jte_hu0_k2_c7_18` §34.3z³⁸⁶ |
| JTMb / no-HU_0: TraceHingeJoinTop(2) with HT only above the join λ_c ⊔ λ_e of a trace-meet edge (JTMb); TraceLineJoinTop(2) with HU_0 dropped (with and without u ≠ ⊥) | JTMb: cc394 SAT 4829 s on #14, lines join to 62 ≠ ⊤ = 67, JTM and JTMt hold in it; also the stored s386_jte on #18. No HU_0: cc391 SAT 973 s (u = ⊥), cc392 SAT 1407 s (u = 6 an atom, HU_0 fails at 42–49). Brute force agrees | `s387_jtmb_hu0_k2_c718_14`, `s387_jtl_nohu0_k2_c7_18`, `s387_jtlu_nohu0_k2_c7_18` §34.3z³⁸⁷ |
| HingeGlue / HingeGlueW / LandPin / JointPrefixTop under JTMb (brief run 53): HU_0 with every hinge output HO (resp. the hinge-column output HOW of `hingeK_gen_w` at T = U; resp. no pin at the last high descent point P_c; resp. JTMb) ⟹ J = ⊤ (resp. T_joint = ⊤) | stored cycle [8,19,18,20,16,15] of s381_targetpin_hu0_k2_c722_18 (closure 7 22 11 20 #18, w 23): HU_0, HO, HOW, LP, JTMb hold, J = 67 ≠ ⊤ = 68, T_joint = T_u = 67; JTMU fails there (pin (3,52) in [λ_8, U]). brief vrf388/vrfx388 and worker vrf390 agree | `s388_hingeglue_hu0_k2_c722_18` §34.3z³⁸⁸ |
| JDb: HU_0 ∧ JTMb ∧ JD ⟹ J = ⊤; JTMh: TraceHingeJoinTop with HU_0 only above J | JDb: the 3-cycle [20,23,21] of s381_targetpin_cc_hu0_k2_c7_18 (#18), J = 53 ≠ 62, HO fails there. JTMh: brief cc395 SAT on closure 6 12 9 8 #3, #6 (u an atom, no trace-meet edge, HU_0 fails off J). worker vrf390 agrees | `s388_jdb_hu0_k2_c7_18`, `s388_jtmh_none_k2_c6_3`, `_c6_6` §34.3z³⁸⁸ |
| RegionGlue run-position guards (§34.3z³⁸⁹): RegionJoinTop with region HT only at edges whose source is / is not a change target (RGC / RGN), whose target is a change source (RGD) / not a change target (RGO), doubly interior (RGM), carried (RGS: some S-edge p → c with t ≤ p) or run heads (RGH) | RGS: S = [8,14,15,16,19,22,24] on #14, J = 66 ≠ 67, pins only at run heads (ej392 NCCS SAT 2288 s, cc400 FIX SAT, vrf391). Others by stored models: s386_jte (RGC, RGM, RGH), s381_targetpin_cc (RGC, RGD, RGH), s378_edgejoinbridge (RGN), s386_jt4 (RGO, RGH) | `s389_rgs_hu0_k2_c718_14` §34.3z³⁸⁹ |
| RunGlueHub(2) (RGSH): HU_0 ∧ region HT at carried edges only ⟹ T_u = ⊤ (hub form of RGS) | brief R1 cc401 #14 SAT 4963 s: change-free triangle S = [14,15,18,19,20,24], atoms 1, 6, 7, J = T_joint = T_u = 66 < 67, pins only at the three heads; worker vrf393 agrees. Unsat on #18 (R3) | `s390_rgsh_hu0_k2_c718_14` §34.3z³⁹⁰ |
| OneAtomClean(2): TriangleRegion's world; region HT at every edge of one edge atom only ⟹ J = ⊤ | closure 6 12 9 8 #1: S = [9,11,12,14], atom 1 clean, atom 6 pinned at all edges incl. carried, J = 23 < 24 (cc402 OA1, vrf393) | `s391_oa1_none_k2_c6_1` §34.3z³⁹¹ |
| Outputs only at T = P_t (least F_t-prefixed bound of ALL lines) | closure 6 12 9 8 #3: S = [5,6,7,10], atoms 3, 4, carried outputs over 4 fail below P_4 = ⊤ (ej398 NCO2, vrf394) | direct391/runs.txt §34.3z³⁹² |
| OutputQ(2) and OutputHead(2) (hinge outputs at carried edges and one head, at Q_t or at every prefixed T) | closure 7 22 11 20 #18 (w23): 6-cycle S = [8,12,16,18,19,20], J = 67 < 68, every carried output holds, two heads have outputs; the carried edge (8,19,3) is pinned, so OneHead stands (s393_outputq). The #14 unsat runs of §392 lacked room | §34.3z³⁹³ (brief run 55; worker vrf396) |
| OutputQJ(2) (OutputQ ∧ J_t = J for every edge atom); hence the §392 NEXT target "outputs + RunJoinEq + closure + heights ⟹ ⊥" | w23, 10-row non-minimal S (s393_outputqj); the min1 form is vacuous at w23 (ej403 NCQ0Jm unsat 1620 s) | §34.3z³⁹³ |
| PlaneCap at every edge atom (PlaneCap∀) | #14: atom 7 has J_7 = J = 66, Q_7 = ⊤, D_7 = 55 (h 4) (s393_planecap_all) | §34.3z³⁹³ |
| FJ and PlaneCapQ with region HT only at the carried edges over t (one run) | #14: atom 7 clean, J F₇-prefixed, F(7,J) = 42 (h 3), Π = 38; other atoms' carried edges pinned (s394_fjpl) | §34.3z³⁹⁴ |
| FJ with region HT only at the other atoms' carried edges | #14: atoms 2, 7 clean, atom 1 pinned at its own edge (14,8,1), F(1,J) = 11 (h 2), Π = 37 (s394_fjpo) | §34.3z³⁹⁴ |
| FJ with region HT only over t and the previous atom (FJprv) | #14: atom 6 window clean on the head side, F(6,J) = 20, h = 4; next atom's carried edge pinned (s395_fjprv) | §34.3z³⁹⁵ |
| HeadGap with region HT only at the other atoms' carried edges (HeadGap-oth); HeadGap-loc, HeadGap-prv | #14: head target 14 ≤ F(1,J) ⊔ 1 (s395_hgoth); loc and prv fail on s394_fjpl and s395_fjprv | §34.3z³⁹⁵ |
| FJ from the hinge outputs at T = J only (FJoutJ) | #14: all carried outputs at J hold, F(7,J) = 8, h = 5 (s395_fjoutj) | §34.3z³⁹⁵ |
| HeadGap with t's carried input cut to its output at J (next atom's region HT kept) | #14: atom 1's own edge pinned, output at J holds, F(1,J) = 29, head target 14 ≤ F(1,J) ⊔ 1 (s396_hgxj) | §34.3z³⁹⁶ |
| WinOutQ(2) | 21-element lattice: t's outputs hold, Q_t < J (low atom), HeadGapQ fails (s397_winoutq_none_k2_abs21; worker ej411, cc413 FIX) | §34.3z³⁹⁷ |
| FJnxt(2), HeadGapQNxt | 22 elements (s397_fjnxt_none_k2_abs22; worker cc411 FJPn FIX) | §34.3z³⁹⁷ |
| QJ, QJloc, PlaneCapQ, FJ, FJoutAll, HeadGap/HeadGapQ at every atom, RunJoinEq | 25 elements, W_PC (s397_qj_wpc_k2_abs25; worker cc408 QJE, FJP FIX) | §34.3z³⁹⁷ |
| OneHead(2) | 26 elements (s397_onehead_none_k2_abs26; worker cc402 OH1 FIX) | §34.3z³⁹⁷ |
| PlaneCapE(2) | 27 and 29 elements, W_PC, J ≠ ⊤, no atom capped (s397_planecape_wpc_k2_abs27, _abs29; worker cc407 PCE FIX) | §34.3z³⁹⁷ |
| SomeQJP, AtMostOneLow, PairHigh, FJhi; SomeNextOutQ with fewer carried HT | brief397/cex/ (brief's cexcheck397 only) | §34.3z³⁹⁷ |
| QChain (the Q_t of the edge atoms form a chain) | 29 elements, W_PC, Q = (24, 26, 23), J = 26; QDom holds there (s398_qchain_wpc_k2_abs29; cc420 QC on lat_N29_H7 and s_62; brief cexcheck397 confirms) | §34.3z³⁹⁸ |
| HighNext via the hinge at T = J (a high atom's next atom sees J as F_{t′}-prefixed) | b397_someqjp_wpc_abs27 (cc416 HJP FIX) | §34.3z³⁹⁸ |
| SomeNextOutQ without region HT | all 72 small lattices (cc418 SNQn) | §34.3z³⁹⁸ |
| QE, QLE, FullDom (a full atom dominates) without region HT | s_61, n = 24 (s399_qe_noht_k2_abs24; brief cexcheck397 confirms) | §34.3z³⁹⁹ |
| QE with region HT only at t's own carried edges | s_61, n = 24 (s400_qeown_k2_abs24; atom 3 clean, J_3 = 19, Q_3 = 22) | §34.3z⁴⁰⁰ |
| F(t,J) ≤ Π without J F_t-prefixed | s393_planecap_all, atom 7: F(7,J) = 17 | §34.3z³⁹⁴ |
| Run-local absorption j₃₁ ≤ F(t₁,Q₁) ⊔ L(j₁₂) (with the head output it closes the run at j₁₂ without J ≠ ⊤) | fails in every real triangle: region-clean J = ⊤ triangles exist (s377_dualab_bcn, s376_linefull) | §34.3z³⁹² (by hand) |
| LineRoute(2) (brief run 58's open step for EdgeJoinStage_2: some internal edge has a flat line λ_c with λ_c ⊔ λ_e ≤ a(λ_c), or a lower cell F(x, λ_c ⊔ λ_e) ≤ x, x ∈ R_1); both routes alone too | ej401b LR, LRa, LRb SAT on gen28 under HU_1 ∧ ⊤ ∉ R_2 (29 s): every join in R_2 only below a(u), u = F(⊥,⊤) = 10; five of six lines not flat. `s401_lineroute_hu1to2_k2_gen28` | §34.3z⁴⁰¹ |
| NCR(2) (no change edge, region HT, no world ⟹ J = ⊤), its hub form, HBC(2) (JTMUB with HB only at change edges) | closure 6 12 9 8 #2: 4-atom square S = [6,7,8,9], region-clean, J = u = 18 < 23 (T_u = 23, resp. 18), HU_0 fails; brief vrf392, worker vrf393 | `s390_ncr_none_k2_c6_2`, `s390_ncrhub_none_k2_c6_2` §34.3z³⁹⁰ |
| Hub forms of the localizations (brief run 54 F2): refuted for RGH, RGC, RGD, JTMb (s381_targetpin_cc, T_u = 61 < 62), RGN (s378, T_u = 61), RGS (b390_rgsh); NOT refuted by their banked models for JT4, RGO (s386_jt4), JTE/JTX/JTLJ, RGM (s386_jte), whose T_u = ⊤ | replay over minimal sets (brief390/runs/replay390_all.txt; samples) | §34.3z³⁹⁰ |
| UJoin(2), ULine(2) in the relaxed world: some edge join (line) lies above u | cc382 UJN SAT 6768 s on closure 7 22 11 20 #18: 5-cycle [8,10,16,15,19], traces 3,4,4,3,3 span v_C (h 2) < u (h 3); vrf382, vrf382w | `s382_ujoin_hu0_k2_c722_18` §34.3z³⁸² |
| FullEJB(2): in the relaxed world, u full ⟹ some edge has a bridge below its join (true on every stored relaxed cycle) | ej382b NCCb SAT 479 s on #18: all-bare 5-cycle [11,19,23,17,18], u = 51 of height 4, full, not flat; vrf382w | `s382_fullejb_hu0_k2_c7_18` §34.3z³⁸² |
| PrefixedJoinBridge(2) (every edge with an F_⊥-prefixed join is non-bare), ULine-bridge(2) (a row with u ≤ λ_c and a bridge below λ_c), TargetPin restricted to hub edges | fixed stored models (brief run 51): six HU_1 models with bare prefixed edges whose join misses u; ULine fails in every stored HU_1 model; `s381_targetpin_hu0_k2_c722_18` | §34.3z³⁸² |
| JFlat(2) (§34.3z⁴⁰²): under HU_1, F(⊥, F(⊥,J)) = ⊥; with it the rung JoinPost0 ∧ JFlat ⟹ JoinStage₂ | four banked HU_1 models on #18, S = [8,9,16,17,18,20,21], J = ⊤ = 62, p = u = 38, F(⊥,38) = 6 (JoinPost0 holds); at J = ⊤ it is §34.3z³⁷⁷'s "u flat"; also on #14 | `s377_limitwitness_k2_c7_18`, `s382_hubbridge_hu1_k2_c7_18`, `s383_bandbridge_hu1_k2_c7_18`, `s384_resflat_hu1_k2_c7_18`, `s403_chaincross1_hu1_k2_c718_14` §34.3z⁴⁰³ |
| ChainCross_1(2) (chain points outside R_1 lie above J; would give J ∈ R_2) | same models: chain 0, 38, 62 with 38 ∉ R_1 (#18); 0, 42, 67 (#14) | as above §34.3z⁴⁰³ |
| JoinPost0 with HT only at atoms ≤ p; only at column J (atoms ≤ J); only at columns ≥ J | exact SAT on #18 (90 s), gen28; stored model | `s403_joinpost0p_hu0_k2_c7_18`, `s403_joinpost0j_hu0_k2_gen28`, `s378_edgejoinbridge_hu0_k2_c7_18` §34.3z⁴⁰³ |
| HU_0 forms of ChainCross_2, JoinStage₃, UStage2, JFlat≠⊤ | exact SAT on gen28 in both encodings | `s403_chaincross_hu0_k2_gen28` §34.3z⁴⁰³ |
| UStage2(2) (§34.3z⁴⁰³: u ∈ R_2 under HU_1 with a cycle), AStage2(2) (u ≤ a(y) for some y ∈ R_1), TraceAStage2(2) (HU_0 + trace HT ⟹ AStage2) | exact SAT on gl_U8_R4_s3 (2567 s): u = 35 of height 5, b(u) = ⊤, no a-route; J = 39 ≠ ⊤, p flat, ChainCross_2 holds. Each held in two encodings on gen28, #18 (no room: no HU_1 model with u ∉ R_2) | `s404_ustage2_hu1_k2_U8R4` §34.3z⁴⁰⁴ |
| FlatOrBridge(2) (u flat or some flat point full); LineU(2), LineJ(2) (a flat line λ_c of S with u, resp. J, below a(λ_c)); every maximal flat point an a-route witness (also with u non-flat, and at height 3) | exact SAT on gen28 (both encodings for FlatOrBridge); the last point of row ⊥'s descent is an atom with a = ⊥ whenever u is non-flat (samples) | `s404_flatorbridge_hu1_k2_gen28`, `s404_lineu_hu1_k2_gen28`, `s404_linej_hu1_k2_gen28`, `s404_maxflat_hu1_k2_gen28` §34.3z⁴⁰⁴ |
| CrossStep_2(2) (x ∈ R_2, J ≰ x ⟹ F(x,J) ∈ R_2 or J ≤ F(x,J)); LineCrossStep_2; CrossStep at column-J post-fixed points | gl_U8_R4_s3: x = 30 ∈ R_2 (a-route), F(30, J = 39) = 46 ∉ R_2, J ≰ 46; ChainCross_2 and JBridge hold there | `s405_crossstep2_hu1_k2_U8R4` §34.3z⁴⁰⁵ |
| JFlat≠⊤ with HT only at the atoms t ≤ p (JFP) | gl_U8_R4_s3: p = 1 an atom, F(⊥,1) = 2, HT fails at the trace atom 2 (held on gen28) | `s406_jfp_hu0_k2_U8R4` §34.3z⁴⁰⁶ |
| JFlat≠⊤ with HT only at atoms ≤ F(⊥,p) (JFQ), or only at atoms ≤ p, ≰ F(⊥,p) (JFR) | gen28 | `s406_jfq_hu0_k2_gen28`, `s406_jfr_hu0_k2_gen28` §34.3z⁴⁰⁶ |
| JFlat_tr, TraceJBridge with no world; JoinPost0_tr with only p ≠ ⊥ in place of HU_0 | gl_U8_R4_s3 (column J flat for TraceJBridge); gen28 for JoinPost0 | `s406_jft_noworld_k2_U8R4`, `s406_jbt_noworld_k2_U8R4`, `s406_jpu_noworld_k2_gen28` §34.3z⁴⁰⁶ |
| JointPrefix(2) (F(t,J) ≤ J for t = ⊥ and every trace atom: the hinge at the common top T = J); JointPrefix_p(2) (trace atoms t ≤ p only) | gl_U8_R4_s3 under HU_0 ∧ trace HT: F(3,J) = 37 ≰ J = 39 (3 ≰ p); closed S with F(3,J) = 35 ≰ J, 3 ≤ p = 13 | `s407_jointprefix_hu0_k2_U8R4`, `s407_jointprefixp_hu0_k2_U8R4` §34.3z⁴⁰⁷ |
| ClosedCover(2) (each row of a closed cycle set entered through a meet atom ≤ p); PPre (F(p,J) ≤ J), JFix (F(p,J) = J) | gl_U8_R4_s3 (row 8's one in-edge meets in 4 ≰ p = 13); PPre/JFix by banked models | `s407_closedcover_hu0_k2_U8R4`; `s403_ustage1_hu1_k2_gen28`, `s404_maxflat_hu1_k2_gen28`, `s405_crossstep2_hu1_k2_U8R4` §34.3z⁴⁰⁷ |
| BJ(2) / FlatCross(2) with HT restricted to a column region (B ≥ J, B = x ⊔ J, B ≤ x, B ≤ x ⊔ J; FlatCross: B ≥ J, B ≤ J) or to one side of the prefixed point x (trace atoms ≤ x, ≰ x, meet atoms of rows ≰ x, atoms below one row) | exact SAT on gen28 or a 48-element lattice; models `s408_zbc/zbm/zbd/zbs/zfc_hu0_k2_gen28`, `s408_zbi_hu0_k2_U8R4`, `s408_zbi/zbu/zfu_hu0_k2_down48` | §34.3z⁴⁰⁸ |
| HingeOut-BJ(2) with the outputs restricted to T ≥ J (= J), T ≥ x (= x), T ≤ x, T ≤ x ⊔ J, or to edges with c ≰ x or p ≰ x | exact SAT on gen28 or down48; `s409_zoj/zox/zol/zos_hu0_k2_gen28`, `s409_zou_hu0_k2_down48` | §34.3z⁴⁰⁹ |
| HingeAllLow(2): hingeTop of every item ≤ J (under HU_0 ∧ HO, S closed) | sm_U7_R2_s13 (56, H 7, w 14): at (14→9, t=4) the hinge top is 54, a coatom ≠ J = 51; HO, OAF, JOut, PJ hold; distributive. Held on gen28, 48, 53 | `s412_alllow_hu0ho_closed_k2_g56` §34.3z⁴¹² |
| HingePJ(2): F(⊥,J) ≤ J (same world) | sm_U7_R2_s13: every row steps from ⊤ to a coatom other than J; PHub and RowFloor hold | `s412_pj_hu0ho_closed_k2_g56` §34.3z⁴¹² |
| AtomPJ(2) (F(t,J) ≤ J at some item atom), JPre (at every item atom), AOut (c ≤ F(t, λ_p ⊔ λ_c) ⊔ t) | AtomPJ at 56; JPre in `s407_jointprefixp` (closed) at (6→12, 3); AOut in `s401_topbandw`, `s407_closedcover` (closed), `s407_jointprefixp` | `s412_atompj_hu0ho_closed_k2_g56` §34.3z⁴¹² |
| RowCross(2), EdgeCross(2) (a row's descent step crosses J; at every item a step from above λ_p ⊔ λ_c to below J) | gl_U8_R4_s3, closed, HO | `s412_rowcross_*`, `s412_edgecross_*` §34.3z⁴¹² |
| OAF-BJ(2): HU_0 ∧ no closed sub-cycle over one atom ⟹ J ≤ b(J) | gl_U8_R4_s3 (held on gen28): source row 8, x = 32, HO fails at two items | `s410_oafbj_hu0_k2_U8R4` §34.3z⁴¹⁰ |
| JOut ∧ OAF ⟹ BJ on a non-closed S (and JOut-BJ) | gl_U8_R4_s3: closed 5-cycle plus source row 10, the only row escaping x = 46; JOut-BJ also `s409_zoj` and ej410 ZQn on all three lattices | `s410_joutoaf_hu0_k2_U8R4` §34.3z⁴¹⁰ |
| TopJoin with HU_0 in place of HU_1 (no trace HT) | gl_U8_R2_s1_down48: J = ⊤, ⊤ ∉ R_2, HT fails at trace atoms 4, 5 (so the J = ⊤ branch has room under HU_0) | `s407_topjoin_hu0_k2_down48` §34.3z⁴⁰⁷ |
Moot because their only payoff is proved (§34.3z³⁴⁴): FeedChain, bq, S, MinLevelW(k ≥ 2), EntryCert, D1, A3, DLGood,
ExactlyOne, DPartner, DepthExchange. BlockedLine (§34.3z³⁵⁷) was MCc's decisive step, and MCc is refuted. D1 (§34.3z³⁶²) is
superseded by D1′ and then D1″.

### 2d. Unverified [U]

- Flat/full anatomy, samples only (§34.3z³⁷⁸, `direct378/anat378*.py`, then 14 banked k = 2 HU_1 cycle models, 17 with
  §34.3z³⁸⁰'s): the maximal flat points and the minimal full points are mostly but not all bridges; edge joins have
  height 4–5 and are all full (JoinFull, no payoff). "Every element of height ≥ k + 2 is full" (HighFull) is refuted
  exactly on #18 (`s380_highfull_k2_c7_18`, §34.3z³⁸⁰). "F(⊥, ⊤) is a bridge" holds in every banked HU_1 model but
  `s377_limitwitness_k2_c7_18` and `s382_hubbridge_hu1_k2_c7_18`; in both, u is full and not flat (§34.3z³⁷⁷'s "dual …
  flat" means "u is flat" fails there; u full is FullU, now in 2b).
- Residue anatomy, samples only (§34.3z³⁸³): every banked HU_1 cycle model with u not flat (s377_limitwitness,
  s382_hubbridge, s383_bandbridge) has five or more bridge lines; every banked HU_1 refutation of "some line is a bridge"
  has u flat. That split is ResLine(2) (2b).
- **TraceFull(2)** (§34.3z³⁸², second encoding §34.3z³⁸³): under HU_1 the traces c ⊓ u of every cycle span u. ej382f
  NCCf unsat on #18 (5636 s), cc383 TRF unsat on #18 (3307 s); mutant HU_0 alone SAT in both (67 s, 299 s). Two
  encodings on #18 (moves to 2b). With it, UJoin and VJoin coincide under HU_1.
- Hub anatomy, samples only (brief run 51): h(u) = 3 and column-⊤ ascent 2 in every stored HU_1 model; in the stored
  relaxed models u full went with EJB (refuted exactly: FullEJB, 2c); most bare joins in relaxed all-bare models are
  prefixed (brief380's "bare edges … at non-prefixed joins" must not be read as "bare joins are non-prefixed"), and every
  edge whose join contains u is prefixed (`prefixed_of_hub_le`).
- HingePin(2) (§34.3z³⁸⁰) is refuted (§34.3z³⁸¹); its two-orientation form HingeSide(2) is in 2b.
- Hinge anatomy, samples only (§34.3z³⁸¹, `direct381/anat381.py`): on all-bare meet-⊥ cycles F(⊥, w) = e at a hinge
  column occurs only at height-5 joins; at tight (height-4) joins the hinge value is always an atom.
- Pin anatomy (§34.3z³⁸⁰, `verdict380/anat380h.py`, five HU_0 all-bare models): "every pin (atom a, column B,
  F(a,B) ≤ a) has a = F(⊥, B)" and "a ≤ F(⊥,⊤)" are now theorems under HT at ⊥ (`pin_eq_botImage`, `pin_le_hub`,
  §34.3z³⁸²). Samples only: every target pin sits at a hinge column w of
  `hingeK_gen_w` with L₀ = λ_e, s = ⊥ (λ_e ≤ w ≤ J, h w ≥ 4, F(⊥,w) ≤ λ_e); every such hinge column has F(⊥,w) an atom
  below e.

- Bi-fixed anatomy, samples only (§34.3z³⁷⁷, brief377 bankreplay377 on the 19 banked HU cycle models): b ⊤ = ⊤ in all;
  row ⊥'s descent has length 2 in all (exact search on #18 reaches 3, s377_limitwitness); the least F_t-prefixed
  element above the lines is ⊤ in all (PrefixTop, silent); meet ⊥; at k = 3, F(⊥, ⊤) not full in 4/9.

- PeakSink anatomy, samples only (§34.3z³⁷³, `verdict373/dom373.py` on 29 stored LH cycle instances, lengths 5–6): exactly
  two PEAKs in every sampled cycle (false in general: `s374_linegap_k2_c7_18` has three), domination peaks = PEAKs, #SINK ≥ 1; the two peaks share one third point p and D = p where
  printed (brief). D-rows occur in exact models (closure 7 14 10 20 #0, length 6), so "no row lies below D" (§34.3z³⁷²,
  psi372) is false in general. "The same hinge point in both orientations" is a theorem for non-D rows (`le_of_two_points`).
- **AbsGapTwo(2)** (closed prefixed lines, HU_1, no landing structure): brief hu370 only, 0/11 open configurations, mutant 11/11 (§34.3z³⁷⁰).
- §34.3z³⁷⁹'s "edges without a join-bridge have a height-4 join with exactly three height-3 points below" fails in
  `s379_edgejoinline_hu1_k2_c718_14` itself (four) and in `s380_talljoin_k2_c718_14` (height-5 join, seven points).
- Samples (§34.3z³⁷¹): HT witnesses at triples are adjacent-line joins at run ends; every single-witness form is refuted exactly (AllFlat, PenultTriple, EndJoin, StartJoin, EitherJoin).
- **EdgeFull(3)** (under HU_2 every chordless meet-⊥ cycle has all edge meets of height 2): replay of 11 stored cycles only; one exact run owed (§34.3z³⁷⁰).
- Anatomy, samples only (§34.3z³⁷⁰, `verdict370/flat370.py`, five depth-2 M3 models at k = 2, 3): no free edge; runs of length 1 plus one or two of length 2; HT fails exactly at the triples; **every cycle line is flat over t** (F(t, λ_c) ≤ t; the log says = t, §34.3z³⁷³ correction). Suggests AllFlat and TripleExists.

- **BridgeLand(3)**, **FullLand(3)**: one encoding (ex47) on #11 and #18 (§34.3z³⁶⁶).
- Bridge anatomy, samples only (§34.3z³⁶⁶): bridges below landings sit under landings of cycle rows; F(c, r) is ⊥ or an atom for cycle rows c with r ≤ λ_c; no cycle descent passes through a bridge.
- HighStage(3) and ASide(3): one encoding on one lattice (§34.3z³⁶²).
- TopBand(3) on #18: one encoding (§34.3z³⁶⁴).
- EdgeMCcK at k = 3, depth 2: one encoding (§34.3z³⁶⁰).
- C1(3) full world on #11: ex5 only (§34.3z³⁶¹), but implied by StageC1(3) (two encodings).
- SinkCell anatomy, SKr and SKf: one encoding (§34.3z³⁵⁵).
- Anatomy, samples only:
  - (§34.3z³⁶⁴) In every cycle model under HU_2, ⊤ enters R_2 as a(r) with r ∈ R_1, F(⊥, r) = ⊥ and F(r, ⊤) = ⊤.
  - (§34.3z³⁶²) In four stored k = 3 cycle models, r ∈ R_1 with F r ⊤ = ⊤.
  - NB: 0/324 samples (§34.3z³⁶²), superseded by D2.
- Other samples:
  - P0 of the rounded interval: 333 rows (§34.3z³⁴⁵).
  - CutTransfer under F(g, ⊤) ≤ w: 1187 cuts (§34.3z³⁴⁸), superseded by `good_restrict_phi`.
  - Late-element producers (§34.3z³⁵²).
  - Counting invariants: none found (§34.3z³⁵³).
  - The virtual top row J (programme C): refuted on samples only and unbanked (§34.3z³⁵¹).

## 3. Implication ladder (top → open rungs)

**§34.3z⁴¹⁵: every rung on the column of J (BJ and the bridges, JoinPost0/JoinPost, JoinStage₂, ChainCross_2, JFlat, PJ, FlatCross, HingeJOut, the target HingeOut-BJ_closed) is refuted at 72 (`s415_*`, §2c).** The routes into C1 (world) that survive are EdgeJoinStage_2(2) (with ARoute(2) and HubRoute ⟸ LineHub below it), EntryC1(2), AHC1(2), StageTight(2) and JoinStage₃(2) (untestable at 72: R_3 = L in every model); the J = ⊤ branch (TopJoin, UStage2⊤) is untouched. Read every arrow below through J as dead.

```
CutMaps F, ∀F, edge-height ≤ H                                   [O at H=6; P ≤5 with bv_decide]
 ⟸ RestartGood ∀k              [P cutMaps_of_restartGood]
 ⟸ BackGood1 ∀k                [P restartGood_of_backGood1]   (k=0,1: P backGood1At_zero, backGood1_one_all)
 ⟸ ResGood(k) ∀k≥2, residue    [P backGood1_all_of_diagFree, cutMaps_all_of_diagFree]          [O, 2 enc §³⁴⁴]
     (bi-fixed world: the residue may assume b ⊤ = ⊤ [P cutMaps_all_of_diagFree_bTop, §³⁷⁷] and a ⊥ = ⊥
      [P a_bot_of_diagFree]; so every rung below may be proved there)
     ResGood ⟺ CellK [P isGood_iff_cellK] ⟺ ExitCell [P isGood_iff_exitCell]
             ⟺ PhiCert [P good_of_phiCert + phiCert_of_resGood_ohBelow/_le_four]
             ⟺ rise ∨ b(λ_q)=q [P isGood_iff_feeder_ohBelow] ⟺ raise cell [P isGood_iff_raiseCell]   [N]
             ⟸ CertAtomK [P good_of_certAtomK] ⟸ CKox ⟺ CKmox [P certK_up]       (asks more; set aside)
             ⟸ ViolK on L [P envViol_goodK_ohBelow]; existence = SelfDip         [R s348_selfdip_*]
             ⟸ Φ-cut induction [P good_restrict_phi, restriction lemmas]; no-cut case = PhiCert   [collapses]
             ⟸ XSecondLine [P good_of_secondLine_ohBelow]                        [R s361_xsecondline_k2]
     ResGood ⟸ C2 SinkCert [p §³⁵³]                                             [O, 2 enc]
       C2 ⟸ ExitUpExists ∧ C1 ∧ SinkCell [p, finite L; trichotomy P exitUp_trichotomy_ohBelow]
         ExitUpExists                  [V: ResGood ⟹ it, P exitRow_of_good]
         SinkCell (riser ∨ fed sink)   [O; neither disjunct alone, ex4 §³⁵⁵]
         C1 (world)                    [O; §⁴¹⁷: k = 2 holds in 2 enc (bk417, enc417) on 72, 84, 92, 96 with power; both 128 by implication via CGS §⁴²⁵]
           ⟸ GfpStage(2): HU_1 ∧ cycle ⟹ ∃ s ∈ R_2 with a point of height ≥ 4 below a(s)  [P c1World_of_gfpStage; ⟹ AHC1(2) P ahc1_of_gfpStage; ⟸ CGS, FlatGfp(2) P; §⁴²⁵]
           triangles                   [P noTriangleK_world]
           depth 1                     [P noCycleK_world]
           ⟸ MeetCycle                [P noCycleK_world_of_meetCycle; MeetCycle R]
           ⟸ MCcK                     [P noCycleK_world_of_mcc; MCcK R s359_mcc_k2_h6]
           ⟸ LMCcK                    [P noCycleK_world_of_lmcc; R k=2 (global HT_1) s374_stagec1, R k=3 s360_lmcc_k3_h6]
           ⟸ EdgeMCcK ∧ DepthBound    [P noCycleK_world_of_edge; EdgeMCcK R k=2 s374_stagec1; DepthBound O (free at k=2)]
           ⟸ CycCover + noCycleK_world (HT read locally)  [p §³⁵⁵/³⁵⁷; CycCover O k=2, R k=3 HT-only]
           ⟸ StageC1(k)               [p: the world gives HT on R_k ⊇ R_{k−1} (tbK)]          [R k=2 s374_stagec1_k2_c7_18; O k=3]
               depth 1, triangles      [P noCycleK_cover_stage_ohBelow, noTriangleK_stage_ohBelow; NB = D2 P nb_of_ohBelow]
           ⟸ StageTight(k): R_{k+1} tight ⟹ no cycle   [trivial]   (= the three clauses of tight_succ_iff)
               [§⁴¹⁷: at k = 2 equal to C1 (world), P c1World_iff_stageTight_two: pointless rung]
               [O, k=2: gen28 2 enc (cc8b RT3, ej401 T3_3); mutant StageC1⁺ R]
               ⟸ EntryC1(k): EH_k (R_k of height ≤ k+1) ⟹ no cycle, no HT  [P c1World_of_entryC1, §⁴⁰¹]   [O; see §2b]
               ⟸ AHC1(k): TK_k ∧ AH_k ⟹ no cycle  [P c1World_of_ahc1, §⁴⁰¹; ⟸ TopBandW P topBandW_hyp_of_ahc1]   [O; see §2b]
               ⟸ StageC1⁺(k): TK_k ⟹ no cycle  [P tight_succ_iff]   [R k=2 §⁴⁰¹ s401_stagec1p_k2_gen28, s401_stagec1p_k2_U8R4]
                   ⟸ TopStageK(k): TK_{k−1} ∧ ⊤ ∉ R_k  [P topStageK_hyp_of_tk]   [R k=2 s401_topbandk_k2_gen28]
                       ⟸ TopBandK(k)  [P topBandK_hyp_of_topStageK_hyp]   [R k=2]
           ⟸ EdgeJoinStage_{k+1}(k): under HU_{k−1} every cycle set has an edge whose line join lies in R_{k+1}
               [P c1World_of_edgeJoinStage (hu_of_world + sup_not_mem_world), §⁴⁰¹]
               ⟸ JoinStage₃(2): J = ⋁_{c∈S} λ_c ∈ R_3  [P c1World_of_joinStage3, §⁴⁰³]
                  ⟸ ChainCross_2(2): column-J chain points ∉ R_2 lie above J  [P mem_succ_of_chainCross; C1 directly:
                     c1World_of_chainCross]  [O, 2 enc #18, 1 enc #14 (power); HU_0 form R s403_chaincross_hu0_k2_gen28]
                     ⟸ ~~CrossStep: x ∈ R_2, J ≰ x ⟹ F(x,J) ∈ R_2 or J ≤ F(x,J)~~  [P chainCross_of_crossStep]  [R §⁴⁰⁵
                        s405_crossstep2_hu1_k2_U8R4]; on chain points only it is ChainCross itself (crossStep_iff_chain)
                     ⟸ JoinStage₂ ∧ JoinPost0  [P chainCross_of_joinStage_post, §⁴⁰⁵]
                     ⟸ JoinPost0(2) ∧ PStage2 (p = F(⊥,J) ∈ R_2)  [P chainCross_of_joinPost_stage]
                        PStage2 ⟸ ~~UStage2(2): u ∈ R_2~~  [P botImage_mem_of_hub_mem]  [R §⁴⁰⁴ s404_ustage2_hu1_k2_U8R4;
                           also its a-route AStage2 and TraceAStage2]
                        PStage2 ⟸ JFlat≠⊤(2) ∧ UStage2⊤(2) (u ∈ R_2 when J = ⊤)  [P pStage2_of_split]  [JFlat≠⊤ O, 2 enc U8R4,
                           1 enc U8R2 (#18 vacuous); UStage2⊤: room and 2 enc, §⁴³¹]
                        PStage2 ⟸ JFlat≠⊤ ∧ TopJoin(2) (⊤ ∈ R_2 when J = ⊤)  [P pStage2_of_topJoin]  [TopJoin R bank, §⁴³¹]
                        PStage2 ⟸ JoinStage₂  [P pStage_of_joinStage, §⁴⁰⁵]
                     ⟸ JoinPost0 ∧ JFlat≠⊤ ∧ UStage2⊤  [P chainCross_of_split, §⁴⁰⁴]
                        PStage2 ⟸ F(⊥, b p) = ⊥  [P mem_two_of_b_flat]
                        JoinPost0 ⟸ JoinPost0_tr (HU_0 + HT at atoms below rows of S)  [O, 2 enc gen28, #18]
                  ⟸ JoinPost ∧ UStage2  [P mem_three_of_hubPost_stage]  [UStage2 R §⁴⁰⁴]
               ⟸ EdgeJoinStage_k(k): ... in R_k  [P c1World_of_edgeJoinStage_k; ⟹ "HU_{k−1} ∧ EH_k ⟹ no cycle"
                  P entryC1_of_edgeJoinStage]   [O, the lead of §⁴⁰¹; see §2b]   HT-free and HU_0 forms
                  [R s401_ejs2_noworld_k2_U8R4, s401_ejs2_hu0_k2_U8R4]
                  ⟸ ARoute(2): some internal join in ↓(R_1 ∪ a(R_1))  [P mem_succ_of_a]  [O, 2 enc gen28, U8R4, 72; #18]
                     ARoute ⟹ FlatGfp(2) [P noCycle_of_aRoute_ah, §⁴¹⁷]; for every edge [R s417_arouteall_*]
                  ⟸ JoinStage₂(2): J = ⋁ λ_c ∈ R_2  [P mem_two_of_le_joinPost]  [O, 2 enc gen28, U8R4]
                     ⟸ JBridge(2): a flat y with J ≤ F(y,J)  [P mem_two_of_joinBridge; C1: c1World_of_joinBridge]  [O, 2 enc
                        gen28, U8R4, U8R2, power]
                        ⟸ TraceJBridge(2): HU_0 ∧ trace HT ⟹ JBridge  [P traceHyp_of_hu1]  [O, 2 enc gen28, U8R4, U8R2, down48; calibrated mutant SAT §⁴⁰⁷]
                        J ≠ ⊤: ⟸ BJ(2) ∧ FlatCross(2)  [P joinBridge_of_bJ_flatCross]  [O, 2 enc U8R4; down48 vacuous at J ≠ ⊤, §⁴¹⁰]
                           BJ ⟸ JoinPost0 [P le_bJ_of_joinPost]; FlatCross ⟸ JoinPost0 ∧ JFlat [P flatCross_of_joinPost_flat]
                           BJ ⟸ EdgeBJ (HT at edge-meet atoms) ⟸ HingeOut-BJ (HO) [P hingeK_U]; HO ⟺ one output at
                              hingeTop [P hingeOut_iff_top]
                           HingeOut-BJ_closed ⟸ HingeJOut ∧ HingePJ ∧ OAF (≤ 2 atoms per row, meet atoms on edges:
                              distributive) [P rows_le_of_jout_closed; glue by hand §⁴¹⁰]; OAF ⟸ HO [P noClosedCycle_of_hingeOut];
                              HingeJOut ⟸ HingeAllLow [P jout_of_low]
                              HingeAllLow, HingePJ under HU_0 ∧ HO [R s412_alllow, s412_pj at 56]: that route is pointless
                              HingeOut-BJ_closed ⟸ HingeJOut ∧ PHub ∧ OAF [P le_bJ_of_jout_phub]; PHub ⟸ HU_0 ∧ RowFloor
                                 [P phub_of_rowFloor]; RowFloor for F ⟸ RowFloor for F♯ [P rowFloor_of_le, fsharp_reduction]
                              HingeJOut under HU_0 ∧ HO [O, 2 enc gen28, U8R4, U8R2, s13 (56); HOtop mutant SAT]
                              RowFloor under HU_0 ∧ HO ∧ closed [O, 2 enc U8R4, U8R2, s13; mutants SAT]
                              RowFloor ⟸ EdgeFloor ⟸ AdjFloor [P rowFloor_of_edgeFloor; AdjFloor ⟹ EdgeFloor trivial]
                              EdgeFloor, AdjFloor under HU_0 ∧ HO ∧ closed [O, 2 enc U8R4, U8R2, s13; mutants SAT]
                              PredFloor, OwnFloor, incident-edge floor [R s412_alllow rows 9, 14]
                              AdjFloor / EdgeFloor from outputs near c, or away from c, ± OAF, or OAF alone
                                 [R s414_adjfloor_honb, s414_edgefloor_oaf_hoco, s414_edgefloor_oaf]
                              J = ⊤ branch of HingeOut-BJ_closed [P top_le_bTop_of_hingeOut_closed, given meet atoms on
                                 edges and ≤ 2 atoms per row]
                              HingeJOut with HO only near the item (own, same atom, same target, next edge, + OAF, closed,
                                 PJ) [R s411_nextoaf, s411_localoaf]: HingeJOut uses outputs at far edges over other atoms
                              ⟸ JOutClosed-BJ (HU_0 ∧ JOut ∧ closed) [O, 2 enc gen28, U8R4; 1 enc U8R2]
                              OAF-BJ, JOut ∧ OAF (not closed) [R s410_oafbj, s410_joutoaf]
                        on closed cycle sets suffices [P exists_closed_subcycle; finite corollary not formalized]
                        J = ⊤ half: TopJoin_tr (HU_0 ∧ trace HT ⟹ ⊤ ∈ R_2) [O; HU_0 form R s407_topjoin_hu0_k2_down48]
                        J ≠ ⊤: ⟸ JoinPost0 ∧ JFlat≠⊤  [P joinBridge_of_joinPost_flat]   J = ⊤: = flat full row = TopJoin (u ≠ ⊥)
                        [P top_mem_two_iff_bridge]
                     ⟸ ~~JoinPost0(2) ∧ JFlat(2)~~  [P mem_two_of_joinPost]  [JFlat R §⁴⁰³, s377_limitwitness_k2_c7_18:
                        J = ⊤, F(⊥,p) ≠ ⊥; ChainCross_1 R by the same models]
                     JoinPost0 ⟹ JoinPost (J ≤ F(u,J)) ⟹ LineHub ⟹ HubRoute  [O, §2b]
                  ~~LineRoute(2)~~ (the edge's own flat line or a lower cell)  [R s401_lineroute_hu1to2_k2_gen28]
                  ~~FlatBelow_TO2(2)~~ (flat y ≤ j ≤ a(y), under ⊤ ∉ R_2) ⟹ ARoute  [R §⁴¹⁷ s417_flatbelow_to2_hu1_k2_U7R3;
                     unconditional form R s416_lineroute_hu1_k2_U7R3]
           ⟸ CycleGfpStage(2): every simple cycle has y ∈ R_2 with J_C ≤ a(y)  [P c1World_of_cycleGfpStage §⁴²⁰;
               O, 2 enc 72–128, power at 72, 96, 128, §⁴²⁰]; seed: J_C ≤ a(s_C) [P cycleAtom_gfp_dist]
               ⟸ CycleGfpARoute(2): flat z with J_C ≤ a(z) or ≤ a(a(z)) [O, 2 enc 72, 96, 128, power at all three,
                  §⁴²¹]   ~~CycleGfpBRoute~~ (b-route only) [R s421_cgbroute_hu1_k2_U7R3]   ~~DomRoute~~ [collapses at J_C = ⊤; R s423_dma_*]
                  ⟸ **HJDa**: flat z, y = a(z), y ≤ F(y,T_y), J_C ≤ y ⊔ ⋁{b1 : atom edge, lines ≤ T_y, m ⊔ F(m,T_y) ≤ F(y,T_y)}
                     [P cga_of_hingeCoverD, HingeDom.lean; O, 2 enc (enc425w / bk425) 72, 84, 92, 96, both 128, power at all (mutant y = z flat); §⁴²⁵]
                     ⟸ **HDX**: z maximal flat with z ≤ a(z), J_C ≤ a(z) ⊔ ⋁{c_{i+1} : m_i ⊔ F(m_i,T) ≤ F(a z,T)} (cycle edges only; D1 automatic P diag_of_rise)
                        [O, 2 enc (enc426 / bk427) 72, 84, 92, 96, both 128, power via HDF/HJDF; §⁴²⁶, §⁴²⁷; P cga_of_hingeCoverD_rise drops D1]   ~~each missing row via its own atom (HXM)~~ [R s423_dma_* stored; §⁴²⁷]
                     ⟹ **TY**: rising flat z, J_C ⊔ a z ≤ F(a z, T_{a z}) (⟺ T_{a z} fixed, P ty_iff_fixed) [P HDX ⟹ TY ty_of_hingeCoverD; TY ⟹ rising CGA le_a_of_ty; untestable on the corpus; §⁴²⁸]
                     on J_C = ⊤: HDX ⟺ some rising maximal flat z with F(a z,⊤) = ⊤; HJDa ⟺ **TopCore** (some flat z, F(a z,⊤) = ⊤) [P c1World_of_topCore; §⁴²⁸]
                        ⟸ **TopCore_tr** (= TopCore under HU_1 on the corpus: every atom is a trace atom on these distributive lattices, §⁴³¹): HU_0 ∧ HT at every trace atom ⟹ TopCore [O, 2 enc (enc429t / bk429) 72, 96, 128 (2⁷ cubes), power: HU_0 alone fails at all three; §⁴²⁹]
                        (vacuous on 84, 92, gl_U8_R6_s7: no J_C = ⊤ cycle)   ~~XT alone~~ [R s429_topcore_xt_k2_U7R8]   ~~HU_0 + edge-atom HT~~ [R s429_topcore_hu0xe_k2_U7R3]   normal form [P topCore_iff_post; cover form topCore_iff_cover_hub §⁴³¹]
                        side fact **UF**: HU_0 ∧ HT at the edge atoms below u ⟹ F(F(⊥,⊤),⊤) = ⊤ on J_C = ⊤ [P uf_of_cycle / uf_of_cycle_hu, HubUF.lean §⁴³¹; uf_of_cycle_hubXE, HubAtom.lean §⁴³³ (2 enc §⁴³⁰); fails off ⊤]
                        UF ∧ u ≤ a(z) ⟹ TopCore at z [P topCore_of_hub]   ~~AU: some flat z, u ≤ a(z)~~ [R stored s423_hc2_*, s425_hj2a_*]   ~~h(u) = 4~~ [R s430_u4_hu1_k2_U7R3]
                     on J_C = ⊤: C1 (world) ⟸ **UStage2⊤** (HU_1 ⟹ u = F(⊥,⊤) ∈ R_2) [P c1World_of_uStage2top (UF inside); §⁴³¹]
                        ⟸ **HubStage_d**: HU_0 ∧ edge-atom HT ∧ (d = F(⊥,u) an atom ⟹ HT at d) ⟹ u ∈ R_2 [O, 4 enc (enc431w / bk431w; brief E1 / E2)
                           72, 96, 2⁷ (5 cubes); power: b-route only fails 72, 96 (HU_1 models), drop XDA fails cube A9 (both enc); §⁴³¹]
                           under XDA with h(u) ≥ 4 the pin F(d,u) ≤ d never holds (HT at d, B = u): the pin lemma hub_mem_two_of_pin does not apply
                        ⟸ **HubStage_R**: the same with HT at d only on the columns B (h(B) ≥ 4) above λ_c for a σ-row c ∋ d (XDR; XDA ⊋ XDL ⊋ XDR strictly) [O, 4 enc (enc433w / bk433w; brief enc433 ×2 with XDL)
                           72, 96, 2⁷ (5 cubes); power on 2⁷ only: HubStage_e and ~~HubStage_T (HT at d at the column ⊤ only)~~ [R s433_hubstage_xdt_hu0xe_k2_U7R5_A9, _A9b] fail there; HubStage_e holds at 96, so 96 is silent on the localization; §⁴³³]
                        ⟸ **HubStage_2**: XDR imposed only when d lies in two distinct σ-rows [O, 2 enc (enc434 / bk434) 72, 96, 2⁷ (5 cubes); power on 2⁷ only; strictly stronger than HubStage_R (s429_topcore_hu0xe_k2_U7R3); §⁴³⁴]
                        ⟸ **HubStage_H2**: the HT at d only on the hinge regions λ_c ≤ B ≤ hingeTop(d, λ_c, λ_p) (p the σ-predecessor of c ∋ d), when d lies in two σ-rows [O, 2 enc (enc435 / bk435) 72, 96, 2⁷; power on 2⁷; strictly stronger than HubStage_2 (brief433 m_S72a, §⁴³⁶); §⁴³⁵]
                           in a counterexample d is not an edge atom (XE) and the rows through d are pairwise non-adjacent; at a pin F(⊥,B) = d = F(d,B) (HU_0)
                           hingeK_U's b-form blocked at s = d (λ_p not closed for d; λ_c ⊓ λ_c′ = d of height 1), but the hinge itself applies: hingePoint / hingeOut_row / hingeOut_cycle give ψ with d < ψ ≤ λ_c, ψ ≤ F(d, U_c) ⊔ d [P HingeOut.lean §⁴³⁶]; closure of λ_p for d is not a world property (5/34 stored)
                        ⟸ **HubStage_HO**: HO2 = [d an atom in two σ-rows ⟹ λ_c ⊓ F(d, U_c) ≰ d at every σ-row c ∋ d], U_c = hingeTop(d, λ_c, λ_p) [O, 4 enc (enc436w / bk436w; brief enc436 ×1 + audits) 72, 96, 2⁷; power on 2⁷ (HubStage_e/T/E/O, HOT fail); strictly stronger than HubStage_H2 (m_s72_HO2XHN); payoff P c1World_of_hubStageHO; §⁴³⁶]
                           ~~HubUc: a routing flat z ≤ some U_c~~ [R 72, s437_hubuc_hu1_k2_U7R3, HU_1 model, §⁴³⁷]   ~~HubFd: z ≤ F(d,U_c)~~ [R, same]   ~~z ≥ an output x, z ≥ d ⊔ x, z = ⋁outputs ⊔ d~~ [R by s423_ajd_hu1_k2_U7R3]   U_c differs across the rows through d (all 23 stored)
                           ~~HOT (output at ⊤), HOS, HOE, HP2, HTU, SEPB, CLP~~ [R by bank models, brief436/cex/refutations436.json; HOT replayed 12/12]   HubStage_HOW collapses onto HubStage_HO   pin_of_noOut_row [P]
                           XDR ⟺ XDR on the height-4 columns (F(d,·) monotone); ~~HubStage_E / HubStage_O: HT at d at the edge columns λ_c ⊔ λ_e only~~ [R s434_hubstage_xde_*, s434_hubstage_xdo_*]
                        ~~HAS_e: HU_0 ∧ XE ⟹ some y ∈ R_2 above the edge atoms below u~~ [R s433_hubatomstage_hu0xe_k2_U7R5_A9]   HAS (under HU_1) ⟹ C1 (world) [P c1World_of_hubAtomStage, no UF needed]   ~~HubBelow: a routing flat z ≤ u~~ [R s433_hubbelow_hu1_k2_U7R8]
                        ⟸ **EGS⊤_XE** (EdgeGfpStage, brief run 73): J_C = ⊤, HT at the edge atoms ⟹ some σ-edge c → e and y ∈ R_2 with λ_c ⊔ λ_e ≤ a(y) [O, 2 enc (enc438 / bk438w) 72, 96, 2⁷; power 72 and 2⁷; payoff P c1World_of_edgeGfpStageXE; hypothesis weaker than HubStage_HO's, which it dominates as a target; §⁴³⁸]
                        ⟸ **EGS_HU0XE on every cycle** (any J_C): HU_0 ∧ XE ⟹ EGS [O, 2 enc (bk438z/u / enc438) 72, 84, 92, 96, 128; power on J_C ≠ ⊤ at 72, 96, 128 and on J_C = ⊤ at 72; 84, 92 silent; J_C ≠ ⊤ on 2⁷ not run; payoff P c1World_of_edgeGfpStageHU0XE_all: C1 (world) at k = 2 on BOTH branches; §⁴³⁸]
                           ⟸ **EGA_HU0XE**: every σ-edge c → e has y ∈ R_2 with λ_c ⊔ λ_e ≤ a(y) [O, 2 enc (bk439 / enc438) 72, 84, 92, 96, 128; power 72, 96, 128; §⁴³⁹]   ~~EGA with HT only at the edge's own atom / own and neighbouring atoms / single edge without a cycle~~ [R 72, s440_*]   ~~a-route only~~ [R 72, s439_egs_aroute_*]   ~~witness in [m, λ_c ⊔ λ_e]~~ [R 72, s439_egs_interval_*]
                           ~~EGS_XE on every cycle~~ [R 84, 92 on J_C ≠ ⊤, s438_egs_xe_anyjc_*]   ~~EGS world-free~~ [R 72]   ~~EG-flat (y ∈ R_1)~~ [R, mutant]   CGS⊤ ⟺ hub cover (cgsTop_iff_hubCover) [P]
                        payoff gap: c1World_of_cycleGfpStage uses only two distinct lines below a(y), y ∈ R_2; every J_C = ⊤ rung asks ⊤ ≤ a(y) (filled by EdgeGfpStage, §⁴³⁸)
                        ~~HubStage_e (no HT at d)~~ [R s431_hubstage_hu0xe_k2_U7R5_*]   ~~TopCore_d (TopCore from HU_0 + XE + HT at d)~~ [R s431_topcore_d_hu0xe_k2_U7R5_B]
                        ~~HubOrCore, TopCore_XD~~ [R s431_huborcore_*]   ~~b-route at u alone~~ [R s431_bu_hu1_k2_U7R3, _U7R8]
                        ~~HubInt: a routing flat z with d ≤ z ≤ u~~ [R s432_hubint_hu1_k2_U7R8, _U7R8b, _U7R5_B; §⁴³²]   ~~either route alone inside [d, u]; every maximal flat z in [d, u]~~ [R s432_hibroute_*, stored s423_*, s425_hj2a_*]
                        **CGS⊤_e** (P2): HU_0 ∧ edge-atom HT ⟹ some y ∈ R_2 with F(y,⊤) = ⊤ [O, 2 enc 72, 96, cube B′ (1 enc other cubes); ~~XE alone~~ R s431_cgstop_xe_k2_U7R8]
                     canonical columns: ~~JointDom (T* = jointBound)~~ [R s428_jsa_* 128]  ~~JBridge-A (J_C)~~ [R s428_jpa_* 72, 96, 128]  ~~AU, AUR~~ [R s428_au*_* 72]   ~~every (rising) maximal flat z~~ [R s426_hdu_*, s426_hdw_*]   ~~every atom dominated~~ [R s423_dma_* stored]
                  ⟸ RowGfp(2) ⟸ FlatRowGfp(2) ⟸ LineGfpRow(2) (anatomy: no lemma consumes the extra conjunct): a witness z with λ_c ≤ a(z), c a flat row of C
                     [O, 2 enc 72, 96, 128, power at all three; §⁴²²]; named z (a row, below/above a row, ≤ s_C, above both atoms of c) [R §⁴²²]
               ⟸ HJ2 = HingeCoverStage-X(2): y ∈ R_2, y ≤ F(y, J_C ⊔ y), J_C ≤ y ⊔ ⋁{b1 : row-graph edge, atom ≤ y, lines ≤ J_C ⊔ y}
                  [P cgs_of_hingeCoverX, c1World_of_hingeCoverX_land (unconditional, §⁴²⁴); O, 2 enc 72, 96, both 128 (gl_U7_R5_s5 by symmetry cubes §⁴²⁵), power; §⁴²³]
                  ⟸ ~~HJ2A / HJ2AT~~ (y ≤ a(z), z flat) [R s425_hj2a_*]   ⟹ HJ2T ⟹ HJD-stage (any y ∈ R_2, dominated cover) [P hingeCoverX_of_T, dom_of_le; c1World_of_hingeCoverD_land]
                  normal form: HJ2 ⟺ some generator g of R_2 has diagHull(g) a witness [P hingeCoverX_gen, §⁴²⁵]
                  ⟸ ~~HC2~~ (cycle edges, y ≤ F(y,y)) [R s423_hc2_*]   ~~HJA~~ (y = a(z)) [R s423_hja_*]   ~~GOA, HCA~~ [R s423_goa_*, s423_hca_*]
                  open: CGS ⟹ HJ2? (would make HJ2 a restatement); at every CGS witness: R [s424_hxd_*, s424_hxc_*]
               facts on the cycle: edge atoms in R_1 [P edgeAtom_mem_one, no world]; some row in R_1 [P someRow_mem_one]
               ⟸ ~~AtomJoinStage(2)~~ s_C ∈ R_2 [R s420_atomjoinstage_*]   ~~CycleGfpFlat~~ [R s420_cyclegfpflat_*]
           ⟸ FlatGfp(2): HU_1 ∧ AH_1 ⟹ no cycle  [P c1World_two_of_flatGfp, general k c1World_of_flatGfp, §⁴¹⁷]
               [O, 2 enc 72, 84, 92, 96 with power; ⟸ ARoute P noCycle_of_aRoute_ah]
               ⟹ [HU_1 ∧ AH_1 ∧ TK_1 ⟹ no cycle] ⟸ EdgeJoinStage_2 [P noCycle_of_edgeJoinStage_ah_tk]
               anchored witnesses FlatGfpJ, FlatCap, FlatCap-join (± ⊤ ∉ R_2) [R s417_flatgfpj_*, s417_flatcap*]
               ⟸ TraceFlatGfp(2): witness above a trace atom [trivial; O, 2 enc 72, 84, 92, 96 with power, §⁴¹⁸]
               ⟸ D2 HingeTopRoute(2) [P noCycle_of_hingeTopRoute_ah; O, 2 enc 72–96, power at 72 and 96, §⁴¹⁸]
                  ⟸ D2MS (= D2M) ⟸ D2MST′(2): flat y ≥ m with y ⊔ j ≤ a(y) [O, 2 enc 72–96, §⁴¹⁹; renamed §⁴²⁰]
               (D2 itself = ARoute(2), `hingeTop_le_a_iff` §⁴²⁰: the D2 rung is a restatement)
               witness of height ≤ 2, canonical descent witness y*(T) [R s418_flatgfph2_hu1_k2_U7R3; DescT §⁴¹⁸]
           §⁴⁰¹: EVERY rung from here down at k = 2 (TopBandW, TopBandK, TopBandA, DualAB, MeetFlatFull, BridgeAny, FullU,
           ResLine, the JoinTop/TraceJoinTop/RegionJoinTop family, the triangle chain to SomeFull/QE, EJB/UJB, the pin family,
           Bridge(2) at height 3) is REFUTED on gen28 (28 elements) or gl_U8_R4_s3 (48 elements), or POINTLESS (its only
           payoff is refuted). The tree is kept as a record of placements; the k = 3 rungs were tested on #11/#18 only
           and are now suspect for the same reason (no room).
           ⟸ TopBandW(k): HU_{k−1} ∧ ⊤ ∉ R_{k+1} ⟹ no cycle  [P hu_of_world]   [R k=2 §⁴⁰¹ s401_topbandw_k2_U8R4 (⊤ ∉ R_3)]
               ⟸ TopBandK(k): HU_{k−1} ∧ ⊤ ∉ R_k ⟹ no cycle  [P topBandK_hyp_of_topBandW_hyp]   [R k=2 §⁴⁰¹ s401_topbandk_k2_gen28]
                 ⟸ TopBandA(k): HU_{k−1} ∧ no full row (F r ⊤ = ⊤) in R_{k−1} ⟹ no cycle  [P noFull_of_top_not_mem;
                    ⟺ TopBandK under b ⊤ = ⊤: top_not_mem_of_noFull, top_mem_iff_full_of_bTop; world gives its
                    hypotheses with no WLOG: topBandA_hyp_of_world (§³⁷⁷)]
                   side results (§³⁷⁷): DualAB(k): HU_{k−1} ∧ a cycle ⟹ b ⊤ = ⊤  [O, 2 enc #18 #14 k=2, #11 k=3]
                     ⟸ inside case: JoinTop(k) (a cycle's lines join to ⊤) [P bTop_eq_top_of_joinTop]; JoinTop(2) [O, 2 enc #18]
                       (no live payoff: b ⊤ = ⊤ is free in the residue, so JoinTop is a pointless rung, §³⁸⁰ audit)
                     mutant "every coatom has b w = ⊤" [R s377_dualab_bcn_*]
                   ⟸ MeetFlatFull(k): every minimal HU_{k−1} cycle has r flat over its meet t and full
                       [P top_mem_k_of_meetFlatFull (depth ≥ 2 from noCycleK_cover_hu); ⟹ C1(world) directly by
                        noFlatFull_cycle_world]   open step: BridgeExtraction
                       k=2: BridgeAny(2) (HU_1 ∧ no bridge) ⟹ TopBandK(2) [P noBridge_of_topBandK_hyp]; equality only
                         with b ⊤ = ⊤ [P topBandK2_iff_bridge, top_mem_two_iff_bridge] (free: cutMaps_all_of_diagFree_bTop);
                         without it the b-route b ⊤ ∈ Φ_⊥ is a gap (exact: top_mem_two_iff_of_aBot)
                         ⟸ FullU(2) ∧ ResLine(2)  [P topBandA2_of_fullU_resLine, c1World_of_fullU_resLine, §³⁸³]
                           FullU(2) (HU_1 ∧ cycle ⟹ F(u,⊤) = ⊤): u flat ⟹ u is a bridge [O, 2 enc #18, #14, §³⁸²]
                             ⟸ TraceFullU(2): HT only at the cycle's trace atoms (relaxed world otherwise) [O, 2 enc #18, #14, §³⁸³]
                               ⟸ HubPrefixTop(2) ∧ ChangeRowW(2) [P fullU_of_certified, §³⁸⁵; region certification
                                 P fullU_of_certified_region, §³⁸⁸]; HubPrefixTop ⟸ TraceJoinTop(2)
                                 [P hubPrefixTop_of_joinTop; finer: JoinTop ⟹ JointPrefixTop ⟹ HubPrefixTop
                                 P jointPrefixTop_of_joinTop, hubPrefixTop_of_jointPrefixTop, §³⁸⁸; TraceJoinTop O, 2 enc #18, #14, §³⁸⁵]
                                 ⟸ JDO(2): HU_0 ∧ hinge outputs HO ∧ no pin on the joint descents from T_joint [O, 2 enc #18,
                                   1 enc #14, §³⁸⁸; JDb R s388_jdb]
                                 ⟸ TraceLineJoinTop(2): HT at t only above the lines of rows containing t [O, 2 enc #18, 1 enc
                                   #14, §³⁸⁶] ⟸ TraceHingeJoinTop(2): HT at t only above the source line of each S-edge whose
                                   meet holds t, HU_0, no acyclicity [O, 2 enc with power #18, #14 (with acyclicity), 1 enc
                                   each without, §³⁸⁷; JTMn 2 enc via JTMU, §³⁸⁸]
                                   ⟸ RegionJoinTop(2) (JTMU): HT at t only on the hinge regions [λ_c, U_ce(t)] [O, 2 enc with
                                   power #18 (3 enc), #14, §³⁸⁸; one-atom case P noCycleK_cover_region; vacuous at width 23;
                                   ≤ 2 edge atoms change-free P noCycleK_twoAtom_region, no world, §³⁹⁰; HO-direction room
                                   missing on #18 and #14 (HingeGlue unsat there), §³⁹⁰]
                                   ⟹ RegionHubPrefixTop(2) (RHP) [P hubPrefixTop_of_joinTop], the rung actually read
                                   ⟸ (on change-free sets with ≤ 3 atoms) TriangleRegion(2), no world [O, 2 enc with power #14,
                                   silent #18, vacuous width 23, §³⁹⁰] ⟸ OneHead(2) (carried edges + one head) [O, 2 enc
                                   with power #14, §³⁹¹; zero heads R s390_rgsh; one clean atom alone R s391_oa1]
                                   (OutputHead(2), OutputQ(2) R at width 23, s393_outputq; OneHead is not hereditary in S,
                                   target its min1 form); on the 6-cycle triangle TriangleRegion(2) ⟸ PlaneCapE(2)
                                   [P triangle6_head_false; PlaneCapE O, 2 enc with power #14, vacuous w23, §³⁹³], and the
                                   read rung (JointPrefixTop) ⟸ PlaneCapQ(2) at one atom [P triangle6_jointPrefixTop,
                                   jointPrefixTop_of_Q_top; PlaneCapQ O, 2 enc #14, §³⁹³] ⟸ QJ(2) ∧ FJ(2) [P planeCapQ_of_split;
                                   QJ (local in t) and FJ (needs the other atoms' carried HT) O, 2 enc #14, §³⁹⁴];
                                   the chain reads less: JointPrefixTop ⟸ HeadGapQ ⟸ QJ ∧ HeadGap ⟸ QJ ∧ FJ ⟸ QJ ∧ FJnxt
                                   [P Q_top_of_headGapQ, jointPrefixTop_of_headGap, headGapQ_of_headGap, headGap_of_cap,
                                   triangle6_jointPrefixTop_of_FJ (HeadGap.lean); FJnxt O, §³⁹⁵];
                                   JointPrefixTop ⟸ HeadGapQ (+ head HT) ⟸ WinOutQ inputs [P Q_top_of_headGapQ; WinOutQ O, §³⁹⁶]:
                                   the window enters only through hinge outputs (t: every prefixed T; t′: J only);
                                   §³⁹⁷: every per-atom rung above (PlaneCapE/Q, QJ, FJ, FJnxt, HeadGap(Q), WinOutQ,
                                   OneHead) is REFUTED on small lattices; the live chain is
                                   RHP ⟸ JointPrefixTop ⟸ head HT ∧ NextOutQ(t) [P jointPrefixTop_of_nextOutQ,
                                   headGapQ_of_nextOutQ (ExitCapture.lean)] ⟸ SomeNextOutQ [O, §³⁹⁷] ⟸ (region HT at t′'s carried edge) ∧ QDom
                                   [P nextOutQ_of_dom, output_of_hingeTop_le (QDom.lean); QDom O, 2 enc 72 small, §³⁹⁸;
                                   QDom needs no HT, so it is pure order theory on F and the lines] ⟸ SomeHigh ∧ QLE [O, §³⁹⁸];
                                   §³⁹⁹: SomeNextOutQ ⟸ region HT ∧ SomeFull ∧ QE [P nextOutQ_of_prefixedJoin,
                                   qBound_le_of_prefixed; SomeFull O 2 enc, no HT needed; QE O 2 enc, needs HT];
                                   §⁴⁰⁰: QE at t ⟸ region HT at a neighbouring atom's carried edge [O; own edges alone: R s400_qeown]; RunJoinEq(2) [O, 2 enc #14,
                                   §³⁹²] is on no implication chain; with ≥ 4 atoms HU_0 is needed [R s390_ncr*];
                                   TA2(2) (HU_0 ∧ region HT ⟹ ≥ 3 edge atoms) [O, 2 enc with power #14, §³⁹⁰] leaves as open
                                   minimal cases: triangles, change-free ≥ 4 atoms, change edges with ≥ 3 atoms.
                                   Carried-only with T_u (RGSH) [R s390_rgsh]
                                   ⟸ JTMUB(2): HU_0 replaced by the hub hinge outputs HB [O, 2 enc #18, 1 enc #14, §³⁸⁸;
                                   P hubHinge_region]. Gluing the hinge outputs with HU_0 (HingeGlue, HOW, LandPin)
                                   [R s388_hingeglue_hu0_k2_c722_18]; HU_0 only above J (JTMh) [R s388_jtmh_*];
                                   target-line twin JTMt [O, 2 enc #18, #14]; above the edge join only
                                   (JTMb) [R s387_jtmb_hu0_k2_c718_14]; HU_0 dropped [R s387_jtl_nohu0, s387_jtlu_nohu0]; HT only at height-4 columns (JT4) [R s386_jt4_hu0_k2_c7_18]; only above or at an
                                   edge join (JTE, JTX) [R s386_jte_hu0_k2_c7_18]; TraceLineJoinTop with the column also below J
                                   (JTLJ) [R s386_jte_hu0_k2_c7_18]. ChangeRowW is implied by
                                 TraceFullU (no extra strength; it localizes the open rows to change-edge targets)
                               TraceFullU↓W (HT only at columns in [line, W]) [R s385_ufw_hu0_k2_c7_18]
                           ResLine(2) (HU_1 ∧ cycle ∧ F(⊥,u) ≠ ⊥ ⟹ some cycle line is a bridge) [O, 2 enc #18, 1 enc #14, §³⁸³]
                             ⟸ TraceResLine(2): HT only at the trace atoms [O, 2 enc #18, 1 enc #14, §³⁸⁴];
                               ⟸ TraceResChange(2): a change edge with a full line [P bridgeLine_of_changeLine_full;
                                 O, 2 enc #18, 1 enc #14, §³⁸⁵];
                             ResFlat(2) (u not flat ⟹ every line flat) [R s384_resflat_hu1_k2_c7_18]
                             "some line is a bridge" without "u not flat" [R s376_linebridge_k2_c7_18]; without HT at the
                             atoms [R s382_fullejb_hu0_k2_c7_18]
                           relaxed companion "u full ⟹ EJB" [R s382_fullejb_hu0_k2_c7_18]; BandBridge(2) (a bridge in
                             [F(⊥,u), F(F(⊥,u),⊤)], = HubBridge at descent 2) [R s383_bandbridge_hu1_k2_c7_18]
                         LimitWitness(2) (p, last nonzero point of row ⊥'s descent, is full) [P payoff
                           top_mem_two_of_botDescFull]  [R s377_limitwitness_k2_c7_18; dual u flat and "F ⊥ ⊤ bridge" R too]
                         "HU_1 ∧ a ⊥ = ⊥ ∧ b ⊤ = ⊤ ⟹ bridge" without a cycle  [R s377_chaingap_k2]
                         ⟸ EdgeJoinBridge(2): every HU_1 cycle has an edge c → e with a bridge below λ_c ⊔ λ_e
                           [O, 2 enc #18 (§³⁷⁸) and #14 (§³⁷⁹); needs HT at atoms: R under HU_0 with no depth-1 cycle,
                            s378_edgejoinbridge_hu0_k2_c7_18]; every-edge form [R banked models, §³⁷⁸];
                            single-line form [R §³⁷⁶]; BareIsolation, TallJoinBridge [R s380_*]: no strengthening
                            of EJB survives, so a proof must be global in the cycle (§³⁸⁰); vacuous on closure 7 22 11 20
                            #18 (no HU_1 cycle there, §³⁸²)
                           ⟸ UJB(2): an edge with u = F(⊥,⊤) ≤ J and a bridge below J  [O, 2 enc #18, #14, §³⁸²]
                             = UJoin(2) under HU_1 (an edge join above u) ∧ HEB(2) (every such edge has a bridge below
                             its join)  [both O; UJoin in the relaxed world R s382_ujoin_hu0_k2_c722_18]
                             UJoin ⟸ TraceFull(2) (traces span u) [O, 2 enc #18] ∧ VJoin(2) (an edge join above the
                             trace hull v_C) [P at h(v_C) ≤ 2: traceHull_line; O at h(v_C) = 3, no exact run]
                             HubBridge(2) (a bridge below u) would give BridgeAny without edges [R s382_hubbridge_hu1_k2_c7_18]
                           ⟸ (contrapositive, in the relaxation HU_0 ∧ no depth-1 cycle, where all-bare cycles exist)
                             a pin forced by an all-bare cycle; HU_1 forbids every pin [P atomPin_contra; HU_1 by def.]
                             AtomPin(2) (pin at the join J)            [R s380_atompin_hu0_k2_c7_18]
                             IntervalPin(2) (pin column in [λ_c, J])   [R s380_intervalpin_hu0_k2_c718_14; holds on #18]
                             TargetPin(2) (pin column in [λ_e, J])     [R s381_targetpin_hu0_k2_c722_18; held on #18, #14]
                             HingePin(2) (TargetPin at a hinge column, L₀ = λ_e)  [R same model]
                             SidePin(2) (pin column B ≤ J above λ_c or λ_e)  [P placement sidePin_contra;
                               O, 2 enc on #18, #14 (implied, §³⁸⁰) and closure 7 22 11 20 #18 (cc22 4927 s, ej381u 12743 s)]
                               ⟸ HingeSide(2): the pin at a hinge column of either orientation of hinge_both
                                 (w ≤ J, λ_c ≤ w or λ_e ≤ w, a = F(⊥,w) atom ≤ λ_c ⊓ λ_e, F(a,w) ≤ a)
                                 [O, 2 enc: cc25 #18, #14, c722 #18; ej381s #18, c722 #18, #14; cc25 also on closure 7 26 10 20 #19]
                           general k: EdgeJoinFull(k) (a full row of R_{k−1} below some edge's join) ⟹ TopBandA(k)
                           [P topBandA_of_edgeJoinFull, c1World_of_edgeJoinFull]; = EJB at k = 2 under a ⊥ = ⊥;
                           the placement uses nothing of the join [P edgeJoinFull_top_iff];
                           silent at k = 3 (#11: even the single-line form with R_1 holds there §³⁷⁹; #18: EJFl unsat
                           5567 s, brief run 50; closure 8 12 10 20 #16 and 8 14 10 20 #18: no HU_2 cycle at all §³⁸⁰)
                         ⟸ HU_1 ∧ no bridge of height ≥ 3 excludes cycles  [O, 2 enc #18]
                         CycleBridgeK(2) (a height-k bridge below a line)  [R s375_cyclebridgek_k2_c7_18]
                         named places, all R (§³⁷⁶, s376_*): a line is a bridge / flat / full; every line flat or full;
                           a bridge below a line; a bridge above a cycle row
                       k=3 on meet-⊥ cycles: ⟸ Bridge(3) ∧ MaxDepth(3)
               ⟸ TopBand(k) = D1′     [P hu_topOut_of_tk (⟹ StageC1), topOut_succ_mono (⟹ TopBandW)]   [R k=2 s374_edgegap_hu1; O k=3]
                   ⟸ TopBandH(k) = D1″ [P th_of_topOut]                                        [R k=2; O k=3, 2 enc, length ≤ 5]
                       ⟸ Bridge(3)       [P noBridge_of_th, bridge_mem_one]                      [O, 2 enc]   
                           ⟸ BridgeLand(3) [trivial]                                           [U, 1 enc]
                               ⟸ CycleBridge(3) (bridge below a landing of a cycle row)          [O, 2 enc #11 #18]
                       Bridge(k), any k ≥ 3 [P noBridgeK_of_th, mem_of_lowB; = Bridge(3) by lowB_three_iff]  [untestable: no k=4 room]
                   Depth split under HU_{k−1} alone (no stage):
                       depth 1, triangles [P noCycleK_cover_hu, noTriangleK_hu (§³⁶⁷; before that only under TK)]
                       MaxDepth(k): every cycle has meet ⊥                                      [O, 2 enc k=3 #11 #18]
                           ⟸ RelUpBand(k): HT on [t,⊤] at heights ≤ k−1 excludes cycles above atom t  [trivial; O, k=3 2 enc]
                              (= UpBand at gap 2 on [t,⊤]; at t = ⊥, gap 3, it is UpBandC1(3): R s362)
                           ⟹ row ⊥ reaches ⊥ before the cycle's slowest landing [P cycle_above_botDesc, botDesc_lowStep]
                           ⟺ LandMeet(k): every cycle's landings meet in ⊥  [N landBound_bot_of_rowBound, rowBound_bot_of_landBound]
                           ⟹ AB(k): a cycle forces a ⊥ = ⊥  [P cycle_above_aBot; automatic in the residue: a_bot_of_diagFree;
                              at k = 2 a theorem under HU_1 with no MaxDepth: aBot_eq_bot_of_cycle_hu2; in general
                              h(a ⊥) + 2 ≤ k: aBot_height_of_cycle_hu (§³⁷⁷)]
                           depth 2 (any k) ⟸ GapTwo(k) with t := the meet  [p §³⁷⁰; LevelTransfer not needed]
                             GapTwo(k) ⟸ EdgeGap(k) (HT at t and every edge meet) ⟸ TripleGap(k)   [all R at k=2: s374_edgegap_hu1, s374_tripleexists]
                               TripleGap [R at k=2: s374_tripleexists_k2_c7_18] ⟸ PolygonGap [P] ∧ FlatTriple(k) [R with it]
                               TripleGap ⟺ TripleExists(k) [R k=2, s374] ∧ TripleFail(k) (cycles with a triple) [O, moot]
                                 TripleExists ⟸ LineGap(k) ⟸ FlatLineGap(k): HT at t only above (flat) cycle lines
                                   [R at k=2: s374_linegap_k2_c7_18, length 6; FlatLineGap(3) O, 2 enc on #11, length ≤ 5]
                                   (JoinGap, SingleJoin, LineGap2: R s372_*; PeakSink, OnePeak, ≤ 2 PEAKs: R s374)
                                   normal forms kept: LineGap ⟸ OnePeak [P lineGap_of_onePeak]; two disjoint flat PEAKs
                                     [P twoFlatPeaks], needing HT only above flat lines [P lineColumn]
                                   (TripleExists itself is R at k=2, s374_tripleexists_k2_c7_18: full HT at t, HT fails
                                     only at edge meets; the LineGap model's failures over single rows were incidental)
                                 (TripleGap ⟸ PeakSink ∧ SomeSinkWitness: moot, PeakSink R s374)
                                 at a triple x: F x λ_mid ≤ x, height k+1 [P tripleCell]
                               (WideBase(t), HT at t alone: R s353_polygon_tight1_k2, s364_topstage_k3_h6)
                           depth d < k ⟸ level-d cycle in ρ-form on [t, ⊤] under F ⊔ t
                             [p LevelTransfer; P steps iter_sup_eq, sup_cell_iff] (needed only for d ≥ 3)
                       given MaxDepth(3): TopBandH(3) ⟺ BotCycleH(3): HU_2 ∧ TH_1 exclude meet-⊥ cycles   [O]
                       (HU_2 alone admits meet-⊥ cycles: UpBandC1(3) R s362_upband_k3_h6/h7)
                       Bridge(3) ⟹ WideBot(3): HU_2 ∧ no flat column over ⊥ of height ≥ k  [trivial; collapses]
                   k=2: TopBandH(2) = UpBandC1(2) [P th_zero] ⟸ GapTwo(2) at t = ⊥              [R s374_edgegap_hu1_k2_c7_18]
```

(Stale since §34.3z⁴¹⁷: superseded by the ladder in §3 and §8; kept as history.) Current open rungs (§34.3z⁴⁰¹): at k = 2 only C1 (world), StageTight(2), EntryC1(2), AHC1(2) and EdgeJoinStage_{2,3}(2)
survive; everything that §34.3z³⁷⁵–⁴⁰⁰ built under TopBandK is refuted on brief run 58's generic lattices. Older note (§34.3z³⁷⁵): every rung that allows ⊤ ∈ R_k is refuted at k = 2 (all four s374 models have
R_2 = L); every rung that forbids it (TopBandK, StageC1⁺, the height-3 bridge form) holds with power in two encodings on
#18. The lead is MeetFlatFull with open step BridgeExtraction. Earlier note (§34.3z³⁷⁴): every HU-form (HT only at columns above the element) is refuted at k = 2 by one length-6
model on closure 7 14 10 20 #18, and so are the full-HT forms StageC1(2), EdgeMCcK(2) and LMCcK(2) with global HT_1
(`s374_stagec1_k2_c7_18`: HT on all of R_1, ⊤ ∈ R_2). Left: **TopBandW(k)** and **C1 in the world**, which use
⊤ ∉ R_{k+1}.
The k = 3 HU-forms (MaxDepth, RelUpBand, TopBandH(3), Bridge(3), CycleBridge) were run length-unbounded (the banked k = 3
HU_2 cycles have length 6–7, §34.3z³⁷⁵ correction); what k = 3 lacks is width. RelUpBand(3)'s gap-2 explanation is gone
(its base UpBandC1(2) is refuted). Then SinkCell and C2. EdgeMCcK (`EdgeCycle.lean`) is the full-HT form; its HU form at depth 2
(EdgeGap) is refuted. The k = 2 hinge lemmas
(`meet_lines`, `line_eq_sup`) use only `height_strictMono` and `eq_of_le_of_height_ge`, so they hold for any strictly
monotone ρ. Two facts constrain the route. Non-tightness of R_k is used by no proved rung, and can only enter through
ExitUpExists (§34.3z³⁵³). Every C1 statement from §34.3z³⁶¹ on concerns any height-k rows, with no R_k membership.

## 4. Refuted routes and the recurring failure signature

One line per route, in order. Banked reasons are in §2c.

- **§34.3z⁴²⁸ (signature, sharpened by brief run 69):** pick the column. Every rung since §420 fixes a certificate column
  (T_y, J_C ⊔ y, J_C) before checking a post-fixed inequality. Making the column canonical (T* = jointBound, or J_C)
  makes the predicate monotone in z, so a witness exists iff one exists at a maximal flat point; both canonical columns
  are refuted (JointDom at 128, JBridge-A at 72–128). What cannot be named canonically is the column, not the point.

- **§34.3z⁴¹⁵ (signature, revised):** the column of J. Every rung that certified C1 through the line join J (J ≤ b(J),
  a bridge into J, J ∈ R_2, the column-J chain) held in two encodings on lattices of ≤ 56 elements and fails on
  gl_U7_R3_s4 (72). The failure signature of §34.3z⁴⁰⁹–⁴¹⁴ ("the outputs cannot be localized") was a symptom: the target
  they localized was false. Design rule: run every C1 rung on gl_U7_R3_s4 before building on it; an owed run on the
  largest corpus is not optional (the 72-element runs owed since §34.3z⁴⁰¹ would have exposed this cluster).

- Certify backwards across a non-tight stage (BackGood(j, m ≥ 2)), §34.3z³⁴⁴.
- Choose the certifying row: CertAtomK's BaseRow, the descent-good row (DGC/EDG), the rounded interval above one row.
  §34.3z³⁴⁶ found that the row is unused: "every 'choose the row' route proves more than the target".
- Anchor at the tops of R_k (§34.3z³⁴⁶). Full base (§34.3z³⁴⁷).
- A violator on L (SelfDip, §34.3z³⁴⁸).
- Restriction to a cut F ⊓ w (§34.3z³⁴⁸–³⁵⁰): the no-cut world is the main case, because the base rows of R_{k−1} join
  to ⊤.
- Collapse at q, the virtual top row, a raise of non-base rows (§34.3z³⁵¹).
- Decide a per-atom statement of the PlaneCap family on #14 alone (§34.3z³⁹³–³⁹⁶): #14 has no low atom (Q_t ∉ {J, ⊤}),
  so every such statement held there; all fail on small abstract lattices (§34.3z³⁹⁷). Small lattices (abstract search,
  exact per lattice) are now a required corpus for this family.
- Name the place of the forced bridge at k = 2 (a line, below a line, above a row; lines flat or full), §34.3z³⁷⁶.
- Pick the bridged edge by local data (§34.3z³⁸⁰, brief run 50): its position (BareIsolation), its join height
  (TallJoinBridge); and, in the all-bare world under HU_0, place the pinned atom at the join (AtomPin), in the source
  interval [λ_c, J] (IntervalPin), in the target interval [λ_e, J] (TargetPin) or at a hinge column of one orientation
  (HingePin, §34.3z³⁸¹). Each fell the first time length or width had room; TargetPin and HingePin at width 23.
- Name one global place for the bridge: below the hub u = F(⊥,⊤) (HubBridge, §34.3z³⁸², at row-⊥ descent 3, the
  dimension that killed LimitWitness); and let fullness of u carry bareness in the relaxed world (FullEJB, §34.3z³⁸²,
  at h(u) = 4). The edge-selector survives (UJB), the global places do not. The band [F(⊥,u), F(F(⊥,u),⊤)] (BandBridge,
  §34.3z³⁸³) fails the same way at descent 3; the case split on u's flatness (FullU / ResLine) is what survives.
- An extremal landing (min, max, exiting) carries the cell (§34.3z³⁵²).
- EverySinkGood (§34.3z³⁵³). GoodIsSink (§34.3z³⁵⁷).
- C1 from one lower row's HT:
  - polygon under R_1 tight, or HT_{k−2} (§34.3z³⁵³, ³⁵⁵);
  - MeetCycle and MCc, HT at the meet (§34.3z³⁵⁷, ³⁵⁹);
  - LMCc, HT at every element below a row, at k = 3 (§34.3z³⁶⁰).
- C1 from height bands. HT_3, HT_4 and AH_3 alone admit cycles at k = 3 (§34.3z³⁶¹). UpBandC1(3) (§34.3z³⁶²), HTK(3),
  TopStage(3) (§34.3z³⁶⁴) and HU ∧ TB / TL (§34.3z³⁶⁵) are refuted.
- An exit row on a second line (XSecondLine, §34.3z³⁶¹).
- HT at the base t alone (WideBase(t); `s353_polygon_tight1_k2`, `s364_topstage_k3_h6`), and HT at t plus the non-triple
  edge meets (M3; `s370_m3_triple_*`) (§34.3z³⁷⁰).
- One named HT witness at a triple: AllFlat, PenultTriple (d_b), EndJoin, StartJoin, EitherJoin (§34.3z³⁷¹, `s371_*`).
  The failure signature again, at the triple.
- Named column sets for TripleExists (§34.3z³⁷²): HT at t only at the consecutive joins λ_i ⊔ λ_{i+1} (JoinGap,
  `s372_joingap_k2_c7_11`: all four joins are one non-flat element), at one join (SingleJoin, `s372_singlejoin_k2_c12`),
  or above a line at height exactly k + 2 (LineGap2, `s372_linegap2_k2_c7_1`: the flat column is a join of height k + 3).
- Where the HT failure sits at a triple, per sink (SinkWitness, `s373_sinkwitness_*`); one closed element dominating
  the peak rows (PeakDominator, refuted in the triple world, LineGap restated on triple-free cycles); "a row below D"
  as the open step (not needed: `closing_at` closes at any closed c ≤ T) (§34.3z³⁷³).
- **HU forms at k = 2** (§34.3z³⁷⁴, `s374_edgegap_hu1_k2_c7_18`): HT at every element of height ≤ k − 1 but only at
  columns ABOVE it (HU_1) admits a chordless depth-2 6-cycle, with ⊤ ∉ R_1. This refutes UpBandC1(2), GapTwo(2),
  EdgeGap(2), TopBandH(2), TopBand(2). In the model TK_1 fails at atom 1 through a high column not above 1. TripleGap
  and TripleExists fall earlier (`s374_tripleexists_k2_c7_18`). Every rung since §34.3z³⁶² that uses HU in place of HT
  (the upward band) is affected; all their support came from lengths ≤ 5 or widths ≤ 17.
- **Full-HT forms at k = 2** (§34.3z³⁷⁴, `s374_stagec1_k2_c7_18`): HT on all of R_1 at every high column (TK_1) admits
  chordless depth-2 6-cycles with full HT at the meet and every edge meet. StageC1(2), EdgeMCcK(2), LMCcK(2) refuted.
  Every C1 rung that does not use ⊤ ∉ R_{k+1} is now refuted at k = 2.
- HT at t restricted to the columns above cycle lines, flat or all (LineGap, FlatLineGap), and every count of peaks
  and sinks built on it (PeakSink, OnePeak) (§34.3z³⁷⁴, `s374_linegap_k2_c7_18`): the hinge only sees columns above
  lines, and the counterexample's HT failures sit above single rows. The failure signature as "restrict HT to the
  columns the hinge sees".
- Glue the per-edge hinge OUTPUTS (HO at every F_t-prefixed bound, the hinge column of `hingeK_gen_w`, no pin at the
  landing column P_c) with HU_0 (§34.3z³⁸⁸, brief run 53, `s388_hingeglue_hu0_k2_c722_18`): every output holds with
  J < ⊤ at width 23. A proof must consume HT instances on whole hinge regions (RegionJoinTop), not one output per edge.
- Localize RegionJoinTop's region HT by run position (§34.3z³⁸⁹): run heads alone, carried edges alone, change
  targets or sources and their complements all fail (`s389_rgs_hu0_k2_c718_14` and stored models). The failure signature
  recurs inside the regions.
- Keep J = ⊤ as the conclusion over an arbitrary S (brief run 54): most localization counterexamples refute only the
  J-form; moving to T_u alone is not enough either (RGSH refuted by `s390_rgsh`). Localize the configuration: the
  triangle is the smallest one needing gluing, and every localization fails on it.
- **Decide HU_1-world and triangle statements on the corpus lattices** (§34.3z³⁷⁵–⁴⁰⁰; brief run 58, §34.3z⁴⁰¹): every
  rung under TopBandK, and TopBandK, TopBandW and StageC1⁺ themselves, held with power in two encodings on closure
  7 14 10 20 #18 and closure 7 18 10 20 #14, and all fall on a 28-element lattice built from the generic triangle
  (gen28, joins never collapse) or on a 48-element closure in B_8 (gl_U8_R4_s3). The 72 small lattices carry no HU_1
  cycle at all. Generic lattices (brief401 gl401.py, gen401.py) are now a required corpus for every HU_1-world rung.

**Failure signature (as stated in the log).** The base form is "one canonical element, argued from", or "name one cut,
argue from it" (§34.3z³⁴¹–³⁴²). It recurs as:
- "change the map by cutting below one element w" (§34.3z³⁵⁰);
- "the named-element signature again, now on landings" (§34.3z³⁵²);
- "every C1 attempt fixes one lower row s" (§34.3z³⁵⁷);
- "HT at one lower element (the meet) is not enough; the proof must use HT at several elements below the rows"
  (§34.3z³⁵⁹);
- "a fixed step count along a process from a named point" (§34.3z⁴⁰³, brief run 59): JoinPost0 (the column-J chain
  crosses J at step 2) and JFlat (row ⊥'s descent from J stops after 2) fix lengths; LimitWitness, HubBridge, BandBridge
  and JFlat all fell to the same #18 model family with row-⊥ descent 3 from J = ⊤. ChainCross_2 removes the constant.
- §34.3z⁴⁰⁸–⁴⁰⁹ read "every attempt to name the one column T where the hinge output is used fails" as the signature.
  Brief run 62 showed it was a misreading (§34.3z⁴¹⁰, `hingeOut_iff_top`): the outputs at every prefixed T are one output
  at T = hingeTop, the least F_t-prefixed bound, and each refuted restriction dropped it. The named column is right when
  it is the least prefixed bound; the refuted ones were fixed columns (J, x, ⊤).
- §34.3z⁴¹⁴: **recurred**: every localization of the hinge outputs fails, for the floor (§⁴¹⁴) as for HingeJOut
  (§⁴¹¹). Outputs near c and outputs away from c are each insufficient, and OAF does not stand in for either.
- §34.3z⁴¹³: none new. The floor witness is local (an edge join next to c), but the outputs it uses are not yet
  located: with outputs only at T = ⊤ it fails at 56 elements with a single failing item.
- §34.3z⁴¹²: corpus-level again. HingeAllLow and HingePJ held in two encodings on three lattices and fell at the first
  lattice with J a coatom (56 elements, H 7). Statements about where F lands relative to J need room above J.
- §34.3z⁴¹¹: the same signature on items. HingeJOut at one hinge item is not decided by the outputs at that item, its atom,
  its target or its next edge; in the refuting model the only output failure is at an edge sharing no row with the item,
  over another atom. Whatever couples them is global (J, or monotonicity of F in its first argument across atoms).

§34.3z⁴⁰¹ (brief run 58): the signature at corpus level. Every refuted route since §34.3z³⁷⁵ was decided on lattices
where the triangle's joins collapse (J_t = J automatically, a bridge or ⊤ in R_2 for free); on the generic triangle
they all fail together. What survives there is the one clause the refuted routes never used: an entry clause of
`tight_succ_iff` (EH_2, or AH_2 with TK_2), read through an edge join entering R_2.

At k = 3 the same pattern reappears as a single height band. HT at heights ≤ j does not exclude cycles. What does is the
stage R_{k−1} (TK) (§34.3z³⁶¹). What HU lacks is ⊤ outside R_{k−1} (§34.3z³⁶⁴), and the ⊤ that matters is fed by a high
full row of R_{k−2} (§34.3z³⁶⁵).

**Design rules.**
- Goodness cannot be certified backwards across a non-tight stage. A proof of ResGood must produce its good element in R_k
  from the tightness of R_{k+1} (§34.3z³⁴⁴).
- Residue statements do not lift along the stage lift, so each level is probed separately (§34.3z³⁴⁴).
- Do not anchor at a top. A transfer through a modified map must keep R_{k+1} tight (§34.3z³⁴⁶).
- A C1 proof must use an entry clause of `tight_succ_iff` (R_k low, or a(R_k) low): every C1 rung that allows ⊤ ∈ R_k
  is refuted at k = 2, and its HT clause alone is what every refuted route used (§34.3z³⁷⁵). A mutant of C1(world) must
  let ⊤ into R_k; dropping DiagFree or the non-tightness of R_k cannot fail where TopBandK holds
  (`topBandK_hyp_of_world` uses neither).
- Sharper (§34.3z⁴⁰¹): HT plus ⊤ outside a stage is not enough at k = 2 either. TK_2 (StageC1⁺), HU_1 ∧ ⊤ ∉ R_2
  (TopBandK) and HU_1 ∧ ⊤ ∉ R_3 (TopBandW) all admit cycles. The surviving rungs use EH_2 (EntryC1) or AH_2 (AHC1), or
  name an edge join in R_2 (EdgeJoinStage_2). Every HU_1-world statement must be run on a generic lattice.
- Aim at R_{k+1}, not R_k (§34.3z⁴⁰³): `c1World_of_edgeJoinStage` needs the edge join only in R_3 at k = 2. Targeting R_2
  (JFlat) cost a refuted rung. A statement about the column-J chain must not fix the step at which it crosses J.

## 5. Set-aside choices

| choice not taken | reason | § |
|---|---|---|
| BaseRow (choose r ∈ R_{k−1} for CertAtomK) | the row is discarded by `good_of_certAtomK`; asks for more than the target | §34.3z³⁴⁶ |
| PreDiagCollapse / rounded interval F ⊔ p | (i) refuted; the rest needs a rule picking r plus a transfer, samples only | §34.3z³⁴⁵ |
| `ohAt_lt_five` (would give LateCover at k = 5) | `bv_decide` certificates (Lean.ofReduceBool) | §34.3z³⁴⁷ |
| NoCutPhiCert | PhiCert restated, unless a proof uses "every cut fails" | §34.3z³⁴⁸ |
| raise before cutting (programme C of brief 39) | not probed; later shown a restatement (`isGood_iff_raiseCell`) | §34.3z³⁴⁸, ³⁵³ |
| restriction route (Φ-cuts) | proved parts kept as conditional lemmas; the no-cut world dominates | §34.3z³⁵⁰ |
| derived maps / collapse at q | collapses onto CollapseExists / FullBase | §34.3z³⁵¹, ³⁵³ |
| weakening C1 to "a sink exists" | gains nothing: the girth-5 model has no sink under HT at ⊥; needs finite L anyway | §34.3z³⁵⁷ |
| per-edge lower rows / one T for all F s | collapse onto `noCycleK_cover` (`splitClose_collapse`) | §34.3z³⁵⁷ |
| HT-band routes and DepthBound via HTTa | replaced by the stage version StageC1 | §34.3z³⁶¹ |
| NB as a separate rung | it is OHAt below k (`nb_of_ohBelow`). NB at ⊤ is different: it is the WLOG b ⊤ = ⊤, now on the CutMaps chain (`cutMaps_all_of_diagFree_bTop`, §34.3z³⁷⁷) | §34.3z³⁶³, ³⁷⁷ |

## 6. Vacuity and untestability map

- §34.3z⁴²⁸: gen28 has no HU_1 cycle with J_C = ⊤; gl_U7_R3_s4 (72) has one (brief run 69, 3.3 s). On J_C = ⊤ the
  rungs HDX / HJDa / JointDom / JBridge-A / TY coincide with (rising maximal) TopCore. TY and TopCore are implied by HDX,
  so they are untestable on every lattice where HDX is decided.
- §34.3z⁴²⁹: TopCore stops being untestable once the world is relaxed: under HU_0 alone it fails at 72, 96, 128, so
  TopCore_tr (HU_0 ∧ trace-atom HT) is tested with power there. No simple cycle with J_C = ⊤ exists on gl_U8_R3_s2 (84),
  gl_U8_R5_s6 (92) or gl_U8_R6_s7 (128) even without a world: the J_C = ⊤ branch is vacuous on those three.

- **NB at heights ≤ 4** is untestable. It is the case b ⊤ = ⊤ of OHAt on [⊥, u], and OHAt is a theorem there: with standard
  axioms for h < 4, and with `bv_decide` at h = 4. The 59-lattice no-world runs of §34.3z³⁶³ are therefore not evidence.
  In W(k) ∧ DiagFree(k), no nonzero b-fixed u of height ≤ k − 1 exists at all, so NB is vacuous there.
- **Pin statements (AtomPin, IntervalPin, TargetPin, SidePin, HingeSide)** are vacuous under HU_1 wherever EJB holds (no all-bare cycle).
  They are tested in the relaxation HU_0 ∧ no cycle above an atom, where all-bare cycles of length 5–7 exist on #18 and
  #14 (§34.3z³⁸⁰; `s378_edgejoinbridge_hu0_k2_c7_18`, `s380_allbare6_hu0_k2_c7_18`). Room: length and width; each
  refuted localisation fell at length 7 or width 21.
- **The 72 small lattices have no HU_1 cycle at k = 2** (brief run 58, cc8b CY HU1 unsat on all 72, one encoding):
  every HU_1-world statement is silent there (§34.3z⁴⁰¹).
- **closure 7 22 11 20 #18 has no HU_1 cycle** at k = 2 (cc382w CY unsat 6319 s, §34.3z³⁸², one encoding): every HU_1
  statement (EJB, UJB, FullU, TraceFull) is vacuous there; §34.3z³⁸¹'s silent EJB/EJL runs are this.
  Nor is there a relaxed cycle with HT at its trace atoms (cc386v TVC unsat 5803 s, §34.3z³⁸⁵, one encoding):
  TraceFullU, TraceResLine, TraceJoinTop and TraceResChange are vacuous there too. Their mutants still fail there
  (`s381_targetpin_hu0_k2_c722_18`, `s382_ujoin_hu0_k2_c722_18` fail trace HT).
  RegionJoinTop's hypothesis (HU_0, a successor-closed S, HT at the trace atoms only on the hinge regions) has no model
  there either (cc397 RGV unsat 8781 s, §34.3z³⁸⁸, one encoding), although HU_0 cycle sets exist there.
- **closure 6 12 9 8** is vacuous for RegionJoinTop (cc397 RGV HU0 unsat 8/8, §34.3z³⁸⁸): its small-corpus unsat runs are
  smoke tests only. It is also vacuous for TriangleRegion (ej394 NCV3 unsat 8/8, §34.3z³⁹⁰), but NOT for no-world
  region-HT statements with ≥ 4 atoms (NCR has 4-atom-square counterexamples there).
- **closure 7 22 11 20 #18** (width 23) is vacuous for TriangleRegion too (ej394 NCV3 unsat 1197 s, one encoding).
- **Room for triangle near misses**: width 21 (#14). On #18 (width 18) carried-only region HT is unsat in both the J-
  and hub forms (cc400 RGS 3162 s, cc401 RGSH): #18 is silent for triangle-shaped counterexamples. HingeGlue is unsat
  on #18 (3289 s) and #14 (5091 s): no corpus with room in the hinge-output direction where JTMU's hypothesis has models.
- **ExitUpExists** is untestable while ResGood holds on the corpora (`exitRow_of_good`, §34.3z³⁵⁷, ³⁶⁰).
- **Flat columns over ⊥** are exactly b⁻¹(⊥) ⊆ R_1 (`flat_bot_iff_b`, `flat_bot_mem_one`); "lines flat over ⊥" (§34.3z³⁶²)
  means lines in R_1. The gap-3 band at ⊥ fails exactly at height k: WB4 (HU_2 and HT at ⊥ over h ≥ 4) admits a cycle on
  #11 (`s360_lmcc_k3_h6`) (brief run 46).
- **TripleGap's room**: depth-2 chordless cycles of length ≥ 4 occur at k = 2 only on closure 6 12 9 40 #10, #12 (and
  closure 6 12 9 8 #2, #4 without HT); at k = 3 on #11 and #18, length 5. Length-4 mutant runs were unsat everywhere.
- **TH_0** holds outright (`th_zero`). So TopBandH, the TL/TH split and D1″ have content only at k ≥ 3.
- **DepthBound** is automatic at k = 2. At k = 2 the local and global HT readings agree (§34.3z³⁵⁷, ³⁶⁰).
- **Room dimensions added §34.3z³⁷⁷**: the length of row ⊥'s descent (2 in every banked HU cycle model; exact search on
  #18 reaches 3, `s377_limitwitness_k2_c7_18`) and the number of lower covers of ⊤ (#18: 6 coatoms, heights 5 and 6;
  #11: 6). Any statement naming a point on row ⊥'s descent must be run with that length free.
- **Room dimensions added §34.3z³⁸²** (brief run 51): the column-⊤ ascent length (2 in every stored HU_1 model: FullU),
  h(F(⊥,⊤)) (3 in every HU_1 model; 4 in `s382_fullejb_hu0_k2_c7_18`, relaxed), and the trace-hull height h(v_C) (2 in
  `s382_ujoin_hu0_k2_c722_18` against h u = 3). Row-⊥ descent 3 has refuted two statements on #18 (LimitWitness,
  HubBridge).
- **k = 3 on the tall 9 x 1 8 corpora** had "no room (no open shapes)" (§34.3z³⁶⁰). At k = 3 MCc was silent on every
  corpus (§34.3z³⁵⁷), so k = 3 C1, CycCover and HTPoly runs there are weak. The one exception is the MC/MCc separation on
  tall 9 6 #5 (§34.3z³⁵⁸). Open k = 3 shapes live only on closure 7 14 13 20 #11 and
  closure 7 14 10 20 #18. At k = 3 the corpora did not separate the world clauses for CycCover (§34.3z³⁵⁶).
- Silent runs:
  - tall 10 4 #5 (PF unsat, so PhiCert is silent there; §34.3z³⁴⁷);
  - cc2 on tall 10 4 1 8 (mutant 0/4; §34.3z³⁵⁶);
  - closure 6 12 9 8 #0 for StageC1(2) (TK0 unsat; §34.3z³⁶⁴);
  - the brief's C1 mutant, which fails only by a trivial 2-cycle (§34.3z³⁵³).
- PhiCert runs are not independent of ResGood runs, since PhiCert ⟺ ResGood (§34.3z³⁴⁶, ³⁵¹). MaxLand is height-forced
  (§34.3z³⁵²).
- **LateCover's late-cell case** (LLL) is UNSAT with no world at all, because the late cover is diagonal pre-fixed
  (§34.3z³⁴⁷).
- In the residue k ≤ H − 2. So at edge-height ≤ 6, "OHAt below k" is met by `ohAt_lt_four` (§34.3z³⁴⁷).
- CertAtom and GoodAtom1 bank replay is a consistency check only (§34.3z³⁴³).
- The level-1 dip analogue fails on 15/61 W0 models. This is expected, since level 1 needed restriction (§34.3z³⁴⁸).
- **§34.3z⁴¹⁰:** on gl_U8_R2_s1_down48, HU_0 ∧ HO ∧ J ≠ ⊤ has no model (enc410 364.2 s; ej410 ZQv 1575 s), nor
  HU_0 ∧ edge-meet HT ∧ J ≠ ⊤ (ej410b ZQe 1220 s). So FlatCross(2) and EdgeFlatCross(2) were vacuous there, and BJ,
  EdgeBJ, HingeOut-BJ, PJ were tested there only at J = ⊤. gl_U8_R2_s1 has J ≠ ⊤ models of HU_0 ∧ HO (ZQv SAT 342 s).
  On the brief's non-modular closure systems (≤ 50 elements, one encoding): HU_0 ∧ HO ∧ (change edge in S), HU_0 ∧
  CLOSED ∧ (change edge), HU_0 ∧ HO ∧ CLOSED ∧ (three-atom row) have no model (`brief410/runs/runs.txt`).

## 7. Corpora and testers

**§34.3z⁴¹⁷: the generic lattices are distributive.** gen28 and every gl_* lattice except gl_U8_R0_s0 is a ring of sets
with distinct join-irreducibles (7–8 of them), so F can be encoded by bits "JI p ≤ F(x,y)": brief417/probes/bk417.py
(stages by upward closure) and verdict417/enc417.py (stages exact, world as HU_1 ∧ R_3 tight). They decide at 72–96 in
minutes what the order encoding (ej401/ej416) never finished at 72. Sizes: gl_U8_R3_s2 84 (H 8, w 21), gl_U8_R5_s6 92
(H 8, w 21), gl_U7_R8_s8 96 (H 7, w 25), gl_U8_R6_s7 128 (H 8, w 30), gl_U7_R5_s5 128 (H 7, w 35; 7 join-irreducibles: the Boolean lattice 2⁷). **Room vector for cycle statements (§34.3z⁴²³):** h(⊤) − h(J_C) ≥ 2 occurs at 84, 92 and gl_U8_R6_s7 but not at 72 or 96 (no HU_1 simple cycle with h(J_C) ≤ H − 2: unsat in bk423 and enc423); simple cycles of length 9 with one edge atom on three consecutive edges occur at gl_U7_R5_s5, where every cycle-local and gfp-form certificate tried fails. Not usable on the
closure lattices #11/#14/#18 or on gen410, which are non-distributive. §34.3z⁴²⁹: the element encoder enc429
(brief410 enc410 + HU1/TIGHT) finds no HU_1 cycle on 119 gen410 lattices (28–46) nor on gen28 minus one or two
meet-irreducibles; gl_U8_R4_s3 and gl_U8_R2_s1_down48 minus one meet-irreducible (47 elements, non-distributive) have
HU_1 cycles on 10 of 14, and C1 (world) is UNSAT on all 14 (one encoding).

**Generators** are `tight_probe.lattices` in `experiments/amalgamation/tight_probe.py`.
- `closure n m sd cnt`: a closure system on n points from m random sets, seed sd, cnt lattices.
- `tall n m sd cnt`: a random maximal chain on n points plus m random sets, meet-closed, so the height is exactly n.
- `#i` is the generator index (selectors `part i n` / `only i`).

**Room dimensions for the column-J statements (§34.3z⁴⁰³):** the length of row ⊥'s descent from J (2 in JFlat) and the
step at which the column-J chain crosses J (2 in JoinPost0). Under HU_1: descent 3 occurs on #18 and #14 (J = ⊤ only,
p = u), not on gen28 or gl_U8_R4_s3; u non-flat with p flat occurs on gen28 (`s403_ustage1_hu1_k2_gen28`); the crossing
step is 2 in every stored model (it reaches 5 under HU_0 on gl_U8_R4_s3). Two different 28-element lattices carry bank
names `*_gen28`: `direct402/lat_gen28.json` (e.g. `s401_topbandk_k2_gen28`, all `s403_*_gen28`) and the one of
`s401_dualab_hu1_k2_gen28` (brief run 59's correction).
**More room dimensions (§34.3z⁴⁰⁴):** the height of u = F(⊥,⊤) and whether b(u) = ⊤. gl_U8_R4_s3 is the first lattice
with an HU_1 model where u has height 5 and b(u) = ⊤ (UStage2 fails there); gen28, #18 and #14 have none with u ∉ R_2.
Whether J = ⊤ occurs: never on gen28 or gl_U8_R4_s3 (vacuity column JT), so every J = ⊤ statement is silent there; it
occurs on #18 and #14.

**Room in R_2 itself (§34.3z⁴⁰⁵):** "⊤ ∉ R_2" (column RT2) and "a point outside R_2 that is not above J" (RJ2). #18, #14:
neither (⊤ ∈ R_2 in every HU_1 cycle model, TopBandK), so every R_2 statement is true there for free. gen28: ⊤ ∉ R_2 yes,
RJ2 no. gl_U8_R4_s3, gl_U8_R2_s1: both. Also "J ≠ ⊤ cycle set exists" (#18: no, brief405 JN unsat 3370 s) and "J = ⊤
cycle set exists" (gen28, gl_U8_R4_s3: no). New J = ⊤ lattices (distributive, `gl401.py` with U = 6, in
`brief405/runs/glat/`): gl_U6_R0_s1 (27, H6), gl_U6_R1_s2 (36, H6), gl_U6_R2_s2 (48, H6), gl_U8_R4_s3_downJ (36, H6);
none has a J = ⊤ model with ⊤ ∉ R_2, so no corpus gives UStage2⊤ room (stale: §34.3z⁴³¹, the bank gives it room on 72 and 128). gl_U7_R3_s4: RJ2 unknown (scan stopped).

**Room, §34.3z⁴⁰⁷.** gl_U8_R2_s1_down48 has a J = ⊤ model with ⊤ ∉ R_2 under HU_0 (`s407_topjoin_hu0_k2_down48`, HT
failing at trace atoms), so the J = ⊤ half TopJoin_tr has room there; under HU_1 (TopJoin) still none found.
**Modularity** is a missing room dimension (brief run 61, A6): gen28, gl_U8_R4_s3, gl_U8_R2_s1 and down48 are rings of
sets (distributive), so two rows with a height-3 join always meet in an atom and change edges (c ⊓ e = ⊥) cannot occur.
Room above J (§34.3z⁴¹²): sm_U7_R2_s13 (56, H 7, w 14, 5 atoms; brief412/runs/*/sm_U7_R2_s13.json) is the first corpus
with J a coatom in the HU_0 ∧ HO world; HingeAllLow and HingePJ fail there. The HU_0 ∧ HO ∧ J ≠ ⊤ world also has models
on gl_U7_R3_s4 (72, closed), gl_U8_R3_s2 (84), gl_U8_R5_s6 (92), gl_U7_R8_s8 (96) (brief desc412 vacuity runs).
Atoms per row and height above J (§34.3z⁴¹⁰, brief F8): gen28, gl_U8_R4_s3, down48 and gl_U8_R2_s1 have at most two atoms
below every height-2 element (my check), so `rows_le_of_jout_closed`'s two-atom hypothesis has never been tested against a
corpus where it fails; and HingeAllLow needs elements above J other than ⊤ (gen28 has none at J = 26).
The non-modular lattice with J ≠ ⊤ cycle sets is closure 7 22 11 20 #18 (69 elements, H 7, width 23); 24 small
non-modular lattices (brief407 nm407.py, 18–33 elements) have no model of HU_0 ∧ trace HT ∧ J ≠ ⊤ ∧ a change edge in S.
**Power of the BJ/FlatCross/PJ columns:** gen28 is silent for all of them (their mutants also unsat there); the
calibrated mutants first fail on gl_U8_R4_s3 and down48.

| corpus | size | k with room | notes |
|---|---|---|---|
| closure 6 12 9 8 | \|L\| 18–29, H 5–6 | 2 | main k = 2 corpus §34.3z³⁴⁴–³⁶⁴ |
| closure 6 12 9 40 | 40 lattices | 2 (open configurations) | MCc refuted on #10, #12; UpBandC1(2) 0/40 |
| tall 8 4 1 8 | \|L\| 19–33, H 8 | 2 | |
| tall 8 6 1 8 | \|L\| 22–42, H 8 | 2 | complete since §34.3z³⁴⁷ |
| tall 10 4 1 8 | \|L\| 28–45, H 10 | 2, 4 | partly run (k = 4 #3–#7 owed, §34.3z³⁴⁷) |
| tall 9 4 1 8 | \|L\| 22–44, H 9 | 3 (residue) | #7 \|L\| 44 took 209 s; no open cycle shapes |
| tall 9 6 1 8 | \|L\| 30–49, H 9, width 8–13 | 3 | first k = 3 MC/MCc separation on #5 (§34.3z³⁵⁸) |
| tall 8 4 1 24, closure 7 14 10 20 | — | open configurations | AbsMCc open configurations: 6 and 260 (§34.3z³⁵⁹) |
| **closure 7 14 13 20 #11** | 61 elements, H 6, width 17 | **3, depth 3** | room for k = 3 cycles; the whole corpus (20) was used for NB at k = 3. Cannot separate EJF(3) from its single-line form: at H = 6 every k = 3 edge join is a coatom or ⊤ (brief run 50) |
| **closure 7 14 10 20 #18** | 63 elements, H 7, width 18 | **2 (main), 3, depth 3** | room for k = 3 cycles; EJFl(3) unsat 5567 s, so silent for EJF(3) (brief run 50). k = 2 HU_0 all-bare cycles of length 5–6 (§34.3z³⁸⁰) |
| **closure 7 18 10 20 #14** | 68 elements, H 7, width 21 | 2 | refuted BareIsolation, TallJoinBridge, IntervalPin (all-bare 7-cycle under HU_0). Under HU_1 every stored model has p, u flat, but exact search finds p = u non-flat (`s403_chaincross1_hu1_k2_c718_14`, §34.3z⁴⁰³) |
| **closure 7 22 11 20 #18** | 69 elements, H 7, width 23 | 2 (HU_0 only) | widest k = 2 lattice used (§34.3z³⁸¹); no HU_1 cycle (CY unsat 6319 s, §34.3z³⁸²); all-bare cycles under HU_0 (EXB SAT 6259 s); refuted TargetPin, HingePin; cannot separate EJB from its line form (EJL unsat 6366 s). Other width-22/23 H = 7 lattices: closure 7 26 10 20 #19, #14; closure 7 22 10 20 #5, #13; closure 7 24 10 20 #6; closure 7 24 11 20 #16 |
| closure 8 12 10 20 #16 | 59 elements, H 7 | none at k = 3 | no HU_2 cycle at k = 3 (CY unsat 1455 s, §34.3z³⁸⁰), though brief run 50 listed it as a separation candidate |
| closure 8 14 10 20 #18 | 81 elements, H 7, width 24 | none at k = 3 | no HU_2 cycle at k = 3 (CY unsat 13077 s, §34.3z³⁸⁰) |
| **gen28** (= gl_U7_R0_s0; `brief401/runs/gen/lat_gen28.json`) | 28 elements, H 7, width 7: the 6-cycle triangle in B_7, joins never collapse | 2 | §34.3z⁴⁰¹: refutes SomeFull, QE, the triangle chain, StageC1⁺, TopBandK and the HU_1 hub rungs; cc8/ej401 runs take 10–100 s |
| **gl_U8_R4_s3** (`brief401/runs/glat/`, `brief401/probes/gl401.py`) | 48 elements, H 8, width 10 | 2 | §34.3z⁴⁰¹: refutes TopBandW and the HT-free/HU_0 EdgeJoinStage_2; JE2 HU_1 runs ~0.5–1 h |
| gl_U8_R2_s1, gl_U7_R3_s4 (same generator) | 53 / 72 elements, H 8 / 7, width 14 / 18 | 2 | **gl_U7_R3_s4 refutes the whole column-J cluster (§34.3z⁴¹⁵; closed HU_1 cycles with J a coatom, R_3 = L); ej401 runs there 1–3 h, enc415 one-hot ~6 GB. §34.3z⁴¹⁶: unsat HU_1 runs there take > 5.6 h per least-row slice except least row ≥ 15 (< 1 h); ej416's `@`/`~` cube split and ej416b's landing sub-cubes are the tools.** gl_U8_R3_s2 (84) has no closed HU_0 ∧ HO model with J a coatom (brief415, UNSAT 804 s); closure 7 22 11 20 #18 (non-distributive) has a closed HU_0 ∧ HO model with J ≠ ⊤ (brief415, SAT 113.6 s). Lead runs §34.3z⁴⁰¹; gl401 also made gl_U8_R3_s2 (84), gl_U8_R5_s6 (92), gl_U7_R5_s5 (128), gl_U7_R8_s8 (96), gl_U8_R6_s7 (128), unused |

The 39 open k = 2 configurations come from direct359/abs3.py, the abstraction used by em.py and hu.py.

**Run times at k = 3.**
- ex45/ex46 take 2–13 minutes per run: TopBandH #11 371 s, #18 794 s; TopBand #11 249 s, #18 557 s.
- cc3 takes about 1 h: TK2 #11 3510 s, #18 4732 s; HU2 ∧ TO2 #11 3054 s; HU2-alone mutant SAT 1526 s.
- §34.3z³⁶⁴ notes that cc3 is one-hot with n³ value variables and too slow at n ≈ 61.

**Testers.** All are in `experiments/amalgamation/`. Encoding lineages count as independent only across lineages.
- **Order lineage** (P(x, y, u) ⟺ u ≤ F(x, y); a and b through post- and pre-fixed points; Kleene replay):
  - rg2 (verdict344), rg3 (direct345), rg4 (brief346), rg5 (direct347), rg6 (brief348).
  - ex2 (verdict353, exit-up columns NCC/SK), then ex3 (direct354, +HTj/TKj/AHj), ex4 (direct355, +SKr/SKf/NCCn/NCCc with
    rank functions), ex5 (verdict357, +MCc with fixed-length one-hot positions; used in §34.3z³⁵⁸, ³⁵⁹, ³⁶¹), ex6
    (direct361, +XSL), **ej2** (direct371 = ex5 + EJ/EK, SJ/SK, BJ/BK, TX/TY over chordless depth-2 cycles, `only` selector;
    seconds to minutes where tg2 takes an hour).
    **ej3** (direct372 = ej2 + TripleExists ablations TA/TB/TD/TC/TJ/TL/TO/TE/TF).
  - ex44 (brief362/probes, +HUj/NBj and NCCr/NCCrH/NCCrA), ex45 (direct364, +TOj), **ex46** (direct365,
    +TAj/TLj/THj/TBj), ex47 (direct366, +LFj/LG0/BH0/BK0/BJ0/BL0; §34.3z³⁶⁶), ex367 (brief367, +NCCd/CBy/CBm/HX; prints parsed flags).
- **One-hot lineage** (`amalg_sat.Enc`):
  - resgood.py (brief344); pc2 (verdict346, Φ_q by an explicit join chain).
  - pc3 (direct347, LateCover), pc4 (verdict348, SelfDip), pc5 (direct349, CutTransfer), pc6 (direct350, NPC), pc7
    (verdict351, CXw/CL), pc8 (brief353), pc9 (verdict357, GoodIsSink).
  - ex7 (direct363, NB, one-hot).
- **cc lineage** (self-contained one-hot F with a down-set shadow, strict-order acyclicity certificates, stages by
  one-directional forcing, so UNSAT is sound and SAT is replayed):
  - cc2 (direct356, CycCover).
  - **cc3** (direct364, +TKj/TOj/HUj, selector `only i`).
  - **cc4** (direct366 = cc3 + THj/TLj/BJ0; §34.3z³⁶⁶), **cc5** (verdict367 = cc4 + CYd/CYb/CYm; §34.3z³⁶⁷), cc367 (brief367, unused).
  - **tg2.py** (direct371 = tg + AF/AN, TE/TN, FE/FN, PT/PM, JJ/JM).
  - **ej416.py** (direct416 = verdict401 ej401b + LB column + `@`/`~` least-row cube split), **ej416b.py** (+ `^` landing sub-cubes), **cc416.py** (direct402 cc8c + LB + CUBE/NEG split), vrf416.py (per-edge FlatBelow / ARoute / EJ2 replay).
  - **tg3.py** (direct372 = tg2 + JG/JH/LB: HT at t only at consecutive joins / joins of height k+2 / columns above a cycle line).
  - **tg5.py** (direct374 = tg4 + FB/FR: HT at t only above flat / non-flat lines, triple-free; P3/P2: ≥ 3 / ≥ 2 PEAKs).
  - **tg4.py** (verdict373 = tg3 + KH/KS/KM: PeakSink over LH cycles with T, U_i one-hot by leastness clauses, Ω± by element,
    exact unary counters; k = 2 length 6 about 15–18 min per lattice; JSON dump names include the `only` selector).
  - **cc21 / cc22** (verdict380 = direct378/cc18 + EXB/APX/APM, IPX/IPU/IPE: an exact chosen-edge permutation, so every
    constrained edge is a cycle edge; with CC's no-cycle-above-an-atom certificate; run under HU0). **ej380** (verdict380,
    order lineage = ej377e + NCCx/NCCw/NCCi/NCCp: good edges, rank-certified return for the mutant).
  - **cc23 / cc24 / cc25** (cc23 verdict380 + IPH; cc24 direct381 + IPN/IHN = IPE/IPH without the CC certificate; cc25
    direct381 + IHS = HingeSide). **ej381 / ej381u / ej381s** (direct381, order lineage: + NCCh = HingePin, + NCCu =
    SidePin, + NCCs = HingeSide; ej381 fixes ej380's replay else-branch). **vrf381.py** (direct381): brute-force replay of
    all-bare cycles, meet, target/hinge/side/hinge-side pins. A k = 2 width-23 run takes 1.4–3.5 h; ej is the slower lineage.
    **cc382** (brief382 = cc25 + HBU, HBS, UBR, UJN, ULN, UJB), **cc382w / cc382x** (verdict382: + UFL = FullU, + FEB =
    FullEJB). **ej382 / ej382f / ej382b** (verdict382, order lineage: + NCCo = UJB, NCCq = HubBridge, NCCg = FullU,
    NCCf = TraceFull, NCCb = FullEJB). **vrf382w.py** (verdict382): brute force for u, h u, bridges below u, row-⊥
    descent, traces, v_C, TraceFull, UJoin, VJoin, UJB, EJB per simple cycle; brief382's own **vrf382.py** is independent.
    direct383: **cc383 / cc383b / cc383c / cc383d / cc383e / cc383f** (one-hot: + TRF = TraceFull, BND = BandBridge, UFT =
    FullU at the trace atoms, RLB = ResLine, RLBc = ResLine in the relaxed world, RLT = ResLine at the trace atoms);
    **ej383 / ej383b / ej383c** (order: + NCCT = FullU at the trace atoms, NCCB = BandBridge, NCCL = ResLine); **vrf383.py**
    brute force (u, descent, band, bridges, line bridges, trace atoms and their HT). direct384: **cc384** (+ RFL = ResFlat),
    **ej384** (+ NCCR = TraceResLine, order encoding). brief385: **cc385** (+ TJT, HPT, UFW, UFX, TRC), **ej385** (+ NCCJ = TraceJoinTop),
    vrf385. verdict385: **cc386** (+ JTT, TRX, worker's), **cc386v** (+ TVC vacuity), **ej386** (+ NCCX = TraceResChange), vrf386.
    direct386: **cc387**–**cc389** (+ JTE, JT4, JTJ, JTX, JTL), **ej387**–**ej388** (+ NCCE, NCC4, NCCH), vrf387/vrf388.
    direct387: **cc390**–**cc394** (+ JTM, JTMt, JTLn, JTLu, JTMn, JTMb), **ej389** (+ NCCM, NCCN), vrf389.
    brief388: **cc395** (+ JTMU, JTMUe, JTMUB, JTMh, JDO, FIX mode), **ej390** (+ NCCU), vrf388, vrfx388 (independent lattice
    code). verdict388: **cc396** (+ RGU, RGE, RGB, JDJ: least bounds U and T_joint one-hot by leastness clauses; FIX=model
    pins F), **cc397** (+ RGV vacuity), **ej391** (+ NCCV: B ≤ U as an exact conjunction over prefixed bounds), vrf390.
    direct389: **cc398**–**cc400** (+ RGC, RGN, RGD, RG1, RGM, RGO, RGS, RGH: change edges and carried edges exact),
    **ej392** (+ NCCS), vrf391.
    brief390: **cc401** (+ RGSH, HGL, NCR, NCS, HBC, TA2, TA3, NC3; CONC=J/hub/joint), vrf392 (independent lattice code
    lat390.py), replay390/bankcand390/tri390/junc390/absorb390 (bank tools, samples). verdict390: **ej393** (+ NCC3, NCT2,
    NCT3, order encoding), **ej394** (+ NCV3 vacuity), vrf393.
    direct391: **ej395** (+ NCH0/NCH1/NCH2 head counts, order), ej396 (+ NCK0 heads only), **cc402** (+ OH1, OA1, one-hot);
    §392: **ej397** (+ NCO1 outputs), ej398 (+ NCO2 outputs at P_t), **ej399** (+ NCO3 outputs at Q_t), ej400/**ej401**
    (+ NCJ0 RunJoinEq), ej402 (+ NCJN mutant); **cc403** (+ OHO), **cc404** (+ OHQ, OHZ), **cc405** (+ OJ0, OJN); vrf394.
    brief393: **ej403** (order; aliases NCPR/NCPE/NCPQ PlaneCap, NCQ/NCQJ/NCQJm/NCQ0Jm outputs; flags cf3, cfall, qnt, jeq,
    min1, noJ, nohead), cc406, vrf395 on lat393.py. verdict393: **cc407** (one-hot; PCE, PCQ, PCEt, PCQt, PCH: EA exact
    edge atoms, PI exact join, QT exact Q_t, min1), vrf396 (vrf394 + Q_t, HOQ, D_t, Π, cap, min1).
    direct394: **cc408** (+ QJE/QJEt/FJP/FJPt/FJA, JV exact J), **cc409** (+ FJPl/QJEl: HT only over the selected atom),
    **cc410** (+ FJPo: HT only over the other atoms; exactly one selected atom); **ej404** (order, + qje/fjp), **ej405** (+ loc),
    **ej406** (+ oth). A multi-atom selector silently weakens "other atoms only" columns (caught by replay in §394).
    brief395: **ej407** (order; flags prv, nxt, out, outa, hgap, hyp), lat395/vrf397 (brute force from the statements).
    direct394 **cc411** (one-hot; + FJPn next atom, FJPp previous atom, FJPa outputs at every prefixed T).
    direct396: **ej408–ej411** (order, from ej407: xo/xj/xn = t's input outputs-all/output-at-J/none, yo/yj/yn = the
    next atom's, hgq = HeadGapQ conclusion), **cc412** (one-hot HQW, HQWl), **cc413** (one-hot HQJ = WinOutQ).
    brief397: **abs397.py** (abstract search over all N-element lattices of height ≤ H with the triangle's named points;
    conv397.py converts a dump to a model file usable with `file` mode), ej412 (order; NCSNQ, NCSNQe), cexcheck397.py.
    verdict397: **cc414** (one-hot SNQ = every edge atom fails NextOutQ, SNQe mutant); small-lattice corpus = the 14
    factory lattices (verdict397/lat_N*.json, n = 25–34) and 58 abstract dumps (verdict397/small/s_*.json, n = 19–28),
    run with `python3 cc414.py 2 SNQ,SNQe none file <lat>` (seconds to ~1.5 min each).
    direct398: cc415 (SH/SHe SomeHigh, HN/HNl HighNext), cc416 (HJP/HJPa), cc417 (HGB/HGBh/HGBp hinge top ≤ J),
    cc418 (QLE/QLEn; SHn, SNQn = forms with region HT switched off), cc419 (QD/QDe/QDn QDom), cc420 (QC/QCn QChain),
    all one-hot from cc414; **ej413** (order, from the brief's ej412: NCSH/NCSHe, NCHN/NCHNl, NCQD/NCQDe); run scripts
    run.sh–run6.sh over the small-lattice corpus with absolute paths.
    direct399: cc421 (QM/QMn QMax, HD/HDn HighDom; env PCDROP=chf,cap,min1 drops frame clauses — the QD/HD next-atom
    witness lacks UTx(t0), exact only inside W_PC), cc422 (SF/SFe/SFn SomeFull, QE/QEn, FD/FDn FullDom), ej414 (order:
    NCQM, NCSF/NCSFe, NCQE).
    direct400: cc423 (QEo/QEx own/other-atom HT), cc424 (QEn1/QEp1 next/previous atom HT), ej415 (order: NCQEx, NCQEo
    via the selected atom SELj with the existing oth/loc region guards).
    brief401: **cc8b** (one-hot, cc8 + flags BY0, AZ0, RTj, EHj, AHj, STj; columns HY, JE1/JE2/JE3), abs401 (fixed-lattice
    triangle search), rungs401/stages401/lat401/jebank401 (brute force), gen401.py and gl401.py (generic lattices).
    verdict401: **ej401** (order = brief375 ej375 + columns JE1/JE2/JE3 + FIX=model.json fixing F), vrf401.py (worker brute
    force: hub, bridges, CycCover, HT_0; part2: full rows in R_1, HB, HO, JDu).
    cc8–cc20 (verdict375–direct379): world flags BRm, BTN/BCN, EJB/EJL, EJBc, EJF/EJFl (cc19, k-general), EJFs (cc20).
  - cc6 (direct368, +AB0), cc7 (direct369, +RUj), **tg.py** (verdict370 = cc7 + TGm/EGm/M3m/M1m/M0m: induced m-cycle by one-hot positions, t forced to be the exact meet at height k − 2; k = 3 runs take 1–1.7 h per column pair).
  - ex47 and cc4 logs do not print the parsed flags; a mispatched flag silently runs HU alone (one such BL0 run in §34.3z³⁶⁶ was caught and discarded).
- **Abstractions:** absmcc/abs2/abs3 (direct359), em.py (verdict360, from abs3), hu.py (verdict362, from em), and the
  brief's sc/sc2 (one-hot on cc2) and edge.py.
- **Brute-force re-checkers:** verify344 … verify370w.py, verify371.py, ejcheck.py, verify372.py, dom373.py (PEAKs, domination peaks, SINKs, PeakDominator, HT-up at sinks and valleys), verify374.py (flat lines, LH and flat-HT violators of triple-free cycles), one per round with refutations. **ej4.py** (direct374 = ej3 + TQ/TR: HT at t only above flat / non-flat lines; dump names include `_pN`). Brief run 47's ej373 (order lineage, +HY/PS/PM/SW/SV), pointer373 and verify373 are in brief373/probes; ej-family dump names ignore `only`/`part`, so parallel runs on one corpus overwrite each other's models. Brief run 46's ex370 (order lineage, +TG/EG/M1/M1x/M2/M3) and hu370 (abstraction) are in brief370/probes.

## 8. NEXT — after §34.3z⁴⁴⁰ (direct round: EGA does not localize)

- C1 (world) at k = 2 ⟸ EGS_HU0XE ⟸ EGA_HU0XE [P c1World_of_edgeGfpStageHU0XE_all; both in two encodings, 72–128,
  power on both branches]. On J_C = ⊤ the XE form suffices (EGS⊤_XE).
- EGA's per-edge conclusion uses HT at non-adjacent edge atoms and the cycle (§34.3z⁴⁴⁰): no single-edge or
  neighbour-local form holds. The hinge at one edge atom (hingeK_U at s = m) cannot be the whole proof.
- Refuted: a-route only; a witness in [m, λ_c ⊔ λ_e]; canonical witnesses (samples); the local forms above.
- Decisive open step (union-to-single): XE at all edge atoms gives ⊤ ≤ ⨆ F(m_i, ⊤) by points of R_1
  (phi_top_of_xe); EGS needs one point of R_2 whose gfp holds two consecutive lines.

Next round: brief run 74 on proving EGS_HU0XE (or EGA, or EGS⊤_XE on its branch). Two direct rounds since brief run 73;
the second added no rung, and the localizations repeat the signature (asking one structure to carry the conclusion).
The brief gets EdgeGfp.lean, HubUF.lean (phi_top_of_xe, cover_prop), HingeOut.lean, CycleAtom.lean, the testers bk439 /
bk440 / enc438, and the refuted list.

Owed:
-1. §34.3z⁴²⁹: a second encoding of C1 (world) on the ten non-distributive 47-element lattices; HDX / TY in the element
   encoder (exact T_y) on the same lattices.
0. Killed by a worker restart in §34.3z⁴⁰¹: ej401 EdgeJoinStage_2 on gl_U8_R2_s1 (gl_U7_R3_s4: done §34.3z⁴¹⁵); EntryC1 and AHC1 on
   gl_U8_R2_s1 (ARoute on #18: done in §34.3z⁴⁰², 8993 s). (bk417 and enc417 make these cheap on every distributive lattice.)
1. EntryC1(2) and AHC1(2) on #18 (two encodings; gl_U7_R3_s4 done in §34.3z⁴¹⁷); EdgeJoinStage_2(2) on #14 and on a wider
   generic lattice (gl_U8_R3_s2, 84 elements; gl_U7_R5_s5, 128).
2. Generic lattices with room at k = 3: every k = 3 rung (MaxDepth, RelUpBand, TopBandH(3), Bridge(3), CycleBridge,
   StageC1(3), FlatLineGap(3)) was decided on #11/#18 only, the kind of corpus that just failed at k = 2.
   §34.3z⁴¹⁷: bk417 at K = 3 has C1 (world)(3) unsat on 48, 53 and HU_2 ∧ AH_2 unsat on 48, 53, 84, with no mutant run
   (silent); enc417 is k = 2 only.
3. A second SAT encoding of each §34.3z⁴⁰¹ refutation is not needed (each is a replayed model), but the triangle models
   (abs401) were found by one search only; a worker abstract search on gen28's shape would show how common they are.
4. Carried over, moot unless a surviving rung needs them: everything listed as owed under §34.3z³⁷⁵–⁴⁰⁰ (TraceResChange,
   ResLine on #14, JTMUB/JDO second encodings, HeadGapNxt, QE siblings) concerned rungs now refuted or pointless.

## 9. Source caveats found while rebuilding

- (§34.3z⁴⁰¹) The TopBandW entry said "the k=2 counterexample has ⊤ ∈ R_2"; no such counterexample was on file. The k = 2
  counterexample is `s401_topbandw_k2_U8R4`, with ⊤ ∉ R_3.

- §34.3z³⁴⁷ says `ohAt_lt_five`'s certificates use `native_decide`. The Lean sources use `bv_decide`: `native_decide`
  appears only in a LateCover.lean comment. Both add `Lean.ofReduceBool`.
- §34.3z³⁶³ says "OHAt is a theorem at heights ≤ 4". With standard axioms only H < 4 is proved (`ohAt_lt_four`). H = 4
  needs `bv_decide` (`ohAt_4'`). `nb_le_four` covers h u ≤ 3 only.
- `noClosedCycleK_up` (StageHinge.lean) assumes HT at high columns ≥ s; only its proof is confined to columns above a line, which `noClosedCycleK_upL` (EdgePolygon.lean) states (brief runs 46, 47).
- TopBandW, TopBandH, UpBandC1, RelUpBand, MaxDepth, CycleBridge, BotCycleH, GapTwo, TripleGap, FlatTriple are paper names
  with no Lean `def` (brief run 46).
- §34.3z³⁶²'s "39 open configurations" span three corpora: closure 6 12 9 40 has 5, tall 8 4 1 24 has 6, closure 7 14 10 20 has 28.
- Supersessions within the log:
  - §34.3z³⁵³–³⁵⁶ k = 3 support for C1, TightPoly/HTPoly and CycCover came from corpora with no open shapes (§34.3z³⁶⁰).
    HTPoly and CycCover (HT-only) are refuted at k = 3 by `s360_lmcc_k3_h6`.
  - §34.3z³⁵⁷ refutes the brief's "SinkCell is ResGood restated".
  - §34.3z³⁴⁴ corrects the old frontier's "BackGood1 (equivalently RestartGood)".
  - §34.3z³⁵⁷ corrects §34.3z³⁵⁵'s "C1 ⟸ CycCover + noCycleK_world": HT must be read locally.
- The build count is 1478 jobs at §34.3z³⁵¹ and 1502 at §34.3z³⁶³; §34.3z³⁶⁶ rebuilt from scratch in a fresh container:
  1502 jobs, the lineage lemmas checked for standard axioms.
