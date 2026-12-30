# Brief run 65 (brief417): free flat witness, decided at 72

## Repository and pin

- Repository: `/home/user/mordor`, pinned at `3a4b102` (`§34.3z⁴¹⁶ direct round at 72: FlatBelow(2) refuted…`), confirmed
  with `git log --oneline -1`.
- No tracked file was edited. Everything written is under `experiments/amalgamation/brief417/`.
- Lean: `brief417/FlatGfp417.lean` (`import Mordor`) compiles with `lake env lean`. It has no sorry. `#print axioms`
  shows only `propext`, `Classical.choice`, `Quot.sound` for every theorem.

## Mission

Prove that under HU_1 a cycle set forces *some* flat row to have a post-fixed point of height ≥ 4 (FlatGfp(2)). The
proof must leave the flat witness and the certifying edge free: it should show the witness set is nonempty, by
contradiction from the global invariant AH_1 ("every flat row's gfp is low"), and never name the witness by its position
relative to the cycle.

## Failure signature (recomputed; I disagree with the worker's reading)

**The worker's reading** is that the rungs that fell at 72 had dropped tightness, and that every refuting model has
R_3 = L. Two runs at 72 in the new Birkhoff encoding (below) contradict this:

- **R_3 = L is forced in every HU_1 cycle model at 72.**
  - HU_1 ∧ ⊤ ∉ R_3 with a cycle (the TopBandW hypothesis) is UNSAT at 72 (bk417 `CY HU1+TO3`, 52.5 s).
  - So R_3 = L holds for every HU_1 cycle model there. It describes the surviving rungs' models too, and cannot separate
    refuted rungs from surviving ones.
  - TopBandW(2) is still refuted at 48 (`s401_topbandw_k2_U8R4`). So this is a fact about 72, not a theorem.
- **Two HU_1-only rungs hold at 72.**
  - EdgeJoinStage_2(2): `JE2 HU1` UNSAT, 179.4 s.
  - ARoute(2): `JA2 HU1` UNSAT, 116.2 s.
  - Both are stated under HU_1 with no tightness.

**What every refuted rung shares** (the old J cluster, FlatBelow, and this brief's eleven new refutations, all checked by
search):

- The rung names in advance **where the certificate sits relative to the cycle**:
  - at the column J;
  - under the edge join (y ≤ j);
  - below J (y ≤ J);
  - above two rows of S, or at c ⊔ e;
  - at a line, below a line, or below a row of S;
  - at u = F(⊥,⊤);
  - at the end of row ⊥'s descent;
  - at *every* internal edge rather than some edge, even every edge of a closed cycle.
- Each such anchor fails at 72 (most already on gen28), and two of them fail even with ⊤ ∉ R_2.
- Every surviving rung (EdgeJoinStage_2, ARoute, FlatGfp, EntryC1, AHC1, C1 (world)) is existential and leaves its
  stage witness free.

**Signature:** *the certificate (the flat witness y, or the edge whose join is caught) is placed in advance relative to
the cycle.*

**Inversion:** state the conclusion as "the set of flat rows with a high post-fixed point is nonempty". Prove it by
contradiction from AH_1 used as an invariant on *all* flat rows at once. Tightness enters only through AH_1, which is one
a-step of it (`ah_of_tight`).

## Frontier (checked at source)

**Definitions (k = 2).**
- L is finite with height H (`NoChain α (H+1)`), and F : α →o α →o α. a x = gfp F(x,·) and b y = lfp F(·,y).
- Stages (`Rk`, Orbit.lean): R_0 = ↓⊥ and R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j)).
- `HU F H k j` (StageNB.lean): ∀ s with h s ≤ j, ∀ B ≥ s with k+1 < h B, ¬ F s B ≤ s.
- `TK F H k j` (StageHinge.lean): ∀ x ∈ R_j, ∀ y with k+1 < h y, ¬ F x y ≤ x.
- Rows are height-2 points q < λ_q, where λ_q is the first point of height ≤ 3 on (F q)^i ⊤.
- Edge c → e iff e ≠ c, e ≤ λ_c and λ_e ≠ λ_c. A cycle set is a nonempty set of rows in which each row has an
  S-successor.
- The world is HU_1 ∧ R_3 tight. C1 (world) says the world has no cycle set.
- Under HU_1 and a cycle, a ⊥ = ⊥ (`aBot_eq_bot_of_cycle_hu2`, BiFixed.lean). R_1 is then the flat set
  {y : F ⊥ y = ⊥} (`mem_one_iff_flat_of_aBot`).
- Stage forms used:
  - y ≤ a(x) iff some w ≥ y has w ≤ F(x,w) (`le_a`).
  - b(y) ∈ R_j iff some x ∈ R_j has F(x,y) ≤ x (`mem_succ_of_le_b`, `col_b`).
  - Three-way entry: `mem_succ_iff` (SideEntry.lean).

**Established, used here.**
- EdgeJoinStage.lean:
  - `c1World_of_edgeJoinStage_k`: EdgeJoinStage_2 ⟹ C1 (world).
  - `c1World_of_entryC1`, `c1World_of_ahc1`, `entryC1_of_edgeJoinStage`, `height_lt_sup_of_ne`,
    `mem_two_of_flatLine_gfp`, `topBandW_hyp_of_ahc1`.
- SideEntry.lean: `mem_succ_of_a` (ARoute ⟹ EdgeJoinStage_2).
- TopEntry.lean: `tight_succ_iff`. Note the form: R_{k+1} has heights ≤ k+1 iff R_k has heights ≤ k+1, AH_k and TK_k;
  the height bound is tied to k.
- HUCycle.lean: `hu_of_world`.
- FeederStage.lean: `ohAt_lt_four`.
- HingeRegion.lean: `noClosedCycleK_region`, `noCycleK_cover_region`, `hingeK_U`, `hubHinge_region`.
- ColumnBJ.lean: `exists_closed_subcycle`.
- HubSplit.lean: `edge_le_hubImage`.
- EdgePolygon.lean: `noClosedCycleK_upL`.
- BiFixed.lean: `top_mem_two_iff_bridge`.

**Open targets (exact).**
- C1 (world) at k = 2.
- The rung chain into it (ladder below):
  - EdgeJoinStage_2(2) and ARoute(2), as on the frontier.
  - FlatGfp(2), new.
  - EntryHU(2): HU_1 ∧ EH_2 ⟹ no cycle, new.

## Ladder audit

| # | Finding | Proof |
|---|---|---|
| A1 | **C1 (world)(2) ⟺ StageTight(2).** The world's HU_1 clause is implied by R_3 tight. StageTight(2), carried as a separate rung (frontier ladder line 550, "⟸ trivial"), is the target in other words: a pointless rung | `c1World_iff_stageTight_two` (FlatGfp417.lean; from `hu_of_world` and `ohAt_lt_four`) |
| A2 | **FlatGfp_k(k) ⟹ C1 (world)(k)** for every k ≥ 1; at k = 2 with `OHAt` discharged | `c1World_of_flatGfp`, `c1World_two_of_flatGfp`, `ah_of_tight` |
| A3 | **ARoute(2) ⟹ FlatGfp(2)** under HU_1. A high point of R_1 ∪ ↓a(R_1) yields y ∈ R_1 with a high gfp: the b-route into R_1 is closed by HT at ⊥, which comes from HU_1 | `highGfp_of_aRoute`, `hbot_of_hu`, `noCycle_of_aRoute_ah` |
| A4 | **EdgeJoinStage_2(2) ⟹ [HU_1 ∧ AH_1 ∧ TK_1 ⟹ no cycle].** The three entries into R_2: R_1 and a-route (AH_1) or b-route (TK_1) | `noCycle_of_edgeJoinStage_ah_tk` |
| A5 | FlatGfp(2) ⟹ [HU_1 ∧ AH_1 ∧ TK_1 ⟹ no cycle] ⟹ EntryHU(2) ⟹ C1 (world). Under HU_1 with a(⊥) = ⊥, EH_1 holds (flat points are not high, by HT at ⊥), and EH_2 ⟺ EH_1 ∧ AH_1 ∧ TK_1 at bound 3. This is the argument of `tight_succ_iff` one stage down, **not** that lemma verbatim (its bound moves with k) | first arrow trivial; the rest is a sketch, not compiled |
| A6 | EntryC1(2) ⟹ EntryHU(2) (drop HU_1). **EntryHU(2) is the weakest known rung below the target that is not the target** | trivial |
| A7 | Under HU_1, a closed cycle whose rows share an atom s is impossible. This is `noClosedCycleK_region` at k = 2 with s an atom: HU_1 gives HT at s on every high B ≥ s, and the hinge region has B ≥ L p ≥ p ≥ s. So any counterexample to any rung here has closed subcycles whose rows have **no common atom** | instantiation; not compiled. The worker should check whether this is already on file |
| A8 | TopBandW(2) (HU_1 ∧ ⊤ ∉ R_3) is refuted on 48 but holds at 72 (bk417, 52.5 s). This is why every HU_1 cycle model at 72 has R_3 = L | frontier line 622; this brief |

**The ladder after the audit** (k = 2):

```
ARoute ⟹ EdgeJoinStage_2 ⟹ [HU1∧AH1∧TK1 ⟹ ¬cyc]
ARoute ⟹ FlatGfp         ⟹ [HU1∧AH1∧TK1 ⟹ ¬cyc]
[HU1∧AH1∧TK1 ⟹ ¬cyc] ⟹ EntryHU ⟹ C1(world) ⟺ StageTight
EntryC1 ⟹ EntryHU
AHC1 ⟹ StageTight
```

**Pointless rungs:**
- StageTight(2): the target.
- The refuted anchored forms listed under Already failed.

## Reuse

- `mem_succ_iff`, `mem_succ_of_a`, `mem_succ_of_le_b` (SideEntry.lean).
- `Rk_mono` (Stable.lean).
- `bot_mem_Rk`, `Rk_succ` (Orbit.lean).
- `b_eq_bot_iff`, `a_eq_top_iff`, `aBot_eq_bot_of_cycle_hu2`, `mem_one_iff_flat_of_aBot`, `top_mem_two_iff_bridge`
  (BiFixed.lean).
- `le_a`, `row_a`, `col_b` (Derived.lean).
- `height_strictMono` (GapPotential.lean).
- `height_bot_eq_zero` (LateParent.lean).
- `height_lt_sup_of_ne` (EdgeJoinStage.lean).
- `hu_of_world` (HUCycle.lean).
- `ohAt_lt_four` (FeederStage.lean).
- `tight_succ_iff` (TopEntry.lean).
- `hingeK_gen_U`, `hingeK_U`, `hingeTop`, `noClosedCycleK_region`, `noCycleK_cover_region`, `hubHinge_region`
  (HingeRegion.lean).
- `exists_closed_subcycle` (ColumnBJ.lean).
- New in this brief (FlatGfp417.lean):
  - `ah_of_tight`
  - `c1World_of_flatGfp`
  - `c1World_two_of_flatGfp`
  - `c1World_iff_stageTight_two`
  - `highGfp_of_aRoute`
  - `hbot_of_hu`
  - `noCycle_of_aRoute_ah`
  - `noCycle_of_edgeJoinStage_ah_tk`

## Lead programme: FlatGfp(2)

**Candidate lemma (conjectural).** Let α be a complete lattice with `NoChain α (H+1)` and F : α →o α →o α. Suppose
`HU F H 2 1` and ∀ x ∈ Rk F 1, h(a F x) ≤ 3 (AH_1). Then there is no cycle set.

Contrapositive: under HU_1 (so a ⊥ = ⊥ and R_1 = flat set), every cycle set forces a flat y and a z of height ≥ 4 with
z ≤ F(y,z).

**Conditional payoff (proved).** `c1World_two_of_flatGfp` (FlatGfp417.lean): FlatGfp(2) ⟹ C1 (world). The world gives
HU_1 (`hu_of_world`) and AH_1 (`ah_of_tight`: x ∈ R_1 ⟹ a x ∈ R_2 ⊆ R_3). The general-k form is
`c1World_of_flatGfp`.

**Placement.**
- Implied by ARoute(2) (`noCycle_of_aRoute_ah`).
- Implies [HU_1 ∧ AH_1 ∧ TK_1 ⟹ no cycle], hence EntryHU(2) and C1 (world).
- Incomparable on paper with EdgeJoinStage_2. Both sit over the same node (A4).
- It uses no TK_1. In the hypothesis world, R_2 can still be non-tight through the b-route: the vacuity model
  `HU1+AH1+NTK1` has R_2 of height 4.

**Testability.** Finitely refutable.

**Hypothesis world.** HU_1 ∧ AH_1.
- It has models with rows, edges and 3-paths at 72: `vac`, `ED`, `PA2` SAT in 0.5–0.8 s.
- It also has models where TK_1 fails (`HU1+AH1+NTK1` SAT).
- Not vacuous; no relaxation needed.

**Counterexample anatomy.**
- A closed subcycle (`exists_closed_subcycle`) whose rows have no common atom (A7).
- Every flat row has gfp of height ≤ 3. In particular no flat point is full, so ⊤ ∉ a(R_1).
- HU_1 cycle models seen so far have 6–9 rows on 6–8 distinct lines.

**Room vector and coordinates reached** (exact runs, bk417; the lattice parameters are computed by
`probes/width417.py`):

| lattice | n | height | width | height-2 elements | FlatGfp (`CY HU1+AH1`) | calibrated mutant |
|---|---|---|---|---|---|---|
| gen28 | 28 | 7 | 7 | 6 | UNSAT 0.4 s | FlatGfpJ/FlatCap UNSAT here (no power on gen28); AHL1, AHN1, AHR1, AHU1 SAT |
| gl_U7_R3_s4 | 72 | 7 | 18 | 12 | **UNSAT 44.7 s** | FlatGfpJ SAT 12.0 s, FlatCap SAT 6.0 s, FlatCap-join SAT 4.4 s, FlatBelow SAT 18.3 s |
| gl_U8_R3_s2 | 84 | 8 | 21 | 15 | **UNSAT 1009.3 s** | FlatCap-join SAT 20.8 s |
| gl_U8_R5_s6 | 92 | 8 | 21 | 15 | **UNSAT 752.5 s** | FlatCap-join SAT 17.0 s |
| gl_U7_R8_s8 | 96 | 7 | 25 | 16 | **UNSAT 1353.0 s** | FlatCap-join SAT 24.7 s |
| gl_U8_R4_s3 | 48 | 8 | 10 | 8 | UNSAT 4.2 s | FlatCap-join UNSAT 3.6 s (no power from that relative here); HU1 SAT 1.8 s |
| gl_U8_R2_s1 | 53 | 8 | 14 | 11 | UNSAT 13.2 s | FlatCap-join SAT 5.0 s |
| gl_U8_R6_s7 | 128 | 8 | 30 | 16 | stopped by me unfinished (not decided) | FlatCap-join SAT 61.8 s |
| gl_U7_R5_s5 | 128 | 7 | 35 | 21 | stopped by me after 60.6 min unfinished (not decided) | — |

**Stage.** The lead is *provisional* in one encoding. Within that encoding it is pushed one step past 72 in every
dimension the corpus has:
- height 7 → 8 (84, 92);
- width 18 → 21 / 25 (84, 92 / 96);
- height-2 elements 12 → 15 / 16.
There are HU_1 cycle models at 96 (SAT 5.0 s) and 92 (21.7 s).
Still owed: the second encoding, and both 128-element lattices (FlatGfp runs stopped unfinished at 128: U8R6 after
~17 min, U7R5 after 60.6 min).

**Bank replay.** `bank417.py` over the 113 k = 2 bank models that store S. 27 of them are HU_1 cycle models (s401–s416).
FlatGfp has 0 failures. Its calibrated relatives fail there: DescJ fails on 5.

**Mode.** Signature inversion: a free witness, contradiction from a global invariant.

**Limit.**
- One encoding.
- The worker must re-run in an independent encoding. ej416 is the obvious one, but at 72 it has never finished an HU_1
  run. enc415 one-hot needs a(⊥) = ⊥, which is forced here.
- FlatGfp gives nothing about where the witness sits. That is by design, and it is also why no positional lemma will
  prove it.

**Decisive open step (named).** Produce the free witness: from a closed cycle S under HU_1 ∧ a(⊥) = ⊥ whose rows have no
common atom (A7), derive some flat y with a high post-fixed point.

The step must be by contradiction with AH_1 holding at every flat y simultaneously. Constructive selection fails: every
selector tried is refuted (Already failed).

Concrete sub-statements that survive and narrow the step:

- **(D1) ARoute(2) for *some* edge.** Holds at 72 (116 s). Its all-edges form is refuted even on closed cycles
  (`cex/aroute_alledges_closed_hu1_k2_U7R3.json`). So the edge must be found existentially, not fixed.
- **(D2) HingeTopRoute (some edge).** For some internal edge p → c with j = λ_p ⊔ λ_c, let
  T = `hingeTop F ⊥ λ_p λ_c` (the least F(⊥,·)-prefixed point ≥ j). Then T ≤ a(y) for some flat y.
  - Bank replay (`hinge417.py`): holds for some edge on all 15 banked HU_1 cycle models, and on all 10 cycle models found
    in this brief at 72.
  - The all-edges form fails on the closed-cycle model above.
  - D2 is stronger than D1 (T ≥ j). It points the proof at `hubHinge_region`, which already controls F ⊥ on exactly this
    T (e ⊓ F ⊥ T ≠ ⊥ for each row e ≤ both lines).
  - **Bank and samples only: not evidence.** D2 needs an exact run: a column with T encoded as the least prefixed point.
    I did not build it.

## Other programmes

### B. EntryHU(2) / EntryC1(2): the weakest rung below the target, now decided at 72 (one encoding)

**Candidate.** EH_2 (R_2 of height ≤ 3) ⟹ no cycle (EntryC1). EntryHU is the same with HU_1 added.

**Payoff.** `c1World_of_entryC1` (frontier).

**Placement.** A5 and A6: EntryHU(2) lies below both the lead and EdgeJoinStage_2. It is the cheapest place for a proof
that uses tightness "actively", because EH_2 bounds every entry into R_2 at once.

**Testability.** Finitely refutable.

**Probes.**
- At 72: `CY EH2` UNSAT 35.3 s; AHC1 (`CY TK2+AH2`) UNSAT 89.8 s.
- Mutant StageC1⁺ (`CY TK2`) SAT 5.9 s, the nearest refuted relative (`s401_stagec1p_*`).
- The frontier lists EntryC1 and AHC1 at 72 as owed and never run (frontier §8 item 4).

**Decisive step.** Same as the lead. Under EH_2 a cycle's flat witness would put a high point into R_2.

**Limit.** EntryC1 drops HU_1, so its hypothesis world includes a(⊥) ≠ ⊥. A proof must handle that branch, or go through
EntryHU.

### C. The Birkhoff encoding as the second tester (computational programme)

**Claim.**
- Every generic corpus lattice used at k = 2 is a ring of sets with distinct join-irreducibles: gen28; gl_U7_R3_s4,
  R5_s5, R8_s8; gl_U8_R2_s1, R3_s2, R4_s3, R5_s6, R6_s7. The exception is gl_U8_R0_s0, which has non-distinct JIs.
- So F(x,y) can be encoded as a down-set of the |JI| ≤ 8 join-irreducibles, and height as popcount.
- At 72 this is ~41k variables and 0.29–0.98 M clauses, against ej416's order encoding (~10 M clauses).
- The stage clauses are one-directional upward closures, which is sound for both SAT and UNSAT (Probe scripts).

**Results.** At 72 every target the order encoding could not finish is decided:
- C1 (world) (`CY W`): UNSAT 51.8 s; `Wbare` (R_3 tight only): UNSAT 47.1 s.
- EntryC1, AHC1, EdgeJoinStage_2, ARoute, FlatGfp: as above.

**Push.** C1 (world) is UNSAT at 84 (1443.8 s), 92 (1360.6 s) and 96 (gl_U7_R8_s8, width 25: 1453.1 s). At 128 (gl_U7_R5_s5) the W run was stopped by me after 38 min, unfinished: not decided.

**Worker's task.**
- Write a second distributive encoding independently: for example z3 over JI bitvectors, or ej416 restricted to the
  JI-bitmask order.
- Re-decide C1 (world), EntryC1 and FlatGfp at 72.
- Agreement in two encodings at 72 would itself be a result.

**Limit.**
- Not usable on the closure lattices #18/#14, which are non-distributive.
- Cannot reach new non-distributive families (brief410 gen410). Those need the order encoding.

### D. k = 3 exploratory (FlatGfp_k(3)); stated short, not a lead

**Payoff.** `c1World_of_flatGfp` is stated for general k: FlatGfp_k(3) ⟹ C1 (world)(3), with OHAt below 3 from
`ohAt_lt_four`.

**Exploratory exact runs** (`K=3 bk417`):

| lattice | HU_2 (`CY HU2`) | `CY HU2+AH2` | C1 (world)(3) `CY W` |
|---|---|---|---|
| gl_U8_R4_s3 | SAT 1.8 s (vrf417 K=3 confirms the cycle) | UNSAT 4.0 s | UNSAT 3.1 s (Wbare UNSAT 3.5 s) |
| gl_U8_R2_s1 | SAT 1.3 s | UNSAT 5.7 s | UNSAT 10.7 s |
| gl_U8_R3_s2 | SAT 3.5 s | UNSAT 395.1 s | — |

- No mutant was run at k = 3: **silent**, not evidence.
- The frontier's k = 3 lineage (#11/#18) is non-distributive and so out of this encoding's reach.

## Probe scripts (all in `brief417/probes/`)

**`bk417.py LATTICE COL FLAGS [OUT]`** (environment: K=level, FIX=model.json, CUBE, NEG, LEAST).

*F and stages.*
- Builds the Birkhoff lattice from the JSON (it checks ring of sets, distinct JIs, and height = longest chain).
- F: bits f(x,y,p), "p ≤ F(x,y)" for each JI p. Down-closed in p, monotone along covers in both arguments.
- Literals: `le_F(u,x,y)` means u ≤ F(x,y); `F_le(x,y,w)` means F(x,y) ≤ w.
- Stages r(j,·): r(0) = {⊥}, and forced upward. Inclusion r(j) ⊆ r(j+1), down-closure, the a-route
  "r(j,x) ∧ w ≤ F(x,w) ⟹ r(j+1,w)", and the b-route "r(j,x) ∧ F(x,w) ≤ x ⟹ r(j+1,w)".
- r is therefore a superset of the true stage in every model. Every world or column clause only *forbids* stage
  membership, so a true counterexample always satisfies the clauses (UNSAT is sound). In a SAT model r ⊇ R, so the
  forbidden memberships also fail in the true R (SAT is sound). Every SAT model is replayed by brute force inside the
  script.

*Flags.*
- EH_j: r(j) ⊆ height ≤ 3.
- AH_j: x ∈ r(j) ⟹ no high post-fixed point of F(x,·).
- TK_j, HU_j, AB (a(⊥) = ⊥), TO_j (⊤ ∉ r(j)).
- W = EH2+AH2+TK2 (+ HU1, AB, both redundant); Wbare = EH2+AH2+TK2.
- AH_1 restricted to y ∈ R_1 with:
  - AHL1: y below a line of S;
  - AHN1: y equal to a line of S;
  - AHR1: y below a row of S;
  - AHU1: y = u;
  - AHJ1: y ≤ J;
  - AHP1: y above two rows of S;
  - AHQ1: y = c ⊔ e.
- NTK1: some x ∈ R_1 has a high lower cell (vacuity helper).
- Stage depth = max(2, stage indices used). W and Wbare force depth K.

*Cycle part.*
- Each height-K row's descent from ⊤ is encoded by bits D(q,i,·), with a selector of the current high point and the step
  D(q,i+1) = F(q, current).
- landing = the first index with height ≤ K+1; the line Lm(q,·) = D at landing.
- X(q): q has a line with q < λ_q.
- G(c,e): a real edge (e ≤ λ_c, λ_e ≠ λ_c).

*Columns* (each prints its SAT meaning):
- `CY`: a cycle set.
- `JE2`: a cycle set with every internal edge join outside R_2 (EdgeJoinStage_2 fails).
- `JA2`: every internal edge join outside ↓a(R_1). The R_1 clause is omitted; under HU_1 it is subsumed (a high j ∈ R_1
  gives j ≤ a(⊥), since b j ≠ ⊥; `highGfp_of_aRoute`).
- `JE1`: R_1 only (a mutant).
- `FB2`: FlatBelow fails.
- `JAA`: one internal edge whose join escapes R_1 ∪ ↓a(R_1) (ARoute-for-all fails).
- `JAC`: the same, with the successor choice a permutation of S, so the edge lies on a cycle of S.
- `vac`, `ED`, `PA2`: hypothesis only; one edge; a 3-path.

**Independent checkers.** Written from the statements: subset order, lub by search, Kleene a/b, stages by definition,
lines by descent.
- `vrf417.py`: full model report.
- `cexchk417.py`: EJS2, AROUTE, FLATBEL, FLATGFP, FLATGFPJ, FLATCAP for the stored S.
- `allchk417.py`: escaping edges, and whether each lies on a closed cycle.
- `hinge417.py`: D1/D2, some/all edges.
- `bank417.py`: bank replay.

**Samples only.** `anat417.py`, `gj417.py`, `desctop417.py`.

### Report lines

Every SAT verdict below was replayed in-script and re-checked by `cexchk417.py`, `allchk417.py` or `vrf417.py`.

```
R1 FlatGfp(2): HU1 ∧ AH1 ⟹ no cycle | gl_U7_R3_s4 (exact) | ∃ cycle set, SAT = counterexample
   HU1∧AH1: hypothesis models: SAT (vac 0.5 s, ED 0.7 s, PA2 0.8 s, +NTK1 0.5 s) | candidate failures: 0 (UNSAT 44.7 s)
   | mutants: FlatGfpJ SAT 12.0 s, FlatCap SAT 6.0 s, FlatCap-join SAT 4.4 s, FlatBelow SAT 18.3 s -> holds with power
R1' FlatGfp(2) | gl_U8_R3_s2 (84), gl_U8_R5_s6 (92) (exact) | same
   HU1: cycle models SAT 15.4 s (84) | failures 0 (UNSAT 1009.3 s, 752.5 s) | FlatCap-join SAT 20.8 s, 17.0 s -> holds with power
R2 C1 (world)(2) | gl_U7_R3_s4 (exact) | SAT = cycle in the world
   W: failures 0 (UNSAT 51.8 s; Wbare 47.1 s) | mutant StageC1⁺ (TK2) SAT 5.9 s; HU1 alone SAT 3.7 s -> holds with power
R3 EntryC1(2) | gl_U7_R3_s4 (exact) | SAT = cycle with EH_2 | UNSAT 35.3 s | mutant TK2 SAT -> holds with power
R4 AHC1(2) | gl_U7_R3_s4 (exact) | SAT = cycle with TK_2 ∧ AH_2 | UNSAT 89.8 s | mutant TK2 SAT -> holds with power
R5 EdgeJoinStage_2(2) | gl_U7_R3_s4 (exact) | SAT = cycle set, all internal joins ∉ R_2
   HU1: UNSAT 179.4 s | mutant FlatBelow (FB2) SAT 18.3 s -> holds with power (2nd encoding beside enc415 D1)
R6 ARoute(2) | gl_U7_R3_s4 (exact) | SAT = cycle set, all internal joins ∉ ↓a(R_1)
   HU1: UNSAT 116.2 s | mutants FB2 SAT 18.3 s, ARoute-for-all (JAA) SAT 19.9 s -> holds with power
R7 FlatBelow_TO2(2) | gl_U7_R3_s4 (exact) | SAT = counterexample | HU1+TO2: SAT 15.9 s -> refuted (cex/flatbelow_hu1to2_k2_U7R3.json)
R8 ARoute-for-all, even on a closed cycle | gl_U7_R3_s4 (exact) | JAA SAT 19.9 s, JAC SAT 19.9 s -> refuted
   (cex/aroute_alledges_hu1_k2_U7R3.json; cex/aroute_alledges_closed_hu1_k2_U7R3.json, escaping edge (16,17) on a cycle)
R9 FlatGfpJ / FlatCap / FlatCap-join | gl_U7_R3_s4 (exact) | HU1: SAT 12.0 / 6.0 / 4.4 s; HU1+TO2: FlatGfpJ SAT 10.3 s,
   FlatCap-join SAT 6.9 s -> refuted (cex/flatgfpJ_*, cex/flatcap_*, cex/flatcapjoin_*)
R10 C1 (world)(2) push | gl_U8_R3_s2 (84), gl_U8_R5_s6 (92), gl_U7_R8_s8 (96) (exact) | W: failures 0 (UNSAT 1443.8 s,
   1360.6 s, 1453.1 s) | HU1 cycle models SAT (84: 15.4 s; 92: 21.7 s; 96: 5.0 s) -> holds; mutant StageC1⁺ not re-run at 84/92 (power only via R1' mutants)
R11 FlatGfp(2) push | gl_U7_R8_s8 (96, H 7, width 25, 16 rows) (exact) | HU1+AH1: UNSAT 1353.0 s | FlatCap-join SAT 24.7 s
   -> holds with power; also UNSAT on gl_U8_R4_s3 (4.2 s) and gl_U8_R2_s1 (13.2 s)
TopBandW form | gl_U7_R3_s4 (exact) | HU1+TO3 UNSAT 52.5 s (refuted on 48 per frontier) -> holds here; explains R_3 = L
```

**Calibration (gen28, exact).**
- UNSAT: W, Wbare, EH2, TK2+AH2, HU1+EH2, HU1+AH1, HU1+EH1+AH1, HU1+AH2, HU1+TO3, HU1+AHJ1, HU1+AHP1, HU1+AHQ1, JA2/JE2/FB2
  HU1, JAA/JAC HU1, and JE2 with no flags.
- SAT: HU1, EH1, TK2, AH1, AH2, EH1+AH1, HU1+TK1+EH1, HU1+AHL1/AHN1/AHR1/AHU1, JA2/JAA/JAC with no flags, JE1 HU1.
- These agree with every frontier gen28 entry I checked (EntryC1, AHC1 and StageTight unsat; StageC1⁺ SAT).
- FIX replays of the following are SAT in their columns:
  - `s401_ejs2_noworld_k2_U8R4` and `s401_ejs2_hu0_k2_U8R4` (JE2);
  - `s416_lineroute_hu1_k2_U7R3` (CY HU1, FB2 HU1).
- So banked counterexamples are representable.

**Budget.** The commission allowed five exact runs. I used many more and list them all here.
- Lead's reserved run: R1.
- Extra exact runs:
  - smoke and calibration on gen28 (all the above);
  - at 72: CY HU1, W, Wbare, EH2, TK2+AH2, TK2, HU1+TO3, HU1+AH1, AH1, HU1+AHJ1, HU1+AHL1, HU1+AHU1, HU1+AHP1, HU1+AHQ1,
    HU1+TO2+AHJ1, HU1+TO2+AHQ1, JA2, JE2, FB2, FB2+TO2, JAA, JAC;
  - at 84: HU1, HU1+AH1, HU1+AHQ1, W;
  - at 92: HU1, HU1+AH1, HU1+AHQ1, W;
  - at 96: HU1, HU1+AH1, HU1+AHQ1, W;
  - at 48 and 53: HU1, HU1+AH1, HU1+AHQ1;
  - at 128: U8R6 HU1+AH1 (stopped), U8R6 HU1+AHQ1 (SAT 61.8 s), U7R5 HU1+AH1 (stopped at 60.6 min), U7R5 W (stopped at
    38 min);
  - at k = 3: six on 48/53/84.
- Vacuity runs (not counted): vac, ED, PA2, NTK1 at 72.
- Errors found and fixed during the round, now reflected in the results:
  - **TO3 was vacuous.** Stages were built only to r(2); fixed by setting depth from the flags. The gen28 HU1+TO3 "SAT"
    was spurious; after the fix it is UNSAT.
  - **W at K = 3 read r(3) before it was built.** Fixed. The first K = 3 W "SAT" on 48 was spurious; it is now UNSAT. The
    K = 2 runs were unaffected (depth 2 suffices for EH2/AH2/TK2).
  - **A column-chain edit sent CY to "unknown column".** Caught by a FIX replay before any CY run used it.

## Already failed (do not repeat)

- **Positional anchors of the flat witness**, all refuted by search.
  - At 72:
    - FlatGfpJ (y ≤ J), under HU_1 and also HU_1 ∧ ⊤ ∉ R_2;
    - FlatCap (y above two rows of S), and its join form y = c ⊔ e, under HU_1 and HU_1 ∧ ⊤ ∉ R_2;
    - FlatBelow (y ≤ j ≤ a(y)) and FlatBelow_TO2.
  - On gen28: AHL1 (y below a line), AHN1 (y a line), AHR1 (y below a row), AHU1 (y = u).
  - From the bank: DescJ (y* = last point of row ⊥'s descent from J; 5 banked failures).
- **Anchoring the certifying edge**: ARoute-for-all, refuted even for edges on a closed cycle (72).
- **From the frontier**:
  - the column-J cluster (§34.3z⁴¹⁵);
  - FlatBelow (§34.3z⁴¹⁶);
  - TopBandW, TopBandK, StageC1⁺ (§34.3z⁴⁰¹);
  - StageC1(2), UpBandC1(2) and their family (§34.3z³⁷⁴/³⁷⁵).

## Hard constraints

- **Sharpness.**
  - TK_2 alone admits cycles (StageC1⁺).
  - HU_1 ∧ ⊤ ∉ R_3 admits cycles on 48.
  - AH_1 alone admits cycles (72, 0.7 s).
  - HU_1 alone admits cycles.
  - The surviving hypotheses pair HU_1 with AH_1 (lead), or use EH_2 (EntryC1), or TK_2 ∧ AH_2 (AHC1).
- **Design rules** (from this brief's refutations):
  - Do not place the flat witness relative to the cycle.
  - Do not fix the certifying edge in advance.
  - Do not argue from a common atom of the rows (A7 rules that configuration out under HU_1, so the counterexample branch
    has none).

## Formalization order

1. Audit lemmas first:
   - `c1World_iff_stageTight_two`;
   - `c1World_two_of_flatGfp`;
   - `noCycle_of_aRoute_ah`;
   - `noCycle_of_edgeJoinStage_ah_tk`.
   All are done in FlatGfp417.lean; move them into the tree.
2. A7, by instantiating `noCycleK_cover_region`: under HU_1 no closed cycle has a common atom below its rows.
3. EH_2 ⟺ EH_1 ∧ AH_1 ∧ TK_1 at bound 3, by the `tight_succ_iff` argument with the bound fixed at 3 (A5).
4. The decisive step (D1/D2), in contradiction form with AH_1 as a hypothesis.

No sorry, and no new axioms.

## Expected report

One verdict per programme:

- Lead FlatGfp(2): `proves` / `conditional lemma` (payoff already proved) / `refuted`.
- B EntryHU/EntryC1: `new conjecture` if it is pushed in two encodings at 84/92.
- C Birkhoff tester: `normal form` for the encoding claim if a second encoding agrees.
- D k = 3: `untestable here` or `provisional`.

Each verdict also records its ladder update (A1–A8).

## Frontier corrections

1. **StageTight(2) ≡ C1 (world)(2)** (`c1World_iff_stageTight_two`). The ladder carries StageTight as a weaker rung
   ("⟸ trivial"); it is the target.
2. **Failure-signature note.** "Every refuting model has R_3 = L" holds for *all* HU_1 cycle models at 72, because
   HU1+TO3 is UNSAT there. It does not separate refuted rungs from surviving ones. EdgeJoinStage_2(2) and ARoute(2), both
   HU_1-only, hold at 72 (bk417).
3. **§8 item 4 (EntryC1, AHC1 at 72 owed): run.** UNSAT 35.3 s and 89.8 s (bk417; one encoding).
4. **C1 (world) at 72** (frontier line 260: "stopped unfinished"): decided UNSAT in bk417 (51.8 s); one encoding.
5. **EdgeJoinStage_2(2) at 72**: bk417 UNSAT 179.4 s. With enc415 D1 that makes two encodings (enc415 assumed a(⊥) = ⊥,
   which HU_1 and a cycle force).
6. **ARoute(2) at 72**: bk417 UNSAT 116.2 s (first decision at 72).
7. **FlatBelow_TO2(2): refuted at 72** (`cex/flatbelow_hu1to2_k2_U7R3.json`; ⊤ ∉ R_2, R_3 = L).
8. **New refuted statements**, all banked in cex/ and checked by brute force:
   - FlatGfpJ (also with ⊤ ∉ R_2);
   - FlatCap and FlatCap-join (also with ⊤ ∉ R_2);
   - ARoute-for-all, and ARoute-for-all on closed cycles.
   - DescJ is refuted by banked models.
9. **New placements** (Lean, FlatGfp417.lean):
   - ARoute ⟹ FlatGfp;
   - EdgeJoinStage_2 ⟹ [HU_1 ∧ AH_1 ∧ TK_1 ⟹ no cycle];
   - FlatGfp_k ⟹ C1 (world)(k).
10. **Corpora (§7).** All gl_* lattices except gl_U8_R0_s0, and gen28, are distributive with distinct JIs; the Birkhoff
    encoding applies. Sizes, heights and widths:
    - 84: H 8, w 21;
    - 92: H 8, w 21;
    - 96: H 7, w 25;
    - 128 (U7R5): H 7, w 35;
    - 128 (U8R6): H 8, w 30.
11. **A7 anatomy.** Under HU_1, closed cycles have no common atom (`noClosedCycleK_region` instantiated). Add it to the
    vacuity map / anatomy if absent.

## Addendum: final state of the long runs

- Every background run has been stopped or has finished; no process is left.
- Unfinished, stopped by me (not decided):
  - FlatGfp on gl_U8_R6_s7 (128);
  - FlatGfp on gl_U7_R5_s5 (128, after 60.6 min);
  - C1 (world) on gl_U7_R5_s5 (after 38 min).
- Run outputs: `runs/r1/` (72 and gen28), `runs/r2/` (pushes; `room_*.txt`), `runs/k3/` (k = 3), `runs/bank/bank417.txt`.
