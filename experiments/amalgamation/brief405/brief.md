# Brief run 60 (brief405): JoinStage₂ by an unnamed flat witness, and room before trust

## Repository and pin

kaol/mordor at `/home/user/mordor`, commit `3fa18da` ("§34.3z⁴⁰⁴ direct: UStage2 and its a-route fail on gl_U8_R4_s3;
ChainCross_2 survives through the J != top branch"), checked with `git log --oneline -1`. Nothing tracked was edited;
everything written is under `experiments/amalgamation/brief405/`.

## Mission

Stop certifying one named chain point by one named route in two branches. Put the line join J itself into R_2 through
a flat witness whose existence is shown but whose location is not named (JBridge: some flat y has J ≤ F(y,J)). This
covers J = ⊤ and J ≠ ⊤ at once and gives PStage2 and J ∈ R_3 with no split. Count a run only where the corpus has a
point outside R_2, because R_2 = L in every HU_1 cycle model on #18 and #14.

## Failure signature (recomputed)

The worker's reading: each refuted route says where a witness sits (a line, an atom, a maximal flat point, a fixed step
count along a descent) and was supported on corpora later shown too narrow. §⁴⁰⁴ added a second pattern: a dimension
nobody tracked (h(u), b(u) = ⊤). I agree with both and make each sharper:

1. **Named point, named route, fixed index.** Since §³⁹⁹ every refuted rung certifies the stage of ONE named point of
   the column-J chain (p = x_1, u ≥ p, J) by ONE named route (flat; a(y) for a named y: a line λ_c, a maximal flat point,
   the last point of the row-⊥ descent; b) at a FIXED index (x_1 ∈ R_2, crossing at step 2). The J = ⊤ / J ≠ ⊤ split is
   itself a split on a named point (is p = u?). Each half is again a named-point statement (u ∈ R_2; F(⊥,p) = ⊥).
2. **The untracked dimension is R_2 ≠ L.** Every surviving rung has the form "some point lies in R_2 (or above J)". Any
   such statement is true for free in a model with ⊤ ∈ R_2 (`all_mem_of_top_mem`, here). TopBandK(2) (HU_1 ∧ ⊤ ∉ R_2
   exclude cycles) holds on closure 7 14 10 20 #18 (two encodings) and closure 7 18 10 20 #14 (one encoding),
   §34.3z³⁷⁵. So on #18 and #14 every HU_1 cycle model has R_2 = L, and ChainCross_2, CrossStep_2, PStage2, UStage2⊤ and
   JoinStage₂ are all true there for free. The mutants that failed there (ChainCross_1, "u flat", JFlat) are R_1 or
   flatness statements. They can fail without ⊤ ∉ R_2, so they showed the runs had power, never that they had room.
   Bank check (`runs/bank_room405.txt`, samples): of the 35 banked (HU_1 model, J) pairs, 21 (#18, #14) have R_2 = L,
   11 (gen28) have no point outside R_2 except points above J, and only **3 (all gl_U8_R4_s3) have room** for
   ChainCross_2 / CrossStep_2.
3. **Samples blind in exactly that dimension.** CrossStep_2 held in all 35 banked HU_1 models and failed on the first
   exact run with room (below).

Inversion: the property is moved off the named points onto J, and J's membership is reached by an existential flat
witness. No index is fixed. Before reading a run, check for room in the "outside R_2, not above J" dimension.

## Frontier

### Definitions (restated, checked at source)

k = 2, h = height. For q, λ_q = first element of height ≤ 3 on (F q)^i ⊤. Rows: h(q) = 2, q < λ_q. Edge c → e iff
e ≠ c, e ≤ λ_c, λ_e ≠ λ_c. Cycle set S: nonempty set of rows, each with an S-successor. J = ⋁_{c∈S} λ_c, p = F(⊥,J),
u = F(⊥,⊤). a(x) = gfp of F(x,·) (`Derived.lean`: `row_a`, `le_a`); b(y) = lfp of F(·,y) (`col_b`, `b_le`).
R_0 = ↓⊥, R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j)) (`Orbit.lean`: `Rk`, `Rk_succ`, `Rk_down`; `SideEntry.lean`:
`mem_succ_iff`: w ∈ R_{j+1} ⟺ w ∈ R_j ∨ ∃ x ∈ R_j, w ≤ a x ∨ b w ∈ R_j). HU_j (`StageNB.lean:103`, `HU F H k j`):
∀ s, h(s) ≤ j → ∀ B ≥ s, k+1 < h(B) → F(s,B) ≰ s. Under HU_1 with a cycle, a(⊥) = ⊥ (`BiFixed.lean`:
`aBot_eq_bot_of_cycle_hu2`), so R_1 = Φ = {y : F(⊥,y) = ⊥} (`mem_one_iff_flat_of_aBot`) and (here, `mem_two_iff_of_aBot`)
**R_2 = Φ ∪ ↓a(Φ) ∪ {x : b(x) ∈ Φ}**. Column-J chain x_0 = ⊥, x_{i+1} = F(x_i, J) reaches b(J) (`JoinStage3.lean`:
`colChain_eq_b`, `colChain_mono`).

### Established results used (checked at source)

- `JoinStage3.lean`: `c1World_of_joinStage3` (J ∈ R_3 for the line join of every HU_1 cycle set ⟹ C1 (world));
  `mem_succ_of_chainCross`; `chainCross_of_crossStep` (its hypothesis is `∀ x ∈ Rk F k, ¬ J ≤ x → F x J ∈ Rk F k ∨
  J ≤ F x J`, CrossStep over ALL x ∈ R_k); `chainCross_of_joinPost_stage`; `pStage2_of_split`, `chainCross_of_split`,
  `mem_three_of_split`; `botImage_mem_of_hub_mem`; `mem_two_of_b_flat`; `colChain_stab`, `colChain_eq_b`,
  `colChain_mono`. All present with the stated signatures.
- `EdgeJoinStage.lean`: `mem_two_of_flatLine_gfp` (F(⊥,l) = ⊥, w ≤ a(l) ⟹ w ∈ R_2), `mem_two_of_le_joinPost`.
- `EdgePolygon.lean`: `flat_bot_mem_one`. `SideEntry.lean`: `mem_succ_of_a`, `mem_succ_of_le_b`.
  `SingletonLowerTransfer.lean`: `mem_succ_of_b`. `Stable.lean`: `Rk_mono`. `BiFixed.lean`: `top_mem_two_iff_bridge`.
- §34.3z³⁷⁵: TopBandK(2) unsat on #18 (ej375 5162 s, cc8 4718 s; mutant TopBand(2) SAT in both) and on #14 (ej375
  7542 s; mutant SAT 955 s). The hypothesis there is HU_1 ∧ ⊤ ∉ R_2 ∧ a cycle of height-2 rows q < λ_q. Every cycle set
  contains a cycle, so this covers every HU_1 cycle set.
- §34.3z⁴⁰¹: TopBandK(2) refuted on gen28 (`s401_topbandk_k2_gen28`) and gl_U8_R4_s3 (`s401_topbandw_k2_U8R4`). Every
  refutation in the TopBandK family that I checked (`s401_topbandk_k2_gen28`, `s401_stagec1p_bifixed_k2_gen28`,
  `s401_stagec1p_k2_U8R4`, `s401_topbandw_k2_U8R4`) has **J ≠ ⊤** (J = 26 < ⊤ = 27; J = 39 < ⊤ = 47; `chk405.py`).

### Open targets (exact)

- **ChainCross_2(2)**: HU_1 ∧ S ⟹ ∀ i, x_i ∉ R_2 → J ≤ x_i.
- Its inputs JoinPost0(2) (J ≤ F(p,J)), JFlat≠⊤(2) (J ≠ ⊤ ⟹ F(⊥,p) = ⊥), UStage2⊤(2) (J = ⊤ ⟹ u ∈ R_2),
  JoinPost0_tr(2). Also **JoinStage₂(2)** (J ∈ R_2), open on the frontier with "no route".

## Ladder audit

Lemmas are in `brief405/CrossStep405.lean`: 18 theorems, compiled against `import Mordor` at 3fa18da with no errors. No
sorry and no new axioms. `#print axioms` (17 printed; `all_mem_of_top_mem` is a helper) gives propext and Quot.sound,
plus Classical.choice for 10 of them.

1. **"CrossStep on the chain" is ChainCross_2 in other words** (`crossStep_iff_chain`: ChainCross_k ⟺ CrossStep restricted
   to the chain points). The commission's question 1 is a restatement. Only CrossStep over all of R_2 is a different
   statement, and it is **refuted** (below).
2. **JoinStage₂ implies PStage2.** `botImage_mem_succ` (here): every stage R_{k+1} is closed under F(⊥,·). On the a-route,
   F(⊥,w) ≤ F(y, a y) = a y. On the b-route, F(⊥,w) ≤ F(b w, w) = b w. `pStage_of_joinStage`: J ∈ R_2 ⟹ p ∈ R_2. So
   JoinStage₂ gives everything that the split's two inputs, JFlat≠⊤ and UStage2⊤, are used for (`pStage2_of_split` only
   produces PStage2), and it gives it in both branches. `chainCross_of_joinStage_post`: JoinStage₂ ∧ JoinPost0 ⟹
   ChainCross_2. `mem_three_of_mem_two`: JoinStage₂ ⟹ J ∈ R_3 with no chain argument at all.
   Ladder update: PStage2 ⟸ JoinStage₂ [P `pStage_of_joinStage`]; ChainCross_2 ⟸ JoinStage₂ ∧ JoinPost0
   [P `chainCross_of_joinStage_post`]; JoinStage₃ ⟸ JoinStage₂ [P `Rk_mono`]. The frontier's note "Not needed for C1: R_3
   suffices" undersells it. JoinStage₂ is the one open rung that covers both branches.
3. **CrossStep_2 would also have covered both branches** (`pStage_of_crossStep`: x = ⊥ gives p ∈ R_k or J ∈ R_1;
   `uStageTop_of_crossStep`; `mem_three_of_crossStep`). It is refuted, so this rung is removed.
4. **JFlat≠⊤ is stronger than what it feeds.** In `pStage2_of_split` the J ≠ ⊤ input only serves to put p into
   R_1 ⊆ R_2. The rung needed is PStage2|J≠⊤. JFlat≠⊤ is one sufficient condition for that rung, not a rung of its own.
5. **UStage2⊤ is implied by TopJoin(2)** (⊤ ∈ R_2 at J = ⊤: `uStage_of_top_mem`, `pStage2_of_topJoin`). It is true for
   free wherever TopBandK(2) holds (`chainCross_of_top_mem`, `crossStep_of_top_mem`). Its entire frontier evidence (U2 on
   #18 and #14) is at such places, so that evidence is empty.
6. **ChainCross_2 on #18 and #14 had no room** (same reason). gen28 had none either: RJ2 is unsat on gen28 (49 s, below),
   so under HU_1 every point of gen28 outside R_2 lies above J. Its evidence is gl_U8_R4_s3 alone (two encodings,
   §34.3z⁴⁰⁴).
7. **R_2 normal form** (`mem_two_iff_of_aBot`, `mem_two_iff_cert`, `b_flat_iff_cert`): under a(⊥) = ⊥, x ∈ R_2 iff x is
   flat, or x ≤ w ≤ F(y,w) for a flat y, or some flat z has F(z,x) ≤ z. The cc405 columns use exactly this certificate
   (both directions), so a SAT model is a real R_2 failure. The tester also re-checks every SAT model by brute force.

Pointless as evidence: every R_2-valued rung on #18/#14, and UStage2⊤ everywhere it was run. Pointless as a rung:
"CrossStep on the chain" (restatement). JFlat≠⊤ is a sufficient condition, not a rung.

## Reuse

`JoinStage3.lean` (`chainCross_of_joinPost_stage`, `chainCross_of_crossStep`, `mem_succ_of_chainCross`,
`c1World_of_joinStage3`, `colChain_mono`, `colChain_eq_b`, `pStage2_of_split`); `EdgeJoinStage.lean`
(`mem_two_of_flatLine_gfp`); `Derived.lean` (`le_a`, `row_a`, `col_b`, `b_le`); `SideEntry.lean` (`mem_succ_of_a`,
`mem_succ_iff`); `Orbit.lean` (`Rk_down`, `bot_mem_Rk`); `Stable.lean` (`Rk_mono`); `BiFixed.lean`
(`aBot_eq_bot_of_cycle_hu2`, `mem_one_iff_flat_of_aBot`, `top_mem_two_iff_bridge`); `HingeRegion.lean`
(`jointPrefixTop_of_joinTop`, `hubPrefixTop_of_jointPrefixTop`, `fullU_of_certified_region`: at J = ⊤ the prefix
condition of FullU holds automatically; this is the only J = ⊤-specific lever on file); `HubSplit.lean`
(`edge_le_hubImage`). New, in `brief405/CrossStep405.lean`: `crossStep_iff_chain`, `pStage_of_crossStep`,
`uStageTop_of_crossStep`, `mem_three_of_crossStep`, `all_mem_of_top_mem`, `chainCross_of_top_mem`,
`crossStep_of_top_mem`, `mem_two_iff_of_aBot`, `b_flat_iff_cert`, `mem_two_iff_cert`, `mem_two_of_joinBridge`,
`mem_three_of_joinBridge`, `uStage_of_top_mem`, `pStage2_of_topJoin`, `mem_three_of_mem_two`, `botImage_mem_succ`,
`pStage_of_joinStage`, `chainCross_of_joinStage_post`.

## Lead programme: JBridge(2), an unnamed flat witness for J

**Candidate (conjectural).** For every finite lattice in the world (HU_1) and every cycle set S with
J = ⋁_{c∈S} λ_c, there is a y with F(⊥,y) = ⊥ and J ≤ F(y,J).
Relaxation with the same payoff: **JARoute(2)**, some flat y has J ≤ a(y) (JBridge ⟹ JARoute by `le_a`).

**Conditional payoff (proved).** `mem_two_of_joinBridge`: J ∈ R_2. `mem_three_of_joinBridge`: J ∈ R_3, hence C1 (world)
by `c1World_of_joinStage3`. `pStage_of_joinStage`: p ∈ R_2 (both branches). `chainCross_of_joinStage_post`: with JoinPost0,
ChainCross_2. At J = ⊤, JBridge gives a flat full row, hence ⊤ ∈ R_2 (TopJoin(2), Programme B).

**Placement.** JBridge ⟹ JARoute ⟹ JoinStage₂ ⟹ {JoinStage₃, PStage2} ⟹ C1 (world). Relatives: LineJ (the witness is a
line λ_c with J ≤ a(λ_c); a named place) is refuted (`s404_linej_hu1_k2_gen28`). BridgeAny(2) (a flat y with
F(y,⊤) = ⊤, the column-⊤ relative) is refuted (`s401_stagec1p_bifixed_k2_gen28`; `s401_topbandw_k2_U8R4` and the new
`cs405_crossstep2_hu1_k2_U8R4` have no flat full row either). AStage2 (u ≤ a(y) for a flat y, the u-relative of
JARoute) is refuted on gl_U8_R4_s3 (`s404_ustage2_hu1_k2_U8R4`).

**Testability.** Finitely refutable. **Hypothesis world:** HU_1 ∧ cycle set, which has models on gen28, gl_U8_R4_s3, #18
and #14. Counterexample anatomy: no flat point post-fixes J. Unlike the R_2 rungs this does not need ⊤ ∉ R_2: a flat
full row need not post-fix J. JoinStage₂ is unsat on gen28 and gl_U8_R4_s3 (two encodings, frontier), so a counterexample
there must still have J ∈ R_2, either through the b-route (b(J) flat) or through J ≤ a(y) without J ≤ F(y,J). Room
coordinates: J = ⊤ or not; whether b(J) is flat; whether J = a(y) holds exactly. In the bank, J = a(y) for a flat y in 34
of 35 pairs, and b(J) is never flat (samples).

**Evidence (runs 4, 5).** Unsat on gl_U8_R4_s3 (1833 s) and on gen28 (46 s), one encoding (cc405 one-hot). On both
lattices the calibrated mutants fail at banked models: BridgeAny and AStage2 on gl_U8_R4_s3, BridgeAny and LineJ on gen28
(all checked with `bf405`). Status: `provisional`. Owed: a second encoding (an order encoding in the ej403 lineage), and
pushes in the dimensions J = ⊤ (#18, where it equals TopJoin, which holds there), "b(J) flat" (no corpus known), and
width (gl_U8_R2_s1, gl_U7_R3_s4).

**Mode:** signature inversion (a set {y ∈ Φ : J ≤ F(y,J)} shown nonempty, not a named member; the property moved onto
J, so there is no index and no branch). **Limit:** it gives J ∈ R_2, which is stronger than the J ∈ R_3 that is needed.
If JoinStage₂ ever fails with room, so do this programme and JARoute, while ChainCross_2 and JoinStage₃ may survive.

**Decisive open step.** Extraction: from a cycle set under HU_1, produce a flat y with J ≤ F(y,J). Smallest case first,
J = ⊤: a flat full row. There `fullU_of_certified_region` gives F(u,⊤) = ⊤ once every row of S is certified, and HU_1
supplies its HT at atoms. But u is not flat in general (JFlat at ⊤ is refuted on #18), so the witness is not u, and a
second flat full row has to be found.

## Other programmes

### B. TopJoin(2): the J = ⊤ branch (reversing the set-aside TopBandK)

Candidate: HU_1 ∧ a cycle set S with J = ⊤ ⟹ ⊤ ∈ R_2. Payoff (proved): UStage2⊤ (`uStage_of_top_mem`), PStage2 at J = ⊤
(`pStage2_of_topJoin`), CrossStep_2 and ChainCross_2 at J = ⊤ (`crossStep_of_top_mem`, `chainCross_of_top_mem`).
Placement: TopBandK(2) restricted to J = ⊤ cycle sets. With u ≠ ⊥ it is equivalent to a flat full row
(`top_mem_two_iff_bridge`), i.e. to the lead at J = ⊤. Why the reversal: TopBandK(2) was set aside as refuted (§⁴⁰¹),
but every refuting model has J ≠ ⊤, and on #18 and #14, where it held with power, all banked HU_1 models have J = ⊤. The
old reason does not reach this branch. Testability: finitely refutable. Anatomy: J = ⊤ ∧ ⊤ ∉ R_2 (column RJT). Mode:
set-aside reversal. Limit: J = ⊤ branch only. Decisive step: the lead's extraction at J = ⊤.

### C. The J ≠ ⊤ branch: PStage2|J≠⊤, with room

With B, the open part of ChainCross_2 is J ≠ ⊤. The lead covers it. If the lead fails, the rung to test is PStage2|J≠⊤
(p ∈ R_2), not JFlat≠⊤ (audit point 4). PStage2 holds on every corpus run so far. It has room on gl_U8_R4_s3 and gl_U8_R2_s1 (RJ2 SAT on both), but no run with room is on
file for it. The
calibrated mutant on gl_U8_R4_s3 is UStage2 (u ∈ R_2 at J ≠ ⊤), refuted there by `s404_ustage2_hu1_k2_U8R4`. Room for the
J ≠ ⊤ branch: see the next section. Owed (not run here, budget): JFn (JFlat≠⊤) and PS2 on gl_U8_R4_s3. No run of either
is on file in `direct404/runs.txt`, `verdict403/runs.txt` or `brief403/runs/`.

## The room question

**J = ⊤ branch.** Room for UStage2⊤, or for any R_2 statement at J = ⊤, needs J = ⊤ ∧ ⊤ ∉ R_2 (column RJT). Found nowhere:

| corpus | n, H, width | J = ⊤ cycle set (JT) | RJT (J = ⊤ ∧ ⊤ ∉ R_2) | finer |
|---|---|---|---|---|
| #18, #14 | 63 / 68 | yes (bank) | none: TopBandK(2), §34.3z³⁷⁵ | |
| gen28, gl_U8_R4_s3 | 28 / 48 | none (frontier: JT unsat) | – | |
| gl_U6_R0_s1 | 27, H6, w7 | SAT 14 s | – | JTU, JTB unsat 45 s: u flat in every J = ⊤ model |
| gl_U6_R1_s2 | 36, H6 | SAT 87 s | unsat | JTU unsat 157 s |
| gl_U6_R2_s2 | 48, H6, w14 | SAT 553 s | unsat 961 s | |
| gl_U8_R4_s3_downJ | 36, H6, w10 | SAT (via JTN) | unsat 171 s (run 2) | JTN SAT 86 s (run 3): u = 18 ≠ ⊥, p flat |

The gl_U6_* lattices come from `brief401/probes/gl401.py` with U = 6 and are in `brief405/runs/glat/`. `*_downJ` is
the interval [⊥, 123456] of the named lattice, also in `brief405/runs/glat/`. Width is the largest layer.
Conclusion: **UStage2⊤ has had no room on any corpus.** There is no J = ⊤ model with ⊤ ∉ R_2 on #18, #14, gl_U6_R1_s2,
gl_U6_R2_s2 or gl_U8_R4_s3_downJ. On gl_U6_R0_s1, u is flat in every J = ⊤ model, so u ∈ R_1 there. The first
statement is TopJoin(2) (B), which holds with its mutant failing on gl_U8_R4_s3_downJ.

**J ≠ ⊤ branch.** Its anatomies are J ≠ ⊤ ∧ p non-flat (JFlat≠⊤), J ≠ ⊤ ∧ p ∉ R_2 (PStage2), and a chain point outside R_2 not above J
(ChainCross_2).
- **#18 has no J ≠ ⊤ model at all.** JN (HU_1 ∧ a cycle set with J ≠ ⊤) is unsat on closure 7 14 10 20 #18 (3370 s). So
  **JFlat≠⊤ is vacuous on #18**, and that was its only evidence (two encodings, §34.3z⁴⁰³). JFlat≠⊤ has never been run
  where its hypothesis has models and p could be non-flat.
- gen28: J ≠ ⊤ models exist, but there is no HU_1 model with p non-flat (verdict403 runs.txt: "silent for room under
  HU1"), and no point outside R_2 that is not above J (RJ2 unsat).
- gl_U8_R4_s3: J ≠ ⊤ in every cycle set. ⊤ ∉ R_2 and points outside R_2 not above J exist (RJ2 and RT2 SAT on s404).
  u is non-flat with h(u) up to 5 and b(u) = ⊤ (s404). It was the first corpus with room for the J ≠ ⊤ branch in the R_2
  dimension (gl_U8_R2_s1 is the second, below), and JFn has not been run on it.
- gl_U8_R2_s1 (53, H8): room in the R_2 dimension (RJ2 SAT 3565 s: J = 48 ≠ ⊤, 49 ∉ R_2 and not above J, ⊤ ∉ R_2), so this
  is the second corpus where ChainCross_2, PStage2|J≠⊤ and the lead can fail. The frontier owes ChainCross_2 and
  JFlat≠⊤ runs here; they now have room in this dimension. In the room model p = u = 26 is flat.
- gl_U7_R3_s4 (72, H7): the RJ2 scan was stopped unfinished, so room here is unknown (owed).

So both branch inputs of `chainCross_of_split` are, as of this pin, statements whose recorded evidence is vacuous:
UStage2⊤ in the room dimension (R_2 = L wherever J = ⊤ occurs), JFlat≠⊤ in the hypothesis itself (#18 has no
J ≠ ⊤ cycle set). The lead and JoinStage₂ do not split, so this does not touch them.

## Probe scripts

All are in `brief405/probes/`. PYTHONPATH is as in the commission. Run from a scratch directory with the lattice JSON
copied in, because dumps are written to the cwd.

- `cc405.py` = `direct404/cc8k.py` (one-hot; HU1+ST2 world clauses unchanged) plus columns written from the statements.
  Exact stage indicators R1e, R2e as in `mem_two_iff_cert`, both directions. The columns:
  - XA2: SAT = a cycle set, J pinned, an exactly-one selected x ∈ R_2 with J ≰ x, F(x,J) ∉ R_2 and J ≰ F(x,J). Refutes
    CrossStep_2.
  - XA1: the same with R_1 (mutant). XAT: the step taken in column ⊤.
  - LXT: a free nonempty set T of rows, B pinned as the join of their landings, CrossStep at B. Refutes LineCrossStep_2.
  - JB: no flat y with J ≤ F(y,J). Refutes JBridge.
  - JBT: no flat full row (mutant BridgeAny).
  - RJT: J = ⊤ ∧ ⊤ ∉ R_2. Refutes TopJoin(2), and is the room scan for UStage2⊤.
  - JTN: J = ⊤ ∧ u ≠ ⊥ (mutant of TopJoin).
  - RJ2: a point outside R_2 that is not above J. Room scan for ChainCross_2 and CrossStep_2.
  - RT2: ⊤ ∉ R_2 (the hypothesis of TopBandK(2)).
  - JTU / JTB: u, resp. b(u), non-flat at J = ⊤. JN: J ≠ ⊤.

  The tester re-checks every SAT model by brute force (exact a, b, R_1, R_2) before reporting it, and its header prints
  every SAT meaning.
- `bf405.py`: independent brute-force library that shares no code with the testers. It builds the lattice from sets and
  the F table, then computes a by descent, b by ascent, R_0..R_4, the flat set, landings, rows, edges, HU_j,
  successor-closed sets, the chain, and every statement.
- `chk405.py`: checks a model JSON (sets, F, k, S) against every statement of this brief using `bf405.py`.
- `replay405.py`: bank replay (samples). `gen405.py`: CrossStep at other columns B (samples). `route405.py`: which route
  (flat / a / b) each CrossStep step takes (samples).

Calibration (fixed-F runs on banked models, not counted):
- `s404_ustage2_hu1_k2_U8R4`: XAT SAT (x = ⊥, x' = u = 35), XA1 SAT, XA2 unsat, LXT unsat, JTU unsat, RJ2 SAT, RT2 SAT,
  RJT unsat.
- `s377_limitwitness_k2_c7_18` (#18): XA1 SAT (⊥ → 38), XA2 unsat, LXT unsat, JTU SAT (u = 38, b(u) = 6), JTB unsat,
  RJ2/RT2/RJT unsat (R_2 = L), JTN SAT, JB unsat.
- `s403_chaincross_hu0_k2_gen28` (HU_0): XA2 SAT, XC2 SAT.
- `s401_stagec1p_bifixed_k2_gen28`: JBT SAT, JB unsat.

### Report lines (five exact runs; one-hot encoding cc405, world HU1+ST2)

```
CrossStep_2 (lead as first written) | gl_U8_R4_s3 n 48, H 8, largest layer 10 (exact) | exists S, exists x in R_2 with J !<= x, F(x,J) notin R_2, J !<= F(x,J); SAT = counterexample
  room: RJ2 SAT on gl_U8_R4_s3 (fixed-F, s404: 7 points outside R_2 not above J) | anatomy needs: a point outside R_2 not above J
  all S (J != top only on this lattice): hypothesis models yes (3 banked HU_1 models) | candidate failures: SAT 2019 s (run 1) | mutant (XAT, nearest refuted relative; XA1) failures: SAT (fixed-F on s404_ustage2_hu1_k2_U8R4) -> refuted
  model: S = [5,6,7,9,10,12], J = 39, x = 30 (h 4, x <= a(y) for flat y in {13,14,15,17,18,21,22}), F(30,39) = 46 (h 7) notin R_2 (R_2 = L \ {46, 47}); chain 0, 13, 44, 47, ChainCross_2 holds; banked cex/cs405_crossstep2_hu1_k2_U8R4.json, checked by chk405.py (bf405 brute force)

TopJoin(2) (Programme B) | gl_U8_R4_s3_downJ n 36, H 6, largest layer 10 (exact) | exists S with J = top and top notin R_2; SAT = counterexample
  J = top: hypothesis models yes (the JTN model) | candidate failures: unsat 171 s (run 2, column RJT) | mutant (JTN: J = top and top notin R_1, i.e. u != bot) failures: SAT 86 s (run 3: u = 18, p flat) -> holds with power
  (also, from the frontier, #18 and #14: TopBandK(2) unsat implies TopJoin(2); on #18 every HU_1 cycle set has J = top (JN unsat 3370 s, scan below), so TopBandK's runs there ARE TopJoin runs: two encodings with power, mutant TopBand(2) SAT in both; on #14 one encoding, mutant failing at the J = top bank model s403_chaincross1_hu1_k2_c718_14 (u = 42 != bot))

JBridge(2) (lead) | gl_U8_R4_s3 n 48, H 8, largest layer 10 (exact) | exists S with no flat y such that J <= F(y,J); SAT = counterexample
  room: top notin R_2 reached (RT2 SAT, fixed-F s404); J in R_2 forced on this lattice (JoinStage_2 unsat, frontier, two encodings), so a counterexample here must reach J in R_2 by the b-route or by J <= a(y) without J <= F(y,J)
  all S (J != top only): hypothesis models yes | candidate failures: unsat 1833 s (run 4) | mutant failures: BridgeAny (column-top relative) fails at s404_ustage2_hu1_k2_U8R4, s401_topbandw_k2_U8R4 and cs405_crossstep2_hu1_k2_U8R4; AStage2 (u-relative of JARoute) fails at s404_ustage2_hu1_k2_U8R4 (bf405 brute force) -> holds with power

JBridge(2) (lead) | gen28 n 28, H 7, width 7 (exact) | as above
  all S (J != top only): hypothesis models yes | candidate failures: unsat 46 s (run 5) | mutant failures: LineJ (the named-line form) fails at s404_linej_hu1_k2_gen28; BridgeAny fails at s401_stagec1p_bifixed_k2_gen28 (JBT SAT, fixed-F) and s404_linej_hu1_k2_gen28 -> holds with power
```

Not run (budget): LineCrossStep_2 needs no run, since the run-1 model refutes it (T = S). JFn/PS2 on gl_U8_R4_s3 are owed
(Programme C).

Room and vacuity scans (hypothesis plus room anatomy; not counted against the budget):

```
RJ2 (room for ChainCross_2 / CrossStep_2: x notin R_2, J !<= x) | gen28 (exact) | unsat 49 s -> gen28 has no room for either statement under HU_1 (both true for free)
RJ2 | gl_U8_R2_s1 n 53, H 8, largest layer 14 (exact) | SAT 3565 s: S = [8,9,10,13,14,16], J = 48, 49 notin R_2 and not >= J, top notin R_2, p = u = 26 flat, chain 0, 26, 48, 52 (ChainCross_2, CrossStep_2, JBridge hold in it; no flat full row, so BridgeAny fails there: a calibrated mutant for a JB run) -> the SECOND corpus with room for ChainCross_2 / CrossStep_2; model runs/room/cc405_RJ2_2_HU1+ST2_file_gl_U8_R2_s1.json.json, checked by chk405.py
RJ2 | gl_U7_R3_s4 n 72, H 7, largest layer 18 | stopped unfinished after about 65 min CPU: no result (owed)
JN (J != top: the hypothesis world of JFlat!=top) | closure 7 14 10 20 #18 (exact) | unsat 3370 s -> JFlat!=top is VACUOUS on #18
JT (J = top) | gl_U6_R0_s1 27/H6/w7: SAT 14 s; gl_U6_R1_s2 36/H6/w10: SAT 87 s; gl_U6_R2_s2 48/H6/w14: SAT 553 s (B6 = B_6, 64 el.: stopped unfinished after about 25 min, not used)
RJT (J = top and top notin R_2) | gl_U6_R1_s2: unsat; gl_U6_R2_s2: unsat 961 s (one encoding, no mutant run: silent as TopJoin evidence, but they settle UStage2-at-top room: none)
JTU (J = top, u not flat) | gl_U6_R0_s1: unsat; gl_U6_R1_s2: unsat 157 s.  JTB (also b(u) not flat) | gl_U6_R0_s1: unsat (45 s for JTU+JTB)
calibration on fixed F (not searches): listed above
```

## Already failed (do not repeat)

- **New here:** CrossStep_2(2) (refuted, `cex/cs405_crossstep2_hu1_k2_U8R4.json`, gl_U8_R4_s3: x = 30 ∈ R_2 through the
  a-route, F(30, J = 39) = 46 ∉ R_2, J ≰ 46). With it fall CrossStep restricted to column-J post-fixed points
  (30 ≤ 46), LineCrossStep_2 (T = S), and the 0/35 bank evidence for all three.
- **From the frontier:** JFlat (the J = ⊤ model family on #18), ChainCross_1, UStage2 unrestricted, AStage2 and
  TraceAStage2 (`s404_ustage2_hu1_k2_U8R4`), FlatOrBridge, LineU, LineJ, maximal-flat witnesses (`s404_*_gen28`), the
  descent-limit witness (`s377_limitwitness_k2_c7_18`), and the TopBandK family at J ≠ ⊤ (TopBandW, TopBandK, TopBandA,
  DualAB, MeetFlatFull, BridgeAny, FullU, EdgeJoinBridge, StageC1⁺; §⁴⁰¹).
- Reason in one line: each names one point (a line, an atom, a maximal flat point, u, p, the descent limit) or one route
  at a fixed index; or it quantifies over all of R_2 where the chain only visits a few points; or it was supported only
  where R_2 = L.

## Hard constraints

- Sharpness: HU_0 does not suffice. The HU_0 siblings of ChainCross_2, JoinStage₃, UStage2 and JFlat≠⊤ are SAT on gen28
  (`s403_chaincross_hu0_k2_gen28`). CrossStep_2 and JoinPost0 fail under HU_0 in the bank too (samples).
- Design rules on file (frontier §4): use a cycle set, not a single row; HU_1 for the stage statements; no fixed step
  count.
- Check room in every dimension: J = ⊤ or not, h(u), b(u) = ⊤, crossing index, and (new) **⊤ ∉ R_2, and a point outside
  R_2 that is not above J**.

## Formalization order

1. The audit lemmas in `CrossStep405.lean` (done here; move them into `JoinStage3.lean` or a sibling file).
2. JBridge at J = ⊤: a flat full row from the cycle, using `fullU_of_certified_region`, `jointPrefixTop_of_joinTop` and
   `hubPrefixTop_of_jointPrefixTop`. Then J ≠ ⊤.
3. If JBridge fails with room: JARoute. If that fails: JoinStage₂ through the b-route. Last: PStage2|J≠⊤.

## Expected report

One verdict per programme:
- Lead (JBridge/JARoute): `conditional lemma` (payoff proved here) plus `provisional` or `refuted`.
- B (TopJoin): `conditional lemma` plus `provisional` (one encoding, one lattice with its mutant failing).
- C (PStage2|J≠⊤ with room): `untestable here` until the J ≠ ⊤ room is pushed.
- CrossStep_2 and LineCrossStep_2: `refuted` (banked here).
- Ladder audit: `restatement` (CrossStep on the chain = ChainCross_2), `normal form` (`mem_two_iff_of_aBot`), and
  `conditional lemma` (JoinStage₂ ⟹ PStage2, `pStage_of_joinStage`).

Taxonomy: proves / conditional lemma / normal form / new conjecture / collapses onto X / restatement / refuted /
untestable here / vacuous here.

## Frontier corrections

Each was checked at source at 3fa18da.

1. **ChainCross_2 evidence (frontier §2, line 244).** "Two encodings with power on #18 ... one encoding with power on #14"
   is power without room. TopBandK(2) holds on #18 (two encodings) and #14 (one), §34.3z³⁷⁵, so R_2 = L in every HU_1
   cycle model there (`chainCross_of_top_mem`, here) and ChainCross_2 is true for free. gen28 is also without room (RJ2
   unsat, 49 s, here), as the frontier already says. **ChainCross_2's only evidence with room is gl_U8_R4_s3** (two
   encodings, §34.3z⁴⁰⁴).
2. **UStage2⊤ evidence (line 245).** It rests on §34.3z⁴⁰³'s U2 runs on #18 and #14, which are true for free there (same
   reason). The "u flat" mutant fails without needing ⊤ ∉ R_2, so it does not calibrate an R_2 statement. Room scans
   here (RJT unsat on gl_U6_R1_s2, gl_U6_R2_s2, gl_U8_R4_s3_downJ; JTU/JTB unsat on gl_U6_R0_s1) found no corpus with
   J = ⊤ ∧ ⊤ ∉ R_2. Mark it "no room on any corpus".
3. **JFlat≠⊤ evidence (line 246).** Vacuous: no HU_1 cycle set on #18 has J ≠ ⊤ (JN unsat, 3370 s, here, one encoding).
   The two #18 runs (8198 s / 5866 s) confirmed it on zero instances. Add it to the vacuity map.
4. **The commission text says JFlat≠⊤ is "silent" on gl_U8_R4_s3 ("no HU_1 model with p non-flat").** No such run is on
   file: there is no JFn run on gl_U8_R4_s3 in `direct404/runs.txt`, `verdict403/runs.txt` or `brief403/runs/`, and the
   frontier line names only gen28 as silent. Mark it "not run on gl_U8_R4_s3".
5. **TopBandK family (§4 lines 251–254, 294; ladder §3 lines 538–555).** Every banked refutation has J ≠ ⊤
   (`s401_topbandk_k2_gen28`, `s401_stagec1p_bifixed_k2_gen28`, `s401_stagec1p_k2_U8R4`, `s401_topbandw_k2_U8R4`;
   `chk405.py`), and gen28 and gl_U8_R4_s3 have no J = ⊤ cycle set. The J = ⊤ restriction (TopJoin(2)) is untouched by
   §⁴⁰¹ and holds where tested (#18 two encodings via TopBandK, since all #18 cycle sets have J = ⊤; #14 one; and
   gl_U8_R4_s3_downJ one, here). The "REFUTED" label should say "at J ≠ ⊤", and the set-aside list should carry the
   J = ⊤ restriction as open.
6. **JoinStage₂ (line 243).** "Not needed for C1: R_3 suffices" undersells it. JoinStage₂ ⟹ PStage2
   (`pStage_of_joinStage`, here, via `botImage_mem_succ`: every R_{k+1} is closed under F(⊥,·)). So JoinStage₂ ∧
   JoinPost0 ⟹ ChainCross_2 (`chainCross_of_joinStage_post`), and JoinStage₂ subsumes both branch inputs of
   `chainCross_of_split`. "No route" is now "route proposed: JBridge / JARoute (brief run 60 lead)". The ladder entry at
   line 533 should gain PStage2 ⟸ JoinStage₂.
7. **CrossStep (ladder line 518 ff., NEXT §8 line 1052).** CrossStep over all of R_2 is refuted
   (`cex/cs405_crossstep2_hu1_k2_U8R4.json`, here). "CrossStep on chain points" is ChainCross_2 itself
   (`crossStep_iff_chain`). The NEXT entry "a statement covering both (ChainCross_2 itself, or CrossStep)" should drop
   CrossStep.
8. **Room vector (§7).** Add the dimensions "⊤ ∉ R_2" and "a point outside R_2 that is not above J" (columns RT2, RJ2).
   Per corpus: #18, #14: neither; gen28: ⊤ ∉ R_2 yes, the second no; gl_U8_R4_s3 and gl_U8_R2_s1: both (RJ2
   SAT). Add "J ≠ ⊤ cycle set exists" (#18: no) and "J = ⊤ cycle set exists" (gen28, gl_U8_R4_s3: no).
9. **Corpora (§7).** New J = ⊤ lattices, all distributive (generated by `gl401.py`, which closes the sets under ∪ and ∩):
   gl_U6_R0_s1 (27, H6), gl_U6_R1_s2 (36, H6), gl_U6_R2_s2 (48, H6), and gl_U8_R4_s3_downJ (36, H6, same layer profile
   as gl_U6_R1_s2), each with HU_1 cycle sets of J = ⊤ and none with ⊤ ∉ R_2. In `brief405/runs/glat/`.
10. **Bank (§7).** Add `cs405_crossstep2_hu1_k2_U8R4` (refutes CrossStep_2 and LineCrossStep_2; J = 39 ≠ ⊤, p = 13 flat,
    u = 25 of height 4, b(u) = ⊤, R_2 = L \ {46, 47}; ChainCross_2, JoinStage₂, JBridge hold; no flat full row).
