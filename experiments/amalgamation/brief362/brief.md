# Brief run 44: the stage reaches the hinge through b-chains (ladder audit + signature inversion)

## Repository and pin
/home/user/mordor at a575c3d (§34.3z³⁶¹, HEAD). I did not modify the repository. Every tester ran with its cwd in
`brief/runs/`. The Lean files were checked against the scratch copy `leanw` (synced to a575c3d) with
`lake env lean`. All declarations use only the axioms propext, Classical.choice and Quot.sound. There is no sorry
and nothing depends on native_decide.

Brief directory: `/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run86/brief/`
(`StageHinge.lean`, `probes/`, `runs/`, `cex/`).

## Mission
Prove C1 at level k without naming one element. The hypothesis of StageC1 is a stage, R_{k−1}, so the proof
should reach that stage by its own recursion. Concretely: find which elements a cycle forces into R_{k−1} through
b⁻¹ and a, and through which chain of stage steps they get there.

## Frontier (checked at source)
- Definitions. a(x) = νY.F(x,Y), b(y) = μX.F(X,y). `Rk`: R_0 = ↓⊥, R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j))
  (Orbit.lean `step`, `mem_succ_iff` in SideEntry.lean). The exit-up relation on height-k rows q < λ_q is
  c → e iff e ≤ λ_c and λ_e ≠ λ_c, with λ_c = c ⊔ e (`line_eq_sup`). NCCr is this relation on ANY height-k rows.
- Height conditions. HT at x: no y with h y ≥ k+2 has F(x,y) ≤ x. Three variants are used below:
  - **TK_j** = HT at every x ∈ R_j (ex5 flag `TKj`). This is a stage condition.
  - **HT_j** = HT at every x of height ≤ j (ex5 flag `HTj`). This is a height band.
  - **HU_j** (new) = HT at every x of height ≤ j, but only at columns y ≥ x.
- Open target ResGood(k ≥ 2): W(k) ∧ DiagFree(k) ⟹ some good g ∈ R_k with g ≠ ⊤ and h g ≥ k
  (`cutMaps_all_of_diagFree`). The route is C2 ⟸ C1 ∧ ExitUpExists ∧ SinkCell (§353).
- C1 open parts: noCycleK_cover / noTriangleK_world (proved), EdgeMCcK ∧ DepthBound ⟹ C1 (P, EdgeCycle.lean).
  LMCcK is refuted at k = 3 (s360_lmcc_k3_h6).
- **StageC1(k)** (§361, new conjecture): TK_{k−1} ⟹ there is no NCCr cycle. Evidence: one encoding
  (verdict357/ex5.py ablation TK2), two lattices at k = 3 (logs direct361/r_ab2_TK2.txt and r_ab3_s10_TK2.txt:
  UNSAT in 359 s and 525 s). Its mutant TK1 is SAT on both. StageC1 ⟹ C1 in the world, because `tbK` gives TK_k
  and Rk_mono gives TK_k ⟹ TK_{k−1}.

## Ladder audit
1. **Normal form of TK, `tk_iff_bstage` (proved in Lean).** TK_j ⟺ every y with b(y) ∈ R_j has h(y) ≤ k+1. In
   words, the b-part of R_{j+1} is (k+1)-tight. StageC1's hypothesis is therefore "b⁻¹(R_{k−1}) has height
   ≤ k+1". At k = 1 this is ZT (Z = b⁻¹(⊥) has height ≤ 2), so StageC1(1) is the level-1 `noClosedCycle`.
2. **What TK_j keeps out of the stages, `top_not_mem_of_tk` (proved).** TK_j gives ⊤ ∉ R_j and b(⊤) ∉ R_j. It
   does not give ⊤ ∉ R_{j+1}: a top row r ∈ R_j (a(r) = ⊤) violates no clause of TK_j.
3. **Anatomy of the §361 mutants (anat44*.py; brute force on stored models).** All four stored k = 3 cycle models
   have top rows r ∈ R_1 with F(r,⊤) = ⊤, so ⊤ = a(r) ∈ R_2. The models are direct361 ex5 TK1 #11 and #18,
   s360_lmcc_k3_h6 and s360_edgemcc_k3_h7. In s360_lmcc_k3_h6 **the only TK_2 violator is ⊤**: a(25) = ⊤, where
   25 ∈ R_1 = Z, h 3, and 25 lies below the lines of rows 32, 26 and 29. This answers the frontier's question of
   how R_2 becomes L: through a(R_{k−2}), never through b⁻¹. The a-route is new at k = 3: at k = 2 the a-part of
   R_1 is ↓a(⊥) = {⊥} in the DiagFree world (`a_bot_of_diagFree`).
4. **Excluding ⊤ is not the content (bank replay, replay44.py).**
   - TopStage := TK_{k−2} ∧ ⊤ ∉ R_{k−1} ⟹ no cycle. ATK := R_{k−1} of height ≤ k+1 ⟹ no cycle.
   - Both are REFUTED at k = 2 by five banked models: s355_polygon_girth5_k2, s353_polygon_tight1_k2,
     s357_meetcycle_*, s359_mcc_k2_h6. Copy: cex/b44_topstage_atk_k2_h6.json.
   - StageC1 is consistent with every stored model: no stored model with a cycle satisfies TK_{k−1}. That covers
     15 bank models and about 80 stored cycle models (replay44b.txt).
5. **Stage ⟹ height band, through b-chains (proved).** This is the main result of the audit.
   - `meet_diagPre`: the meet s of a cycle's lines is diagonal-prefixed, i.e. F(t,s) ≤ s for every t ≤ s.
   - `diagPre_mem_Rk` (DPStage): if F(t,t) ≤ t then t ∈ R_{h t}, under a proviso on b-fixed points (below). The
     proof follows the b-chain t > b t > b(b t) > …: b t ≤ t, b t is again diagonal-prefixed, and
     t ∈ b⁻¹(R_{h t − 1}).
   - `htUp_of_tk`: TK_j (with the proviso) gives HU_j at EVERY element of height ≤ j, not only at stage elements.
     The witness is x₀ = b(B) ≤ s; since B ≥ s, x₀ is diagonal-prefixed and so lies in R_{h x₀} ⊆ R_j.
   - Every hinge on file uses HT only at columns above a line: `hingeK_gen`, `lineStep`, `noTriangleK_core`,
     `tallCap`, `exists_pendantK`.
   - Hence `noClosedCycleK_up`, `noCycleK_cover_stage` and `noTriangleK_stage`: **StageC1 is PROVED for depth-1
     cycles and for triangles, for ANY height-k rows, with no R_k membership and no tightness.**
   - The proviso: every nonzero u of height ≤ k−1 with b u = u lies in R_{h u}. In the DiagFree world this is
     equivalent to "no such u exists" (such a u would be a diagonal base). bfix44*.py, samples only: 324 stored
     models, 5 contain such a u, all 5 outside W ∧ DF.
6. **Flat lines enter the stages (proved).**
   - `flatLine_mem`: if F(s,L) ≤ s (the line L is flat for the diagonal-prefixed meet s), then L ∈ R_{h s + 1}.
   - `exitLine_not_flat`: in the world no exit line is flat over its cycle's meet, at any depth. With
     `line_image_le_edge`, every cycle line points into its own edge meet: s < F(s,L) ⊔ s ≤ c ⊓ c′.
   - In the NCCr mutants (rows not required in R_k) the lines are flat and sit in R_1 = R_{k−2} at depth 3, for
     example ex44 #11, lines 41, 47, 48, 50, 51.
7. **Placement.**
   - StageC1 ⟸ UpBandC1 (+ proviso) ⟸ … The HT-at-named-low-elements routes (§354–§360) are exactly the
     HU_{k−1} part of TK_{k−1}, and `htUp_of_tk` derives that part from the stage. They failed at k = 3 because
     the rest of TK_{k−1} lives at elements of R_{k−1} of height ≥ k.
   - None of the live rungs is the target restated. StageC1 is strictly between the world and C1.

## Reuse
- TightCycle.lean: `hingeK_gen`, `hingeK`, `noClosedCycleK`, `noCycleK_cover`.
- TightPoly.lean: `land_capture_row`, `noTriangleK_core`, `meet_lines`.
- MeetCycle.lean: `closed_inf`, `closed_point`, `lineStep`, `tallCap`.
- EdgeCycle.lean: `line_image_le_edge`, `image_le_of_closed`, `exists_pendantK`.
- PhiBase.lean: `tbK`, `landK`.
- SideEntry.lean: `mem_succ_iff`, `mem_succ_of_a`, `mem_succ_of_le_b`.
- Stable.lean: `Rk_mono`. Derived.lean: `b_le`, `col_b`, `row_a`, `le_a`.
- DiagBackGood.lean: `a_bot_of_diagFree`, `not_rise_of_diagFree`, `DiagFree`.
- CellExit.lean: `isGood_iff_exitCell`.
- New (brief/StageHinge.lean): `TK`, `tk_iff_bstage`, `top_not_mem_of_tk`, `meet_diagPre`, `diagPre_mem_Rk`,
  `htUp_of_tk`, `noClosedCycleK_up`, `noCycleK_cover_stage`, `noTriangleK_stage`, `flatLine_mem`,
  `exitLine_not_flat`.

## Lead programme: StageHinge. Split StageC1 into its band part and its high-stage part

**Candidates** (conjectural; NB_j denotes the b-fixed proviso at heights ≤ j):
- **UpBandC1(k)**: HU_{k−1} ∧ NB_{k−1} ⟹ there is no cycle of height-k rows q < λ_q in the exit-up relation.
- **HighStage(k)**: HU_{k−1} ∧ NB_{k−1} ∧ such a cycle ⟹ some x ∈ R_{k−1} with h x ≥ k has F(x,y) ≤ x at a
  column y with h y ≥ k+2.
- **ASide(k)**: same hypothesis ⟹ some r ∈ R_{k−2} and some x ≤ a(r) have a lower cell at a high column.

**Conditional payoffs.** Each proof below is short and uses only proved lemmas.
- UpBandC1 ⟹ StageC1 (+NB): TK_{k−1} gives HU_{k−1} by `htUp_of_tk`, and UpBandC1 then excludes the cycle.
- HighStage ⟹ StageC1 (+NB): TK_{k−1} gives HU_{k−1}. If there were a cycle, HighStage would give
  x ∈ R_{k−1} with a high lower cell, which contradicts TK_{k−1}.
- ASide ⟹ StageC1 (+NB): the same argument, with x ∈ R_{k−1} by `mem_succ_of_a` (x ≤ a(r), r ∈ R_{k−2}).
- StageC1 ⟹ C1 in W(k): `tbK` gives TK_k, and TK_k ⟹ TK_{k−1} by `Rk_mono`.
- In the world, NB_{k−1} reads "no nonzero b-fixed point of height ≤ k−1". This proviso is open (step D2 below).

**Placement.**
- UpBandC1 ⟹ StageC1. UpBandC1 is refuted at k ≥ 3.
- ASide ⟹ StageC1. HighStage ⟹ StageC1.
- At k = 2, HighStage and ASide are vacuous on the corpus, because UpBandC1(2) has no hypothesis models there.
- Ladder line to add: StageC1 ⟸ {UpBandC1 (k = 2), HighStage / ASide (k = 3)} (+NB) [P htUp_of_tk].

**Testability.** All three are finitely refutable.
- Hypothesis world of HighStage and ASide: cycles under HU_{k−1} ∧ NB_{k−1}. Models exist at k = 3 (ex44 NCCr SAT
  on #11 and #18, and s360_lmcc). There are none at k = 2 on closure 6 12 9 40.
- Relaxation for k = 2: none needed. UpBandC1 is the k = 2 statement.

**Counterexample anatomy and room.**
- A HighStage counterexample needs a depth-3 cycle (meet ⊥ at k = 3) under HU_2 in which TK_2 fails only at
  elements of height ≤ 2, at columns not above them. Smallest known room: closure 7 14 13 20 #11 (n 61, H 6,
  width 17) and closure 7 14 10 20 #18 (n 63, H 7, width 18).
- An UpBandC1(2) counterexample needs a depth-2 cycle of length 5–6 with meet ⊥. Room: closure 6 12 9 40 #10 and
  #12, which are the s359 open shapes.

**Mode.** Ladder audit, then signature inversion. The candidates use the inductive object (the b-chain and the
a-step of the stage recursion), not a named element. HighStage and ASide say WHERE in the stage the violation sits,
by stage provenance and not by position under the cycle.

**Limit.** The lemmas do not produce the a-side violator. In the models its source r is a non-landing row
(F(r,⊤) = ⊤) of R_{k−2}. It is a point of Z under cycle lines (s360_lmcc: 25), or a flat cycle line (ex44 #11:
41, 47, 48, 50, 51), or neither (ex5 TK1 #11: r = 12, not under any line). It is not uniform, so naming it would
repeat the signature.

**Decisive open steps.**
- **(D1) AStep.** From a cycle with HU_{k−1} ∧ NB_{k−1}, produce r ∈ R_{k−2} and a high y with b(y) ≤ a(r).
  - Suggested mechanism: stage induction on depth. Depth 1 is done (`noCycleK_cover_stage`). For depth d ≥ 2 the
    meet s lies in R_{k−d} (DPStage), so a(s) ∈ R_{k−d+1}, and flat lines lie in R_{k−d+1} (`flatLine_mem`).
  - Prove: a cycle all of whose lines are non-flat over s, under HU_{k−1}, is a level-(k−1) configuration in
    [ψ, ⊤] for the hinge points ψ of `hingeK_gen`. Otherwise some flat line L ∈ R_{k−d+1} has a(L) violating HT.
  - The exact runs say only that the conclusion holds on #11. Which branch occurs is open.
- **(D2) NB in the world.** Show that W(k) ∧ DF has no nonzero b-fixed point of height ≤ k−1, or remove the proviso
  from `diagPre_mem_Rk` (for example, prove that a b-fixed u ≤ x₀ is itself in R_{h u} via a(⊥)-free stages).

## Other programmes
**P2: UpBandC1(2), C1 at k = 2 from the band.**
- Candidate: as above at k = 2, that is HT at ⊥ and HT-up at every atom ⟹ no cycle of height-2 rows.
- Payoff: StageC1(2), hence C1(2) in the world (+NB). This is the first full C1 at a level k ≥ 2 if proved.
- Placement: StageC1(2) ⟸ UpBandC1(2) (+NB). UpBandC1(2) and EdgeMCcK at k = 2 have incomparable hypotheses:
  HU_1 is HT at every atom and at ⊥, upward columns only; EdgeMCc is HT at the meet and the edge meets, all
  columns. Neither statement implies the other.
- Status: provisional. 0/40 failures on closure 6 12 9 40, including the open shapes #10 and #12. The mutant HU_0
  (HT at ⊥ only) fails on 28/40. One encoding.
- Decisive step: the depth-2 case with meet ⊥. Use the level-1 hinge at s = ⊥ to get atoms ψ_i ≤ c_i ⊓ φ(T), then
  run `noClosedCycleK_up` in [ψ, ⊤] for an atom ψ shared by ≥ 2 rows. The obstacle is the closing step
  `splitClose_collapse`: all the ψ_i coincide only when their join lies below one row. This is TF /
  TripleReduction (§360) in upward form.
- Refuted at k = 3 (cex/b44_upband_k3_h6.json, b44_upband_k3_h7.json; also bank s360_lmcc_k3_h6).

**P3: SinkCell (ii) and ExitUpExists (iii). Audit only; no probed candidate.**
- Any universal sink statement is dead: EverySinkGood is refuted, and "no sink is sideways" ⟺ "every sink is
  good" by the trichotomy (`exitUp_trichotomy_*`).
- SinkCell must therefore stay existential (some sink is a riser or fed). Fed ⟺ b(λ_q) = q (`isGood_iff_feeder_*`).
- New facts from this brief that a SinkCell proof can use:
  - for every exit row, b(λ_q) ∉ R_{k−1}, since λ_q ∉ R_k;
  - no exit line is flat over any diagonal-prefixed s ≤ q of height ≤ k−1 (`exitLine_not_flat` with S = {q}).
- Suggested candidate, unprobed: **DPLanding**. Some exit landing λ is diagonal-prefixed (F(λ,λ) ≤ λ) with
  b(λ) ≠ λ. Then b(λ) is a diagonal-prefixed element of height k (DPStage puts it in R_{h(bλ)}, and b(λ) ∉ R_{k−1}
  forces h(bλ) = k). Moreover b(λ) ≤ λ and F(b λ, λ) = b λ, so b(λ) is good if it lands first at λ
  (`isGood_iff_exitCell`).
  - Open: first landing at λ (CommonLanding is necessary, not sufficient: s351_commonlanding_k2).
  - Not probed, because the run budget was spent on the lead. Classified `needs direct proof`.
- ExitUpExists is untestable here (ResGood ⟹ it, `exitRow_of_good`). Contradiction-mode relaxation: drop
  DiagFree. Then ExitUpExists ⟸ "some on-time q ∈ R_k has a landing that is non-flat over every
  diagonal-prefixed s ≤ q" (by `flatLine_mem`). Unprobed.

## Probe scripts (in probes/; encodings in words)
- **ex44.py** is verdict357/ex5.py (order-encoded F, Kleene stages, descents, first landings) patched with three
  anchors, each asserted to match once.
  - World flags. `HUj`: no x with h x ≤ j has a lower cell at a column y ≥ x with h y ≥ k+2. `NBj`: N(u,u) ∧ no
    N(u,w) for the lower covers w of u ⟹ R(h u, u), where N(y,u) means "b y ≤ u". With only these flags, there is
    no other world clause.
  - Columns. `NCCrH` = NCCr plus, gated by the selector, no x ∈ R_{k−1} with h x ≥ k has a high lower cell.
    `NCCrA` = NCCr plus no x ≤ a(r) for r ∈ R_{k−2} has one. `NCCr` = a cycle exists.
  - Every SAT model is replayed by brute force: the cycle, HU, NB and the column condition.
  - Usage: `python3 ex44.py k COLS CORPUS… [HUj NBj] [part i n]`.
- **replay44.py / replay44b.py**: bank replay (brute force). Computes TK_j, AH_j, the stage where ⊤ first
  appears, the cycle core and depth. Evaluates the hypotheses of StageC1, TopStage, ATK, HU, NB, HighStage and
  ASide.
- **anat44.py, anat44b.py, anat44c.py**: anatomy. Stage provenance, the minimal TK violators with b(y) and the
  generators above it, top rows of R_{k−2} and their position relative to the cycle, diagonal-prefixed elements
  and their b-chains. anat44c also asserts DPStage on every model.
- **bfix44.py, bfix44b.py**: sample scan (labelled samples only) of b-fixed points and of the TK identity.

## Report lines
```
UpBandC1(2) | closure 6 12 9 40 (exact, all 40) | SAT = cycle of height-2 rows (any rows) with HU1 ∧ NB1
  room: n 16–38, H 4–6, width 4–12; open shapes (5–6-cycles, meet ⊥) on #10, #12 | anatomy needs depth 2, length ≥ 5
  branch (no world): hypothesis has models | candidate failures 0/40 | mutant HU0∧NB1 (nearest relative of the
  refuted MCc: HT at the meet ⊥ only) failures 28/40, incl. #10 #12            -> provisional (one encoding)
HighStage(3) | closure 7 14 13 20 #11 (exact; n 61, H 6, w 17) | SAT = cycle ∧ HU2 ∧ NB2 ∧ no x∈R_2, h x≥3, with a high lower cell
  hypothesis models (cycle under HU2∧NB2) 1/1 | candidate failures 0/1 (362 s) | mutant UpBandC1(3) failures 1/1 (87 s) -> provisional
HighStage(3) | closure 7 14 10 20 #18 (exact; n 63, H 7, w 18) | mutant failures 1/1 (397 s) | candidate: time cap 590 s -> silent
ASide(3)     | closure 7 14 13 20 #11 (exact) | candidate failures 0/1 (258 s) | mutant UpBandC1(3) 1/1 -> provisional
TopStage, ATK | bank replay | refuted at k = 2 (s355_polygon_girth5_k2: n 24, H 6, w 6, depth 1; four more k=2 bank models)
UpBandC1(3)  | refuted (cex/b44_upband_k3_h6.json from ex44 #11; b44_upband_k3_h7.json from #18; bank s360_lmcc_k3_h6)
StageC1      | bank replay: no stored cycle model satisfies TK_{k−1} (consistent; not evidence beyond §361)
```
Runs used: 5. R1 #11 (NCCr, NCCrH); R2 #18 (NCCr; NCCrH capped and returned to budget); R3 k=2 HU1 (NCCr,
NCCrH); R4 k=2 mutant HU0; R5 #11 NCCrA. Logs are in runs/r1_*–r5_*.txt and SAT models in runs/ex44_*.json.

## Pushes owed
- UpBandC1(2): tall 8 4 1 24 and closure 7 14 10 20 at k = 2 (the other open-shape corpora), and a wider or taller
  corpus. A second encoding is owed (cc2.py one-hot, or abs3.py per configuration with the HU form).
- HighStage(3) / ASide(3): #18 (split the solve or raise the cap) and a second encoding (pc8.py one-hot). Any k = 4
  room: none is known, so the push in k is owed and blocked.
- NB in the world: an exact run of "W(k) ∧ DF ∧ a nonzero b-fixed u with h u ≤ k−1" (a vacuity-type run).

## Already failed (do not repeat)
- Every "HT at named elements" form, all refuted at k = 3 (§354–§361): the triangle meet, one common cover,
  MCc/MCcK (meet), LMCcK (all of ↓rows), EdgeMCc without the depth bound, CycCover-HT-only, HTPoly, XSecondLine.
- This brief adds four more refuted forms. TopStage (⊤ ∉ R_{k−1}) and ATK (R_{k−1} (k+1)-tight) are refuted at
  k = 2. UpBandC1 is refuted at k = 3. "Every line non-flat ⟹ no cycle" (EdgePoint) is refuted at k = 3 by
  s360_lmcc, whose lines are all outside R_1 = Z, hence non-flat over ⊥.
- Universal sink statements: EverySinkGood, GoodIsSink.

## Hard constraints
- Sharpness. TK_{k−2} admits cycles (direct361 TK1 SAT on #11 and #18). HU_{k−1} ∧ NB admits cycles at k = 3.
  TK_{k−1} admits none on any lattice run.
- At k = 2 the band HU_1 already suffices on closure 6 12 9 40. At k = 3 it does not: the a-image of R_{k−2} is
  needed.
- Any proof of StageC1 at k ≥ 3 must use TK_{k−1} at an element of height ≥ k, or at a non-upward column (ASide
  says the a-side suffices on #11).
- Do not use `ohAt_lt_five`; native_decide is excluded.

## Formalization order
1. Install StageHinge.lean (all declarations are proved; it imports EdgeCycle, SideEntry and Stable).
2. D2: the NB proviso in W(k) ∧ DF, or a proviso-free `diagPre_mem_Rk`.
3. P2 at depth 2 in upward form (TF / TripleReduction with HU).
4. AStep (D1).

## Expected report
One verdict per programme:
- Lead: the audit lemmas (`normal form` / `proves`); UpBandC1(2) (`provisional`), HighStage(3) and ASide(3)
  (`provisional`).
- P2 (`provisional`).
- P3 (`needs direct proof`; ExitUpExists `untestable here`).
- TopStage, ATK and UpBandC1(3): `refuted`.
Each verdict carries its ladder update and the worker's independent encoding.

## Frontier corrections
1. Header line 3: "Research log …, latest §34.3z³⁵⁴" is stale. The latest section is §34.3z³⁶¹.
2. §5 bank count: "176 index entries" is stale. index.json has 187 entries, which agrees with §361's "Bank 187".
3. §361 and the commission say that in the mutant cycle models R_2 = L. Add the mechanism: a top row r ∈ R_1 with
   a(r) = ⊤ appears in all four stored k = 3 cycle models, and in s360_lmcc_k3_h6 ⊤ is the ONLY TK_2 violator.
   TK_j does not exclude ⊤ from R_{j+1} (`top_not_mem_of_tk` gives only ⊤, b⊤ ∉ R_j).
4. The ablation row "R_3 tight → none" (ex5 flag `tightk` = R_k of height ≤ k) lies outside W(k), which requires
   R_k NOT tight. It is a relaxation with no overlap with the world, not a world clause.
5. Naming collision. "HT_{k−1}" in §354 is a height band, while StageC1's hypothesis is the stage condition TK_{k−1}.
   Keep three names: HT_j (band, all columns), HU_j (band, columns above), TK_j (stage). `htUp_of_tk` places them:
   TK_j ∧ NB_j ⟹ HU_j.
6. Ladder additions:
   - TK_j ⟺ b⁻¹(R_j) ⊆ {h ≤ k+1} [P tk_iff_bstage].
   - StageC1 at depth 1 and for triangles, any rows [P noCycleK_cover_stage, noTriangleK_stage; NB proviso].
   - StageC1 ⟸ UpBandC1 / HighStage / ASide (+NB) [P htUp_of_tk + mem_succ_of_a].
   - No exit line of a world cycle is flat over its meet [P exitLine_not_flat].
   - TopStage, ATK [R bank s355_polygon_girth5_k2]. UpBandC1(3) [R s360_lmcc_k3_h6, cex b44_upband_*].
7. The §354 paragraph "HTPoly_k: the polygon ban needs only HT_{k−1}" still reads as current. It is refuted at
   k = 3 (§360), so mark it superseded in place.
8. EdgeCycle's docstring remark "every failure of the level-(k−1) hinge found on stored models is a flat line" now
   has a reason: flat lines lie in R_{h s + 1} (`flatLine_mem`). In the world they cannot be exit lines.
