# Brief run 48 (brief375): C1 in the world from what a cycle forces INTO the stages

## Repository and pin

- kaol/mordor at `/home/user/mordor`, commit `1237c4f` ("frontier: C1 ladder note (§34.3z³⁷⁴)"), confirmed with
  `git log --oneline -1`. Nothing outside `experiments/amalgamation/brief375/` was written.
- Read: `docs/frontier.md`; `docs/rounds/26-v3.7.md` §34.3z³⁶¹–§34.3z³⁷⁴ (§34.3z³⁷⁰–³⁷³ only where the frontier cites
  them); `lean/Mordor/StageNB.lean`, `HUCycle.lean`, `StageHinge.lean`, `TightCycle.lean`, `PhiBase.lean` (`tbK`),
  `MeetCycleMin.lean`, `EdgeCycle.lean`, `PointerCycle.lean` (`lineColumn`), `SideEntry.lean` (`mem_succ_iff`),
  `Derived.lean`; `experiments/amalgamation/bank/s374_*.json` and `bank/index.json`; `direct375/ej5.py`, `runs.txt`;
  `rstages.py`; `direct374/verify374.py`.
- Files written here: `brief.md` (this), `Brief375.lean`, `probes/anat375.py`, `probes/ej375.py`, `probes/verify375.py`,
  `runs/*.txt`, `cex/*.json` (+ `.check.txt`).

## Mission

Every refuted C1 route banned lower cells (HT) at a chosen set of elements below the cycle and so used only the third
of the three clauses that make up tightness of `R_{k+1}` (`tight_succ_iff`, below); turn it around: show that a
cycle produces an **entry** — a full row `r` (`F r ⊤ = ⊤`) flat over the cycle's own meet — which puts `⊤` into
`R_{h t + 2} ⊆ R_k` and is forbidden by the two entry clauses of tightness.

## Frontier (checked at source)

**Definitions** (frontier §1, checked against `Orbit.lean`, `Derived.lean`, `StageNB.lean`, `StageHinge.lean`).
Level `k ≥ 2`; `h` = edge-height rank; a column `y` is high when `h y ≥ k + 2`. `a x` = gfp of row `x`, `b y` = lfp of
column `y`. `R_0 = ↓⊥`, `R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j))` (`Rk`, `step`; three routes `mem_succ_iff`).
`λ_q` = first element of height `≤ k + 1` on `(F q)^i ⊤`. **Cycle** = nonempty successor-closed set of height-`k` rows
`q < λ_q` (no `R_k` membership; tester column NCCr), edge `c → e` iff `e ≠ c`, `e ≤ λ_c`, `λ_e ≠ λ_c`. **W(k)**:
`⊤ ∉ R_{k+1}`, `R_{k+1}` tight (`h z ≤ k + 1` on `R_{k+1}`), `R_k` not tight. **DiagFree(k)**: no `r ∈ R_i`,
`1 ≤ i < k`, `h r ≥ i`, `r ≤ F(r, r)`. **HT at s**: no high `B` with `F(s, B) ≤ s`. `HU_j` (`HU`): HT at every
`h s ≤ j`, columns `B ≥ s` only. `TK_j` (`TK`): HT on `R_j`, all high columns. `TH_j` (`TH`): no `r ∈ R_j`, `h r ≥ k`,
`F r ⊤ = ⊤`. A **bridge** is `r` with `F ⊥ r = ⊥` and `F r ⊤ = ⊤` (`bridge_mem_one`: bridges lie in `R_1`).
A point `r` is **flat over t** when `F t r ≤ t`, **full** when `F r ⊤ = ⊤`.

**Established results used** (all proved, standard axioms, names grep-checked):
- `tbK` (PhiBase): tight `R_{k+1}` gives HT on `R_k`. `landK`: rows of `R_k` land.
- `hu_of_world` (HUCycle): tight `R_{k+1}` + OHAt below `k` give `HU_{k−1}`. `topOut_succ_mono`.
- `htUp_of_tk_ohBelow`, `nb_of_ohBelow` (StageNB); `tk_iff_bstage`, `top_not_mem_of_tk`, `meet_diagPre`,
  `flatLine_mem`, `exitLine_not_flat` (StageHinge).
- `top_mem_of_flatFull` (HUCycle, §34.3z³⁶⁷; **missing from the frontier**): a diagonal-prefixed `s` of height
  `≤ k − 1` with a flat full point puts `⊤` into `R_{k+1}`.
- `noCycleK_cover_hu`, `noTriangleK_hu` (HUCycle): under `HU_{k−1}` every cycle has depth ≥ 2 and length ≥ 4; at
  `k = 2` every minimal cycle has meet `⊥`.
- `mem_succ_iff` (SideEntry), `row_a`, `le_a`, `b_le`, `col_b` (Derived), `Rk_mono`, `Rk_down`.

**New in this brief (proved, `Brief375.lean`, 17 theorems, `#print axioms` ⊆ {propext, Classical.choice,
Quot.sound}, compiled with `lake env lean` against the pinned build):**
- `tight_succ_iff`: `R_{k+1}` tight ⟺ (`R_k` of height `≤ k + 1`) ∧ `AH_k` ∧ `TK_k`. Two of the three clauses are
  entry clauses; HT (`TK_k`, `tbK`) is only the third.
- `top_mem_succ_iff_of_tk`: under `TK_j` and `h ⊤ ≥ k + 2`, `⊤ ∈ R_{j+1}` ⟺ some full `r ∈ R_j`.
  `top_not_mem_iff_noFull_of_tk`: under `TK_{k−1}`, `⊤ ∉ R_k` ⟺ no full row in `R_{k−1}`.
- `top_mem_two_of_bridge`, `noBridge_of_top_not_mem`: a bridge puts `⊤` into `R_2`; `⊤ ∉ R_j` (`j ≥ 2`) excludes
  bridges.
- `top_mem_of_meetFlatFull`, `line_prefixed`, `noMeetFlatFull_world`, `top_mem_k_of_meetFlatFull`: for any family of
  rows with prefixed lines (e.g. landings) whose lines meet in `t`, a point flat over `t` and full puts `⊤` into
  `R_{h t + 2}`; in the world (`h t ≤ k − 1`) no such point exists; with `h t ≤ k − 2` it puts `⊤` into `R_k`.
- Placement lemmas `topBandK_hyp_of_world`, `topBand_hyp_of_topBandK_hyp`, `topBandK_hyp_of_topBandW_hyp`,
  `topBandK_hyp_of_topStageK_hyp`, `topStageK_hyp_of_tk`, `noBridge_of_topBandK_hyp`, `c1World_of_topBandK`.

**Exact open targets.** C1 in the world (`W(k) ∧ DiagFree(k)` ⟹ no cycle); TopBandW(k) (`HU_{k−1} ∧ ⊤ ∉ R_{k+1}`
⟹ no cycle); above them C2, SinkCell, ResGood (frontier §3).

## Ladder audit

Re-derived from the cited lemmas (k ≥ 2; "⟹" between statements of the form "hypothesis excludes every cycle"):

```
MeetFlatFull(k)  [lead; ⟹ C1(world) by noMeetFlatFull_world + meet_diagPre + line_prefixed, any depth ≥ 1]
  at k = 2 (meet ⊥ forced by noCycleK_cover_hu) MeetFlatFull(2) = BridgeAny(2): HU_1 ∧ no bridge ⟹ no cycle
  at k = 3 on meet-⊥ cycles it is implied by Bridge(3) (h r = k bridges are flat over ⊥)  [O, 2 enc, frontier]
BridgeAny(k) ⟹ TopBandK(k)   [P noBridge_of_topBandK_hyp, k ≥ 2]
TopBand(k) ⟹ TopBandK(k)     [P topBand_hyp_of_topBandK_hyp]                       TopBand(2) R (s374_edgegap_hu1)
TopBandK(k): HU_{k−1} ∧ ⊤ ∉ R_k ⟹ no cycle   [NEW middle rung; status: see probes]
  ⟹ TopBandW(k)   [P topBandK_hyp_of_topBandW_hyp]
  ⟹ TopStageK(k): TK_{k−1} ∧ ⊤ ∉ R_k  (⟺ TK_{k−1} ∧ no full row in R_{k−1}, P top_not_mem_iff_noFull_of_tk)
                  [P topBandK_hyp_of_topStageK_hyp]
TopStageK(k) ⟹ StageC1⁺(k): TK_k ⟹ no cycle   [P topStageK_hyp_of_tk]
StageC1(k) (TK_{k−1}) ⟹ TopStageK(k)  [trivial]                                    StageC1(2) R (s374_stagec1)
TopBandW(k) ⟹ C1(world)   [P hu_of_world]
StageC1⁺(k) ⟹ StageTight(k): R_{k+1} tight ⟹ no cycle   [P tight_succ_iff (TK_k is a conjunct)]
StageTight(k) ⟹ C1(world)  [trivial: the world contains tightness]
```

Findings:
1. **The s374 models sit exactly on the TopBandK boundary.** Brute force (`probes/anat375.py`, `runs/r1_anat_s374.txt`;
   samples, not evidence): in all four s374 models `R_0 = {⊥}`, `R_1` has 41–43 elements, `R_2 = L`, so
   `st(⊤) = 2 = k`; `⊤` enters `R_2` only by the `a`-route, as `a r` for 18–21 rows `r ∈ R_1`, every one a bridge
   (`F ⊥ r = ⊥`), never by `b⁻¹` (`b ⊤ = ⊤ ∉ R_1`). Every cycle row lies in `R_1` (flat over the meet `⊥`); the full
   bridges include most of the cycle's own lines (6/6 in three models, 4/6 in `s374_stagec1`) and height-`k`
   bridges that are joins of two edge meets. So the s374 refutations are refutations of the rungs that allow
   `⊤ ∈ R_k`; none touches TopBandK, TopStageK, StageC1⁺, StageTight, TopBandW or C1(world).
2. **Missing rungs, now placed in Lean**: TopBandK, TopStageK, StageC1⁺, StageTight, MeetFlatFull/BridgeAny. The
   frontier ladder jumps from TopBand (⊤ ∉ R_{k−1}) to TopBandW (⊤ ∉ R_{k+1}).
3. **What tightness gives beyond HT on R_k** (candidate direction (b)): exactly two entry clauses
   (`tight_succ_iff`): `R_k` stays at height `≤ k + 1` (so `⊤ ∉ R_k`, hence no bridge for k ≥ 2, no full row in
   `R_{k−1}` under TK) and `a(R_k)` stays at height `≤ k + 1`. Every refuted C1 route used only the third clause.
4. **Proved rungs now pointless or vacuous** given s374:
   - `noCycleK_world_of_meetCycle`, `noCycleK_world_of_mcc`, `noCycleK_world_of_lmcc`, `noCycleK_world_of_edge`: their
     hypotheses (MeetCycle, `MCcK`, `LMCcK`, `EdgeMCcK`) are false as statements about all `F` at k = 2
     (`s357_*`, `s359_mcc_k2_h6`, `s374_stagec1_k2_c7_18` — the latter satisfies `LMCcK`'s hypothesis as defined in
     Lean: every element below a cycle row lies in `R_1`, where TK_1 holds). They remain true implications but are
     no longer routes.
   - `hu_topOut_of_tk` (TopBand ⟹ StageC1) and `th_of_topOut`/`th_zero` (TopBandH ⟹ TopBand; TopBandH(2) =
     UpBandC1(2)): both ends refuted at k = 2; live only at k = 3.
   - The whole PointerCycle route (`pointerForm`, `twoPeaks`, `twoFlatPeaks`, `lineGap_of_onePeak`, `lineColumn`):
     its target LineGap/TwoPeak is refuted at k = 2; no route remains through it.
   - `cycle_above_aBot` (AB): vacuous in the residue (`a_bot_of_diagFree`), as the frontier says.
   - **RelUpBand(3)/LevelTransfer**: the depth-2 case of MaxDepth(3) was reduced (§34.3z³⁶⁷, ³⁶⁹) to "UpBand at gap 2",
     whose base instance UpBandC1(2) is now refuted (`s374_edgegap_hu1_k2_c7_18`). RelUpBand(3) still holds on
     #11/#18, but its explanation is gone; it is a k = 3 rung without a k = 2 analogue.
   - Still live and used here: `noCycleK_cover_hu`, `noTriangleK_hu`, `noCycleK_world`, `noTriangleK_world`
     (they force depth ≥ 2, length ≥ 4; at k = 2 the meet is `⊥`), `top_mem_of_flatFull`, `flatLine_mem`,
     `meet_diagPre`.
5. C1 as used in C2's decomposition is the exit-up digraph (rows in `R_k`, landings outside `R_k`); the C1(world)
   probes since §34.3z³⁶¹ use NCCr (any height-`k` rows), a stronger statement. In the s374 models the exit-up
   digraph is empty (`R_2 = L`), so they say nothing about the exit-up C1 even outside the world.

## Reuse

`tbK`, `landK` (PhiBase.lean); `hu_of_world`, `topOut_succ_mono`, `top_mem_of_flatFull`, `noCycleK_cover_hu`,
`noTriangleK_hu`, `cycle_above`, `land_eq_sup_of_not_le` (HUCycle.lean); `HU`, `TH`, `nb_of_ohBelow`,
`htUp_of_tk_ohBelow`, `bridge_mem_one`, `noBridge_of_th` (StageNB.lean); `TK`, `tk_iff_bstage`, `top_not_mem_of_tk`,
`meet_diagPre`, `diagPre_mem_Rk`, `flatLine_mem`, `exitLine_not_flat`, `noClosedCycleK_up` (StageHinge.lean);
`noCycleK_world`, `hingeK_gen` (TightCycle.lean); `SuccClosedK` (MeetCycleMin.lean); `line_image_le_edge`
(EdgeCycle.lean); `mem_succ_iff`, `mem_succ_of_a`, `mem_succ_of_le_b` (SideEntry.lean); `row_a`, `le_a`
(Derived.lean); `iter_antitone_of_le` (LateParent.lean). New: everything in `Brief375.lean`.

## Lead programme — MeetFlatFull(k): a cycle forces a full row flat over its own meet

**Mode.** Signature inversion (entry instead of exclusion), on top of a ladder audit. Distant mechanism: an
obstruction is turned into a *producer* — the cycle is made to manufacture a stage entry (a generator of `R_2`),
the way a closure argument shows an output must become an input.

**Candidate lemma (conjectural).** For `k ≥ 2`, every finite lattice of edge-height `≤ H` with `OHAt` below `k`,
every monotone `F` with `HU_{k−1}`, and every minimal cycle `C` (a nonempty successor-closed set of height-`k` rows
`q < λ_q`, minimal for inclusion, `SuccClosedK`) with meet `t = ⨅C`, there is `r` with
`F(t, r) ≤ t` (flat over the meet) and `F(r, ⊤) = ⊤` (full).
Refined form **CycleBridgeK(k)**: such an `r` exists with `h r = k` and `r ≤ λ_c` for some `c ∈ C` — **refuted at
k = 2** by search in this brief (`cex/b375_cyclebridgek_k2_c7_18.json`: `HU_1`, no bridge of height 2, a chordless
6-cycle whose six lines are its only kind of flat full point). So the witness height is not uniform in k: height
`k` at k = 3 (Bridge(3)), height `k + 1` (the lines) possible at k = 2. MeetFlatFull keeps the height free.
At `k = 2` (meet `⊥`, forced by `noCycleK_cover_hu`): MeetFlatFull(2) = **BridgeAny(2)**: `HU_1` and no bridge exclude
cycles. At `k = 3` on meet-`⊥` cycles (MaxDepth(3)) the refined form is CycleBridge(3) (frontier, two encodings).

**Conditional payoff (proved, `Brief375.lean`).**
- `noFlatFull_cycle_world`: for any family `S` of height-`k` rows with landings of height `k + 1` in which every row
  has a predecessor with a different landing (every cycle; a minimal successor-closed set has one, paper:
  remove a row with no predecessor and the rest stays successor-closed), and `t = ⨅S`: in the world
  (`⊤ ∉ R_{k+1}`, `OHAt` below `k`) no point flat over `t` is full. Proof: the landings are prefixed
  (`line_prefixed`), their meet is `t` (`meet_lines` at each row and its predecessor), so `t` is
  diagonal-prefixed (`meet_diagPre`) and of height `≤ k − 1`; a flat point lies in `R_{h t + 1}` (`flatLine_mem`,
  NB from `nb_of_ohBelow`), a full one puts `⊤ = a r` into `R_{h t + 2} ⊆ R_{k+1}` (`top_mem_of_meetFlatFull`).
  Hence **MeetFlatFull(k) ⟹ C1 in the world** (the world gives `HU_{k−1}` by `hu_of_world`).
- `top_mem_k_of_meetFlatFull`: at depth ≥ 2 (`h t ≤ k − 2`, always under `HU_{k−1}`) the entry lands in `R_k`:
  **MeetFlatFull(k) ⟹ TopBandK(k)** (`HU_{k−1} ∧ ⊤ ∉ R_k` excludes cycles) ⟹ TopBandW(k), TopStageK(k),
  StageC1⁺(k) (placement lemmas above).

**Placement.** MeetFlatFull ⟹ TopBandK ⟹ {TopBandW, TopStageK ⟹ StageC1⁺} ⟹ C1(world) ⟸ TopBandW.
Above it: nothing proved implies it (TopBand would, but TopBand(2) is refuted and `⊤ ∉ R_{k−1}` is not an entry
statement). It is not the target restated: C1(world) is about `W(k) ∧ DiagFree(k)`; MeetFlatFull uses neither
DiagFree nor non-tightness of `R_k`, and its conclusion is an existence statement about `F` outside the stages.

**Testability.** Finitely refutable (an `F` with `HU_{k−1}`, a cycle, and no flat full point over its meet).
**Hypothesis world.** `HU_{k−1}` plus a cycle: inhabited (all four s374 models at k = 2, eleven banked models at k = 3).
Not vacuous; its conclusion is false on no banked model in its world (bank replay below).

**Counterexample anatomy and room.** A counterexample is an `HU_{k−1}` cycle with `st(⊤) ≥ k + 1` (by the payoff, at
depth 2), i.e. `⊤` entering one stage later than in every s374 model, through `R_k` rather than `R_1`. The nearest
refuted relative (TopBand(2), `⊤ ∉ R_{k−1}`) needed length 6 and width 18 (closure 7 14 10 20 #18, height 7); its
banked and re-found models all have the same anatomy: `R_1` ≈ 2/3 of `L`, `R_2 = L`, every cycle row and most
lines flat over `⊥`. Room coordinates reached: k = 2, height 7, width 18, all cycle lengths on the lattice (NCCr is
length-unbounded); width 19 was attempted on closure 7 20 10 20 #8 (n 61, height 7, width 19) and is **silent**: the relative
TopBand(2) is unsat there (4029 s), so that lattice has no room for the counterexample shape.

**Probe results (exact, one encoding, order lineage).**
- **TopBandK(2)** (`HU_1 ∧ ⊤ ∉ R_2`, NCCr) on #18: **unsat** (5162 s); hypothesis models: yes (vac SAT);
  calibrated mutant **TopBand(2)** (`HU_1 ∧ ⊤ ∉ R_1`, nearest refuted relative, banked `s374_edgegap_hu1`):
  **SAT by search** on the same lattice with the same tester (1475 s; re-checked by `verify375.py`, saved
  `cex/b375_topband_mutant_k2_c7_18.json`).
- **Bridge(2)** (`HU_1` ∧ no bridge of height `≥ k`, NCCr) on #18: **unsat** (5659 s); vac SAT. This is stronger than
  BridgeAny(2) = MeetFlatFull(2), which therefore holds on #18 too (every `HU_1` cycle there has a bridge of height
  2 or 3, and `⊥` is the meet of every minimal one).
- Sharpness of the bridge height (run 5, #18, NCCr): `HU_1` ∧ no bridge of height `≥ 3` (NB3): **unsat** (4546 s),
  vac SAT; `HU_1` ∧ no bridge of height exactly 2 (NBE2): **SAT** (2273 s; re-checked by `verify375.py`, saved
  `cex/b375_cyclebridgek_k2_c7_18.json`; no height-2 bridge, all 18 height-3 elements are bridges, including the six
  lines of the chordless 6-cycle [8, 19, 21, 18, 17, 9], meet 0). Under `HU_1` a bridge has height `≤ 3` (HT at `⊥`
  for columns of height `≥ 4`), so on #18 every `HU_1` cycle forces a bridge of height exactly `k + 1 = 3`, and a
  height-`k` bridge is not forced. This is the opposite height to k = 3 (Bridge(3): height `k`; height-`(k+1)`
  bridges alone not forced, `s366_hubk_k3_h6`). MeetFlatFull keeps the height free for this reason.
- Status: **provisional** (one encoding, one lattice with room; mutant fails there). Pushes owed below.

**Sample anatomy (not evidence; `runs/r1c_flatfull_anat.txt`).** In all 11 banked `HU`-world cycle models (2 at
k = 2, 9 at k = 3) the shortest cycle has meet `⊥` and a flat full point of height exactly `k` below one of its own
lines (the CycleBridgeK form); the cycle's own lines are flat full in 7 of 11 only, and `t` itself is never full.
The samples suggested a height-`k` bridge under a line; the exact run refutes that at k = 2 (above), and at k = 3
forbidding height-`(k+1)` bridges alone left cycles (`s366_hubk_k3_h6`), so "a line is full" fails at k = 3. Neither
named witness is uniform; the existential over the flat set is.

**Limit.** It does not touch C2/SinkCell; it proves C1 only through `⊤ ∉ R_{k+1}`, so it gives nothing outside the
world. It says nothing about which sink is good. At `k ≥ 4` the corpora have no room (`HU_3` admits no cycle on #18,
§34.3z³⁶⁷).

**Decisive open step (named): BridgeExtraction.** From a minimal cycle `C` under `HU_{k−1}` with meet `t`, produce
`r` with `F(t, r) ≤ t` and `F(r, ⊤) = ⊤`. Everything after it is proved. Known constraints on the construction:
(i) `r` is not a cycle row (a full row never lands) and not `t` (samples); (ii) `r` cannot be required to be a line
(fails at k = 3 and in 4/11 samples); (iii) at k = 2 the s374 models offer height-2 bridges that are joins of two edge
meets lying under one line, with `F(c, r) = ⊥` for the cycle row `c` owning that line (`runs/r1_anat_s374.txt`), which
matches the k = 3 anatomy "F(c, r) is ⊥ or an atom" (§34.3z³⁶⁶); but the exact run 5 shows that on #18 what is forced at k = 2 is a bridge of height 3 = k + 1 (height-2 bridges can be absent), so the construction must not fix the height. Suggested route: contrapositive, as a closure
argument — assume the flat set `Φ_t = {r : F(t, r) ≤ t}` (a down-set contained in `{r : b r ≤ t}`; its members above `t`
have height `≤ k + 1` by `HU` at `t`) contains no full row; then every `r ∈ Φ_t` has a proper descent `F(r, ⊤) < ⊤`, and the hinge columns
produced by `hingeK_gen`/`lineColumn` for consecutive lines (which are flat: `F t w ≤ L₀`, `t < F t w ⊔ t ≤ b`) must be
shown to close up around the cycle (`closing_at` closes at any closed `c ≤ T`). The measure to use is the stage of
`⊤` itself (`st(⊤) = h t + 2` is what the payoff needs), not a height band.


## Other programmes

### B. StageC1⁺(k): is C1 in the world an HT statement about `R_k`? (direction (b))

- **Candidate (conjectural).** Under `OHAt` below `k`, `TK_k` (HT on `R_k` at every high column) excludes every cycle
  of height-`k` rows.
- **Payoff.** `tbK` gives `TK_k` in the world, so StageC1⁺ ⟹ C1(world); `tight_succ_iff` shows `TK_k` is exactly the
  `b⁻¹` clause of tightness.
- **Placement.** TopStageK ⟹ StageC1⁺ (`topStageK_hyp_of_tk`: `TK_k` gives `TK_{k−1}` and `⊤ ∉ R_k` through
  `top_not_mem_of_tk`), hence TopBandK ⟹ StageC1⁺ and MeetFlatFull ⟹ StageC1⁺; StageC1⁺ ⟹ StageTight ⟹ C1(world).
  It sits one stage above the refuted StageC1(2) (`TK_{k−1}`).
- **Probe.** `TK_2` alone, NCCr on #18: **unsat** (5013 s), vac SAT. Mutant: StageC1(2) (`TK_1`, the nearest refuted
  relative) **SAT by search** on #18 with the same tester (1214 s; `cex/b375_stagec1_mutant_k2_c7_18.json`,
  re-checked by `verify375.py`: TK_1 holds, chordless 6-cycle, meet 0, `st(⊤) = 2`). Holds with power on #18
  (provisional, one encoding).
- **Reading.** `TK_k` is HT, but on a stage that by `top_not_mem_of_tk` already excludes `⊤` and `b ⊤`; at `k = 2`
  it fails on all four s374 models only because `⊤ ∈ R_2`. So StageC1⁺ is expected to **collapse onto TopStageK /
  TopBandK** (the HT part is `TK_{k−1}`, the rest is `⊤ ∉ R_k`). Decisive open step: a model of `TK_{k−1} ∧ ⊤ ∉ R_k`
  with a `TK_k` violation and a cycle would separate them; on #18 none exists (TopBandK unsat).
- Testability: finitely refutable; mode: ladder audit; limit: as an HT statement it inherits the failure signature
  unless its proof goes through `⊤ ∉ R_k`.

### C. The world's real mutant, and a larger world (W⁺)

- **Candidate (conjectural), C1(W⁺).** `W⁺(k)`: `⊤ ∉ R_{k+1}`, every `z ∈ R_{k+1}` has `h z ≤ k + 2` (tightness
  relaxed by one), `R_k` not tight, DiagFree(k). Then no cycle.
- **Probe.** On #18 (k = 2): **unsat** (5773 s), vac SAT. This was run as the owed "real mutant" of C1(world); it did
  **not** fail, so it calibrates nothing, and C1 on #18 holds in the larger world W⁺(2). The bank shows why a
  single clause is not enough: `⊤ ∉ R_k` alone admits cycles (`s353_polygon_tight1_k2`, depth 1, `HU_1` fails;
  `s364_topstage_k3_h6`) (`runs/r1d_bank_topk.txt`).
- **What W⁺ and TopBandK share** is `⊤ ∉ R_k` (W⁺ gives `⊤ ∉ R_{k+1}`); they differ on `HU_{k−1}` (W⁺ does not
  give it: tightness at height `k + 2` gives HT on `R_k` only at columns of height `≥ k + 3`). So on #18 the cycle is
  excluded by `⊤ ∉ R_k` together with either `HU_{k−1}` or (`DiagFree` ∧ non-tightness ∧ the `k+2` bound). The
  programme: find the clause W⁺ uses in place of `HU_{k−1}` to kill depth-1 cycles and triangles (which `HU`
  kills by `noCycleK_cover_hu`, `noTriangleK_hu`); if it is DiagFree, that is the first rung that uses DiagFree.
- **Owed real mutants for C1(world)** (each one exact run on #18): (i) W(2) without DiagFree; (ii) W(2) without
  non-tightness; (iii) `R_3 ⊆ h ≤ 5`. The calibrated mutant on file is StageC1(2) (`TK_1`, refuted by search on
  #18: `direct375/r_stage_18.txt`, and again in this brief (`cex/b375_stagec1_mutant_k2_c7_18.json`, 1214 s)).
- Testability: finitely refutable; mode: ladder audit (the world's clauses one by one); limit: it explains the
  boundary, not a proof.

### D. The k = 3 HU forms at length 6 (direction (d)) — no new run needed

The frontier's caveat "the k = 3 HU-forms were only probed at lengths ≤ 5" is wrong for the NCCr runs: TopBand(3),
TopBandH(3), Bridge(3), MaxDepth(3), CycleBridge(3) were run with length-unbounded cycle columns (ex45/ex46/ex47
NCCr; cc3/cc4/cc5 CY, CYd, CYb) on #11 and #18, and those lattices do host `HU_2` cycles of length 6 and 7 (banked:
`s362_upband_k3_h6` shortest cycle 6, `s362_upband_k3_h7` 7, `s364_hutk_k3_h7` 7, `s365_hutb_k3_h6` 6;
`runs/r1b_bankreplay.txt`). Only the fixed-length depth-2 columns (TX/TQ/FB at m ≤ 5) were length-bounded. So at
k = 3 the missing room is width (and a second lattice of width ≥ 18 with k = 3 shapes), not length. At k = 3,
TopBandK(3) and MeetFlatFull(3) are implied on #11/#18 by TopBand(3) and by Bridge(3) ∧ MaxDepth(3) respectively
(two encodings each, frontier).


## Probe scripts

All in `probes/`; run from there with `PYTHONPATH=../..:/home/user/mordor/experiments/separation`.

- **`ej375.py`** (order lineage; copy of `direct375/ej5.py` with the world replaced). Encoding in words: `F` is an
  order-encoded table `P(x, y, u) ⟺ u ≤ F(x, y)` (monotone in both arguments, joins closed); `a` and `b` through
  post- and pre-fixed points; stages `R_0..R_{k+1}` by their definition (each `R_{i+1}` element is below a member of
  `R_i`, an `a`-image of one, or a column whose `b` is in `R_i`); descents and landings by first-low indices; NCCr =
  a nonempty set `S` of height-`k` rows with `q < λ_q`, each with an edge into `S`. The world is a `+`-joined list of
  flag families (`world_spec` docstring): `HUj`, `HTj`, `TKj`, `AHj`, `TOj`, `TAj`, `NBRm` (no bridge of height `≥ m`),
  `NBEm` (no bridge of height `m`), `Tj_b` (`R_j` of height `≤ b`), `NT`, `DF`, `W`; `@q,…` = cube split on rows.
  Each variant is solved in its own process; output prints the quantifier and SAT meaning; every SAT model is
  replayed by `check_spec` (brute force of the flags) and the inherited cycle replay. The `noTop` caveat of ej5 does
  not arise: flags are explicit.
  Usage: `python3 ej375.py 2 NCCr,vac closure 7 14 10 20 only 18 variants V2=HU1+TO2 M=HU1+TO1`.
- **`verify375.py`** (independent brute force, no shared code with the clauses): recomputes monotonicity, `a`, `b`,
  stages, every flag, the greatest successor-closed set, a shortest (chordless) cycle, its meet and edge meets, the
  stage of `⊤` and its generator (`anat375.analyse`). Used on every SAT model and every vac model.
- **`anat375.py`** (samples): stage anatomy of a model (sizes of `R_j`, how `⊤` and the first high element enter,
  all hypothesis flags, stages of cycle rows, lines and `a`-values). **`bankreplay375.py`** (bank replay):
  evaluates TopBand, TopBandK, TopBandW, StageC1⁺, StageTight and MeetFlatFull on every banked model (81 replayed,
  46 with a cycle). **`ffanat375.py`** (samples): which flat full points over the meet exist in `HU`-world cycles.

Budget (five exact runs; a run = one tester invocation on one corpus; capped attempts returned to budget as the
commission allows; samples counted as run 1):

| run | what | files |
|---|---|---|
| 1 | samples and bank replay (no search): s374 anatomy, bank replay of the candidates, flat-full anatomy, `⊤ ∉ R_k` replay | `runs/r1_anat_s374.txt`, `r1b_bankreplay.txt`, `r1c_flatfull_anat.txt`, `r1d_bank_topk.txt` |
| 2 | lead: V1 Bridge(2), V2 TopBandK(2), M TopBand(2) on #18 (first attempt capped with 6 processes on 4 cores; only M finished; V1, V2 re-run) | `r2a_lead_capped.txt`, `r2b_lead_topbandk_18.txt` |
| 3 | B and C: `TK_2` (StageC1⁺), W⁺ (relaxed world), on #18 (first attempt capped; `T3_3` StageTight dropped from the re-run since `TK_2` unsat implies it) | `r3a_stagetight_capped.txt`, `r3b_stagetk_mutant_18.txt` |
| 4 | lead push to width 19: TopBandK(2) and TopBand(2) on closure 7 20 10 20 #8 (n 61, H 7, w 19) | `r4_push_w19_c7_20_8.txt` |
| 5 | bridge-height sharpness (`HU_1` ∧ no height-3 bridge; `HU_1` ∧ no height-2 bridge) and the StageC1(2) mutant `TK_1`, on #18 | `r5_bridgeheight_stagec1mut_18.txt` |
| – | smoke test of ej375 on closure 6 12 9 40 #10, #12 (no room; tester validation only, not evidence) | console |
| – | TopStageK(2) on #18, stopped after 3 min as implied by run 2 | `r4x_topstagek_stopped.txt` |

**Report lines.**

All exact lines are one encoding (order lineage, `ej375.py`); #18 = closure 7 14 10 20 #18 (n 63, H 7, rank widths
1,7,16,18,13,6,1,1); #8w = closure 7 20 10 20 #8 (n 61, H 7, rank widths 1,7,18,19,9,4,2,1). NCCr is
length-unbounded. "vac" = the hypothesis alone.

```
TopBandK(2): HU_1 ∧ ⊤∉R_2 ⟹ no cycle | #18 (exact) | ∃F,cycle: SAT = counterexample
  room: k 2, H 7, w 18, all lengths | anatomy needs: HU_1 cycle with st(⊤) = 3
  HU-world: vac SAT | NCCr unsat (5162 s) | mutant TopBand(2) (HU_1 ∧ ⊤∉R_1, banked s374_edgegap_hu1) SAT 1475 s
    -> provisional (holds with power, one encoding)
TopBandK(2) push | #8w (exact) | same
  room: w 19 | mutant TopBand(2) unsat (4029 s); TopBandK(2) run killed (implied by mutant unsat)
    -> silent (no room for the shape on #8w)
Bridge(2): HU_1 ∧ no bridge of height ≥ 2 ⟹ no cycle (implies MeetFlatFull(2) = BridgeAny(2)) | #18 (exact) | same
  HU-world: vac SAT | NCCr unsat (5659 s) | mutant TopBand(2) SAT (same run) -> provisional
Bridge(2) at height 3: HU_1 ∧ no bridge of height ≥ 3 ⟹ no cycle | #18 (exact) | same
  HU-world: vac SAT | NCCr unsat (4546 s) | mutant CycleBridgeK(2) below SAT -> provisional
CycleBridgeK(2): HU_1 ∧ no bridge of height exactly 2 ⟹ no cycle | #18 (exact) | same
  HU-world: vac SAT | NCCr SAT (2273 s), verified, cex/b375_cyclebridgek_k2_c7_18.json -> refuted
StageC1⁺(2): TK_2 ⟹ no cycle | #18 (exact) | same
  vac SAT | NCCr unsat (5013 s) | mutant StageC1(2) (TK_1, banked s374_stagec1) SAT 1214 s, verified,
  cex/b375_stagec1_mutant_k2_c7_18.json -> provisional (holds with power)
TopStageK(2): TK_1 ∧ ⊤∉R_2 ⟹ no cycle | #18 | stopped after 3 min -> implied by TopBandK(2) unsat (topBandK_hyp_of_topStageK_hyp); no own line
StageTight(2), TopBandW(2), C1(world) on #18 | implied by StageC1⁺(2) / TopBandK(2) unsat (Lean placement) -> no new run
C1(W⁺(2)): ⊤∉R_3, R_3 of height ≤ 4, R_2 not tight, DiagFree ⟹ no cycle | #18 (exact) | same
  vac SAT | NCCr unsat (5773 s) | no mutant failing -> silent as a mutant of C1(world); holds on #18 (one encoding)
Bank replay (no search) | 81 banked models, 46 with a cycle
  TopBandK, TopBandW, StageC1⁺, StageTight: 0 failures | TopBand: 2 failures (s374_edgegap_hu1, s374_stagec1)
  MeetFlatFull conclusion false only on s364_topstage_k3_h6 (outside HU_{k−1}) | TO_k alone: refuted (s353_polygon_tight1_k2, s364_topstage_k3_h6)
```


## Pushes owed

For TopBandK(2), Bridge(2)/height-3 bridge, and StageC1⁺(2) (all provisional on #18 only):
- **Second encoding** (cc/tg lineage or a fresh one written from the statements), on #18, with TopBand(2) and
  StageC1(2) as the mutants.
- **Width**: a width-19+ lattice where the relative TopBand(2) is SAT. #8w has no room (TopBand(2) unsat). Candidates
  with heavier upper ranks, like #18's 13/6: closure 7 18 10 20 #14 (n 68, H 7, rank widths 1,7,17,21,14,6,1,1),
  closure 7 20 10 20 #15 (n 65, w 21), closure 8 16 10 10 #6 (n 57, w 19). A second width-18 lattice: closure
  7 16 10 20 #7 (n 64, upper ranks 11/7). Run the mutant first; only if it is SAT does the lattice have room.
- **Height**: H 8 at k = 2 (no lattice named; none was examined here).
- **k = 3**: TopBandK(3) is implied on #11/#18 by TopBand(3) (frontier); a wider k = 3 corpus is owed.
- **Lead's anatomy**: the counterexample shape is an `HU_1` cycle with `st(⊤) = 3`; no corpus has shown one yet.

## Already failed (do not repeat)

- Every C1 route that bans lower cells at a chosen set: the meet (MeetCycle, MCc), every element below a row
  (LMCc), edge meets (EdgeMCcK, EdgeGap), triples (TripleGap/TripleExists, FlatTriple), columns over lines (LineGap,
  FlatLineGap), height bands (UpBandC1, HTPoly, HT_3/HT_4), the stage `R_{k−1}` (StageC1(2)), and every count built on
  them (PeakSink, OnePeak, SinkWitness, PeakDominator) — banked in §2c of the frontier, the k = 2 ones by
  `s374_linegap_k2_c7_18`, `s374_tripleexists_k2_c7_18`, `s374_edgegap_hu1_k2_c7_18`, `s374_stagec1_k2_c7_18`.
- `⊤` kept out of `R_{k−1}` only (TopBand(2), TopBandH(2)): `⊤` then enters `R_k` (`s374_edgegap_hu1`,
  re-found here by search, `cex/b375_topband_mutant_k2_c7_18.json`).
- Named single witnesses for the bridge at k = 3: height-`k+1` bridges only, full landings in `R_1`
  (`s366_hubk_k3_h6`, `s366_hulf_k3_h6`). At k = 3 the bridge has height `k`.
- Anchoring at tops, full base, violators on L, cuts, collapses, extremal landings (frontier §4).

## Hard constraints

- **Sharpness boundary.** `s374_stagec1_k2_c7_18`: TK_1 (full HT on `R_1`, 41 of 63 elements) with a cycle and
  `st(⊤) = 2`. Any C1 argument must fail on it, i.e. must use `⊤ ∉ R_k` or a stronger entry clause.
  `s374_edgegap_hu1_k2_c7_18`: HU_1 ∧ `⊤ ∉ R_1` with a cycle: `⊤ ∉ R_{k−1}` is not enough.
- **Design rules on file**: goodness is not certified backwards across a non-tight stage; residue statements do
  not lift along the stage lift (probe each k); no anchoring at a top; transfers keep `R_{k+1}` tight.
- **This brief adds**: a C1 proof must use one of the two entry clauses of `tight_succ_iff` (R_k low, or a(R_k)
  low); the HT clause `TK_k` alone is not refuted either: `TK_2` alone excludes cycles on #18 (programme B), but `TK_k` contains the entry clause
  `⊤ ∉ R_k` (`top_not_mem_of_tk`), so this does not reinstate the HT signature.
- Non-tightness of `R_k` and DiagFree are used by no proved rung; the W⁺ run (programme C) shows that on #18 the exact height bound `k + 1` is not needed either.

## Formalization order

1. Install `Brief375.lean` (17 theorems, compiled against the pinned build with `lake env lean`, standard axioms):
   `tight_succ_iff`, `top_mem_succ_iff_of_tk`, `top_not_mem_iff_noFull_of_tk`, `top_mem_two_of_bridge`,
   `noBridge_of_top_not_mem`, the placement lemmas, `top_mem_of_meetFlatFull`, `line_prefixed`,
   `noMeetFlatFull_world`, `top_mem_k_of_meetFlatFull`, `noFlatFull_cycle_world`. These are the audit's lemmas.
2. Smallest missing piece of the payoff: **minimal successor-closed sets have predecessors** (`SuccClosedK` minimal,
   all landings distinct from their rows ⟹ `hpred`), then `c1World_of_meetFlatFull` for a `def MeetFlatFull` stated
   over minimal sets (pattern: `meetCycle_of_mcc`, `Nat.find` on `ncard`).
3. `MeetFlatFull ⟹ TopBandK` with `noCycleK_cover_hu` supplying depth ≥ 2 (`top_mem_k_of_meetFlatFull`).
4. Only then BridgeExtraction, smallest case first: k = 2, length 4 under `HU_1` (excluded? if so by which lemma),
   then the length-6 s374 shape.
No sorry, no new axioms, no `native_decide`/`bv_decide`.


## Expected report (one verdict per programme)

Taxonomy: `proves` / `conditional lemma` / `normal form` / `new conjecture` (pushed) / `provisional` /
`collapses onto X` / `restatement` / `refuted` / `untestable here` / `vacuous here`.

- Ladder audit: expected `normal form` (`tight_succ_iff`, `top_mem_succ_iff_of_tk`) plus the placement lemmas.
- Lead MeetFlatFull(k) / TopBandK(k): expected `conditional lemma` (payoff proved: `noFlatFull_cycle_world`) plus
  `provisional` (TopBandK(2), Bridge(2) on #18 with power, one encoding); `new conjecture` only after the second
  encoding and the pushes. A refutation would be an `HU_1` cycle with `st(⊤) = 3`: bank it.
- B StageC1⁺(k): expected `collapses onto TopStageK ⟸ TopBandK` (or `provisional` if a separating model appears).
- C W⁺: expected `provisional` (C1 in a larger world) and a named world clause replacing `HU`; the real mutant of
  C1(world) is still owed.
- D: `untestable here` for new k = 3 runs (no wider k = 3 corpus); frontier correction applied.


## Frontier corrections

1. **§3 note and §2b (k = 3 HU forms "only at lengths ≤ 5")**: wrong for the cycle-set runs. TopBand(3), TopBandH(3),
   Bridge(3), BridgeLand/FullLand(3), MaxDepth(3), RelUpBand(3), CycleBridge(3) were run with length-unbounded
   columns (ex-lineage NCCr/NCCd = a nonempty set with out-edges into itself; cc3–cc7 CY/CYd/CYb = "the rows carry
   a cycle"), and #11/#18 host `HU_2` cycles of length 6 and 7 (banked `s362_upband_k3_h6` 6, `s362_upband_k3_h7` 7,
   `s364_hutk_k3_h7` 7, `s365_hutb_k3_h6` 6, … per `runs/r1b_bankreplay.txt`). Only the fixed-length depth-2 columns
   (TX/TQ/FB, m ≤ 5) were length-bounded. The k = 3 room that is missing is width, not length.
2. **§2b rows for EdgeMCcK (k = 2: "two encodings") and LMCcK at k = 2 ("holds with power in two forms")** contradict
   §3, which marks both refuted by `s374_stagec1_k2_c7_18`. §3 is right for the Lean `def LMCcK`: in that model every
   element below a cycle row lies in `R_1` (rows have stage 1), where TK_1 gives HT at all high columns.
3. **§3 "Every C1 rung that does not use ⊤ ∉ R_{k+1} is now refuted at k = 2"**: imprecise. TopBandK(2) (`HU_1 ∧
   ⊤ ∉ R_2`), Bridge(2) and StageC1⁺(2) (`TK_2`) do not use `⊤ ∉ R_{k+1}` and hold on #18 (this brief). Correct
   form: every rung that allows `⊤ ∈ R_k` is refuted at k = 2; all four s374 models have `st(⊤) = k`.
4. **s374 anatomy, missing**: in all four s374 models `R_1` has 41–43 elements and `R_2 = L` (not only `st(⊤) = 2`
   for two of them); `⊤` enters only as `a r` for bridges `r ∈ R_1` (`b ⊤ ∉ R_1`); DiagFree fails; every cycle row is
   in `R_1`; the exit-up digraph X is empty, so they say nothing about the exit-up C1 used in C2's decomposition.
5. **Missing Lean results**: `top_mem_of_flatFull` and `hu_iff_bcol` (HUCycle.lean, §34.3z³⁶⁷) are absent from §2a;
   `top_mem_of_flatFull` is the payoff mechanism of this brief's lead.
6. **Missing ladder rungs** (placed by `Brief375.lean`): TopBandK, TopStageK, StageC1⁺, StageTight, MeetFlatFull
   (= BridgeAny at k = 2), CycleBridgeK; and the decomposition `tight_succ_iff`.
7. **§2b TopBand row "k = 2 is UpBandC1(2)"**: TopBand(2) is UpBandC1(2) with the extra hypothesis `⊤ ∉ R_1`
   (i.e. `a ⊥ ≠ ⊤`; `b ⊤ ≠ ⊥` is already `HU_1` at `⊥`). It is TopBandH(2) that equals UpBandC1(2) (`th_zero`).
8. **§3 RelUpBand line "(= UpBand at gap 2 …)" and §34.3z³⁶⁹ "UpBand holds at gap 2"**: the base instance at gap 2,
   UpBandC1(2), is refuted (`s374_edgegap_hu1`). RelUpBand(3) still holds on #11/#18, but LevelTransfer's reduction of
   MaxDepth(3)'s depth-2 case to UpBandC1^ρ(2) now has a refuted base form; mark it a conditional lemma whose
   hypothesis is refuted for ρ = h.
9. **§8 "a real mutant for C1-in-world (heights ≤ k + 3) is owed"**: the height-`k+2` relaxation was run here (W⁺(2) on
   #18) and is unsat, so it is not a mutant; the calibrated mutant on file is StageC1(2) (`TK_1`), re-found by search
   on #18 in this brief (`cex/b375_stagec1_mutant_k2_c7_18.json`). The remaining real mutants (DiagFree dropped,
   non-tightness dropped, heights ≤ k + 3) are owed.
10. **§7**: #18 has width 18 (rank 3; ranks 1,7,16,18,13,6,1,1). Width-19 lattices of similar size for pushes at k = 2:
    closure 7 20 10 20 #8 (n 61, H 7), closure 8 16 10 10 #6 (n 57, H 7); also closure 7 16 10 20 #7, #16 (w 18,
    n 64, 60, H 7) as second width-18 lattices.
11. **§2d anatomy item (§34.3z³⁶⁴)** generalises: in all 11 banked `HU`-world cycle models (k = 2 and 3) the
    shortest cycle has meet `⊥` and a height-`k` bridge below one of its lines (`runs/r1c_flatfull_anat.txt`,
    samples).

