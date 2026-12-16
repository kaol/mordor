# Brief run 45 (brief367): move the cycle up, not the witness down

## Repository and pin

- Repository `/home/user/mordor`, commit `9b964d3` ("§34.3z³⁶⁶: TopBandH(3) in two encodings; the full row is a height-k
  bridge below a landing"). Checked with `git log --oneline -1`. Nothing outside `experiments/amalgamation/brief367/` was
  written; no tracked file was edited.
- Everything this brief adds lives in `experiments/amalgamation/brief367/`: `Brief367.lean` (11 theorems, compiled,
  standard axioms), `probes/` (testers and brute-force checkers), `runs/` (logs and SAT models), `cex/` (three banked
  models with statements).

## Mission

Stop arguing a cycle downward from one named lower element; move the whole cycle up instead: a cycle whose rows meet at
t is, under `F ⊔ t` on `[t, ⊤]`, a cycle whose meet is the bottom and whose level is its depth, so every case of C1 under
`HU_{k−1}` reduces to bottom-meet cycles at levels ≤ k, and the bottom-meet case is attacked against the world's own
target `⊤ ∉ R_{k+1}` instead of a witness pinned ever lower in the stages.

**Failure signature (recomputed from frontier §4 and §34.3z³⁵³–³⁶⁶).** Every route fixes one lower element (⊥, a cover
s of height k − 1, the meet, an edge meet, now the bridge) and argues the cycle down from HT at it, through one row map
`F s`. When that fails, the next rung names one more witness and places it lower in the stages: `⊤ ∈ R_{k−1}` (TopBand),
a high full row in `R_{k−2}` (TopBandH), a bridge in `R_1` (Bridge(3)), a bridge below a landing (BridgeLand(3)). Each
rung makes the witness more precise and the open step harder, while the world needs only `⊤ ∉ R_{k+1}`. The mission
negates both halves: the object argued from is the whole cycle, carried up (not one element below it); and the target
is widened to `R_{k+1}` (not narrowed to `R_1`).

## Frontier

### Definitions (restated, checked at `lean/Mordor/StageNB.lean`, `StageHinge.lean`, `Orbit.lean`, `HeightInduction.lean`)

- `L` a finite complete lattice with no chain of length H + 1 (`NoChain α (H+1)`), `h = height H`, `F : α →o α →o α`.
  `a x` = greatest fixed row value, `b y` = least column value (`col_b`, `b_le`).
  Stages `R_0 = ↓⊥`, `R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j))` (`Rk`, Orbit.lean). `OHAt H` : `⊤ ∈ R_H` for every lattice
  of edge-height H (HeightInduction.lean).
- World `W(k)`: `OHAt` below k, every `z ∈ R_{k+1}` has `h z ≤ k + 1`, `h ⊤ ≥ k + 2` (so `⊤ ∉ R_{k+1}`).
- High column: `h y ≥ k + 2`. Row q of height k with landing `λ_q` = first element of height ≤ k + 1 on the descent
  `(F q)^[i] ⊤`; only rows with `q < λ_q` are nodes. Exit-up edge `c → e` iff `e ≤ λ_c` and `λ_e ≠ λ_c`.
  A *cycle* is a nonempty successor-closed node set S (each minimal one is a chordless directed cycle).
  Depth of S = `k − h(⨅S)`.
- `HU F H k j` : no s with `h s ≤ j` has `F s B ≤ s` at a high `B ≥ s` (StageNB.lean:103).
  `TK F H k j` : HT on `R_j` (StageHinge.lean:47). `TH F H k j` : no `r ∈ R_j` with `h r ≥ k` and `F r ⊤ = ⊤`
  (StageNB.lean:117).
- Bridge (k = 3): `F ⊥ r = ⊥`, `F r ⊤ = ⊤`, `h r = k` (StageNB.lean:133–141).

### Established results used

- Ladder (frontier §3, lines 255–277, checked at source): `C1(world) ⟸ StageC1(k)` [tbK, paper] `⟸ TopBand(k)`
  [`hu_topOut_of_tk`, StageNB.lean:109] `⟸ TopBandH(k)` [`th_of_topOut`, :122] `⟸ Bridge(3)` [`noBridge_of_th`,
  `bridge_mem_one`, :136–141] `⟸ BridgeLand(3)` [trivial]. `TH_0` holds (`th_zero`), so TopBandH(2) = UpBandC1(2).
- Depth 1 and triangles under TK: `noCycleK_cover_stage_ohBelow`, `noTriangleK_stage_ohBelow` (StageNB.lean:54, 65).
- Hinge: `noClosedCycleK_up` (StageHinge.lean:113), `meet_lines`, `noTriangleK_core`, `land_capture_row`
  (TightPoly.lean:107, 40, 32); `flatLine_mem` (StageHinge.lean:225); `nb_of_ohBelow`, `htUp_of_tk_ohBelow`
  (StageNB.lean:35, 48); `diagGood_of_ohBelow` (FeederStage.lean:29); `tbK` (PhiBase.lean:68); `mem_succ_of_a`,
  `mem_succ_of_le_b` (SideEntry.lean:30, 34); `Rk_mono` (Stable.lean:55); `iter_antitone_of_le` (LateParent.lean:5071).
- Exact evidence (frontier §2b, checked against §34.3z³⁶⁶): TopBandH(3) unsat on #11, #18 in ex46 and cc4; Bridge(3)
  unsat in ex47 and cc4; BridgeLand(3), FullLand(3) one encoding; mutant (height-(k+1) bridges only) SAT on #11
  (`s366_hubk_k3_h6`); LF1 refuted (`s366_hulf_k3_h6`); UpBandC1(2) two encodings (hu.py 39/39, ex44 0/40).

### New (this brief, `Brief367.lean`, all `#print axioms` = propext, Classical.choice, Quot.sound or fewer)

| theorem | statement |
|---|---|
| `hu_iff_bcol` | `HU_j` ⟺ every high B with `b B ≤ B` has `h (b B) > j` (normal form; same shape as `tk_iff_bstage`) |
| `noCycleK_cover_hu` | depth-1 cycles excluded by `HU_{k−1}` alone (via `noClosedCycleK_up`) |
| `noTriangleK_hu` | triangles excluded by `HU_{k−1}` alone (via `noTriangleK_core`) |
| `topOut_succ_mono` | `⊤ ∉ R_{k+1}` ⟹ `⊤ ∉ R_{k−1}` |
| `hu_of_world` | `OHAt` below k and tight `R_{k+1}` ⟹ `HU_{k−1}` |
| `mem_of_lowB` | `b r ≤ r`, `h(b r) + 3 ≤ k`, `OHAt` below k ⟹ `r ∈ R_{k−2}` |
| `noBridgeK_of_th` | `TH_{k−2}` excludes full r of height ≥ k with `b r ≤ r`, `h(b r) ≤ k − 3` |
| `lowB_three_iff` | at k = 3 that condition is `F ⊥ r = ⊥` |
| `top_mem_of_flatFull` | `F s s ≤ s`, `h s + 1 ≤ k`, `F s r ≤ s`, `F r ⊤ = ⊤`, `OHAt` below k ⟹ `⊤ ∈ R_{k+1}` |
| `iter_sup_eq` | the descent of `φ ⊔ t` from ⊤ equals that of φ while it stays ≥ t |
| `sup_cell_iff` | for `t ≤ s`: `F s B ⊔ t ≤ s ⟺ F s B ≤ s` |

### Exact open target

TopBandH(k ≥ 3) beyond depth 1 and triangles; concretely at k = 3: `HU_2` (with `OHAt` below 3) excludes every cycle of
height-3 rows of depth 2 or 3. At k = 3 depth 2 means meet of height 1, depth 3 means meet ⊥.

## Ladder audit

Each rung re-derived from the lemmas it cites.

1. **`C1(world) ⟸ TopBandW(k) ⟸ TopBand(k)` — missing rung.** TopBandW(k): `HU_{k−1} ∧ ⊤ ∉ R_{k+1}` exclude cycles.
   TopBand ⟹ TopBandW by `topOut_succ_mono` (TopBandW's hypothesis is stronger). TopBandW ⟹ C1(world) by `hu_of_world`
   (the world gives `HU_{k−1}`) and `h ⊤ ≥ k + 2` with tight `R_{k+1}` (gives `⊤ ∉ R_{k+1}`). It is the weakest
   sufficient rung on file and is the one the world actually needs. It is not comparable with StageC1 by any proved
   lemma.
2. **Depth 1 and triangles under TopBand/TopBandH were cited from TK lemmas.** `noCycleK_cover_stage_ohBelow` and
   `noTriangleK_stage_ohBelow` take `TK_{k−1}`; TopBand/TopBandH assume only `HU_{k−1}`. The claim "TopBandH is open only
   beyond depth 1 and triangles" (frontier line 280, commission) had no Lean proof at the pin. Now `noCycleK_cover_hu`,
   `noTriangleK_hu`.
3. **Bridge(3) ⟸ BridgeLand(3), Bridge(3) ⟹ TopBandH(3)**: confirmed (`noBridge_of_th` gives the bridge ban from
   `TH_1`; BridgeLand forbids fewer bridges). **General k**: `noBridgeK_of_th` places Bridge(k) (full rows with
   `b r ≤ r`, `h(b r) ≤ k − 3`) above TopBandH(k) for every k ≥ 3; `lowB_three_iff` shows it is literally Bridge(3) at
   k = 3. Also the literal Bridge (`F ⊥ r = ⊥`) implies TopBandH(k) for all k ≥ 3 (`bridge_mem_one`, `Rk_mono`).
4. **FullLand(3) is unplaced.** No lemma relates "no landing with `F(λ_q, ⊤) = ⊤`" to TH, TopBand or the world: a full
   landing r puts ⊤ into the stage after r's, and landings of exit rows are not in `R_k` in the world. It is a side
   statement, not a rung.
5. **Equivalence check.** No rung found equal to the target in other words; TopBandW is strictly the weakest.

## Reuse

`noClosedCycleK_up`, `hingeK_gen` (TightCycle.lean:32), `meet_lines`, `noTriangleK_core`, `land_capture_row`,
`flatLine_mem`, `nb_of_ohBelow`, `htUp_of_tk_ohBelow`, `diagGood_of_ohBelow`, `tk_iff_bstage`, `th_of_topOut`,
`bridge_mem_one`, `noBridge_of_th`, `closed_sInf`, `tallCap_world` (MeetCycle.lean:49, 123), `iter_antitone_of_le`,
`Rk_mono`, `mem_succ_of_a`, `mem_succ_of_le_b`, and the 11 theorems of `Brief367.lean`.

## Lead programme: LevelTransfer and MaxDepth

**Candidate lemma (conjectural), MaxDepth(k).** For every finite complete lattice with no chain of length H + 1, every
monotone F, every k ≥ 2 with `OHAt` below k and `HU_{k−1}`: every cycle S of height-k rows `q < λ_q` has `⨅S = ⊥`.

**Transfer lemma (proved on paper; Lean steps 1–2 done).** Let S be a cycle at level k with meet t, depth d = k − h t.
Put `G x y = F x y ⊔ t` on `I = [t, ⊤]` and `ρ x = h x − h t`.
1. For `c ∈ S` (so `c ≥ t`), the descent of `G c` from ⊤ equals that of `F c` while it stays ≥ t (`iter_sup_eq`); it
   stays ≥ `λ_c ≥ c ≥ t` down to `λ_c`, so the G-landing (first point with `ρ ≤ d + 1`) is `λ_c`.
2. Rows have `ρ = d`; edges (`e ≤ λ_c`, `λ_e ≠ λ_c`) are unchanged. S is a G-cycle at ρ-level d with meet `t = ⊥_I`.
3. For `x ≥ t` with `ρ x ≤ d − 1` and B with `ρ B ≥ d + 2`: `G x B ≤ x ⟺ F x B ≤ x` (`sup_cell_iff`). So `HU_{k−1}`
   for F gives `HU^ρ_{d−1}` for G on I; diagonal conditions (`G x x ≤ x`) transfer the same way.

**Conditional payoff.** Let BotCycle^ρ(d) say: for every finite complete lattice, monotone G and strictly monotone
`ρ` with `ρ ⊥ = 0`, `HU^ρ_{d−1}` (with NB^ρ) excludes cycles of ρ-level-d rows whose meet is ⊥. Then by the transfer,
C1 under `HU_{k−1}` at level k ⟸ BotCycle^ρ(d) for all d ≤ k, and MaxDepth(k) ⟸ BotCycle^ρ(d) for d < k.
At k = 3: depth 1 is proved (`noCycleK_cover_hu`); depth 2 ⟸ BotCycle^ρ(2), which is the bottom-meet part of
UpBandC1(2) in ρ-form (UpBandC1(2) is tested in two encodings in height form, open). So **DepthTwo(3) ⟸
UpBandC1^ρ(2)**, and the k = 3 open step shrinks to the bottom-meet case BotCycle(3).

**Placement.** MaxDepth(k) ∧ BotCycle(k) ⟺ TopBandH-under-HU part of C1 at level k; MaxDepth(k) ⟸ ∀ d < k
BotCycle^ρ(d) (transfer). It sits beside TopBandH, splitting it by depth; it is not implied by any rung on file.

**Testability.** Finitely refutable (a cycle above an atom under `HU_2`). Hypothesis world: `HU_2` and a cycle — not
vacuous (models on #11 and #18). Relaxation for calibration: HT at heights {0, 2} only (HX02), which has models.

**Counterexample anatomy.** A chordless cycle of ≥ 4 height-3 rows (triangles excluded) above an atom t, landings of
height 4, edge meets of height 2, HT holding at t (height 1) and at all height-2 elements. Smallest coordinates:
k = 3, h ⊤ ≥ 5, ≥ 4 height-3 elements above one atom. #11 has 3–10 height-3 elements above each atom, #18 has 4–12.
Run 5 shows #11 hosts exactly this shape (depth-2 4-cycle above atom 2) once HT at height 1 is dropped: room on #11.

**Mode.** Signature inversion (the cycle is moved, no element is named) plus a transfer lemma as distant mechanism.

**Limit.** (i) Intervals `[t, ⊤]` of #11/#18 are not graded (#11 has 10, #18 has 16 non-unit covers), so the transfer
lands in ρ-form, not height form: the hinge lemmas must be checked to use only strict monotonicity of height. (ii) The
bottom-meet case BotCycle(k) is not touched; at k = 3 it is where every banked HU_2 cycle lives. (iii) Stages do not
transfer: in I the G-stages need `restr`/`diagPostInv`, and t is diagonal-pre but not diagonal-post, so a G-bridge
(`G(t, r) = t`, `G(r, ⊤) = ⊤`) is only `F t r ≤ t`, `F r ⊤ ⊔ t = ⊤`, not a full row of F.

**Decisive open step.** UpBandC1^ρ(2): `HU^ρ_1` (with NB^ρ) excludes cycles of ρ-level-2 rows, for strictly monotone ρ
(first: does the k = 2 hinge, `noClosedCycleK_up` / `meet_lines`, use more than `height_strictMono`?). Then BotCycle(3).

## Other programmes

### B. CycleBridge(3) — the sharpest bridge form, localised to the cycle

**Candidate (conjectural).** k = 3, `OHAt` below 3, `HU_2`: every cycle S has some `c ∈ S` and a bridge r
(`F ⊥ r = ⊥`, `F r ⊤ = ⊤`, `h r = 3`) with `r ≤ λ_c`. **Payoff:** CycleBridge(3) ⟹ BridgeLand(3) ⟹ Bridge(3) ⟹
TopBandH(3) (contrapositive; BridgeLand forbids bridges below landings of any height-k rows, CycleBridge only those of
the cycle's own rows). **Placement:** just above BridgeLand(3). **Testability:** finitely refutable; world `HU_2` and a
cycle, not vacuous. **Mode:** localisation; it still names one element (the old signature) and is offered as the
statement the lead's bottom-meet case would have to produce. **Anatomy (samples only):** in 4 bank models
`F(⊥, ⊤)` is the bridge; bridges are usually diagonal points, but `s364_hutk_k3_h7` has none, so "the bridge is a
diagonal point" is refuted by the bank. **Limit:** the general-k form changes (programme C). **Open step:** why the
meet-⊥ cycle's lines feed `F(⊥, ⊤)` to a full row.

### C. FlatBridge(k) and the general-k bridge — target `R_{k+1}`, not `R_1`

**Candidate (conjectural).** `OHAt` below k, `HU_{k−1}`, a cycle ⟹ some s with `F s s ≤ s`, `h s ≤ k − 1`, and r with
`F s r ≤ s`, `F r ⊤ = ⊤`. **Payoff:** `top_mem_of_flatFull` gives `⊤ ∈ R_{k+1}`, so FlatBridge(k) ⟹ TopBandW(k) ⟹
C1(world). At k = 3 with s = ⊥ this is a bridge. Bridge(k) (`b r ≤ r`, `h(b r) ≤ k − 3`) is placed above TopBandH(k) by
`noBridgeK_of_th`. **Testability:** needs k = 4 room; **untestable here** on #18: `HU_3` at k = 4 has no cycle on #18
(run 3, 50 s). #11 at k = 4 not run (h ⊤ = 6 leaves ⊤ the only high column). **Open step:** a k = 4 corpus with room
(the search cost so far: one lattice, 50 s, empty).

### D. TopBandW(k) — normal form from the ladder audit

**Candidate.** `HU_{k−1} ∧ ⊤ ∉ R_{k+1}` exclude cycles. **Payoff/placement:** proved in Lean: TopBand ⟹ TopBandW ⟹
C1(world) (`topOut_succ_mono`, `hu_of_world`). **Testability:** implied by TopBand, which is unsat on #11 and #18:
silent where TopBand holds, **needs direct proof**. It is the target C's payoff and the lead's bottom-meet case
should aim at.

SinkCell and C2 were not probed.

## Probe scripts

- `probes/bf.py` — brute force from the statements: Kleene a, b; stages to k + 2; landings; nodes; edges; cores
  (successor-closed); chordless cycles; HU_j; bridges.
- `probes/verify367.py` — independent checker on JSON models: HU_{k−1}, cycle existence, MaxDepth failures (atoms with
  nonempty core above), CycleBridge failures, the k + 1 mutant, BridgeLand, chordless meet heights.
- `probes/patch367.py` → `probes/ex367.py` from `direct366/ex47.py` by asserted exact patches. Prints `WORLD FLAGS
  PARSED` and every column's SAT meaning. Columns: `NCCr` (SAT = a cycle exists); `NCCd` (SAT = a successor-closed S of
  nodes above an atom selected by a one-hot `At`: MaxDepth fails); `CBy` (SAT = a cycle with no height-k bridge below any
  landing of its own rows: CycleBridge fails; clause `¬S(c) ∨ ¬LD(c,z) ∨ ¬pre(⊥,r) ∨ ¬P(r,⊤,⊤)` for h r = k, r ≤ z);
  `CBm` (same, height k + 1: mutant). World flag `HX<digits>`: HT at the listed heights only. Every SAT model is replayed
  with asserts (S successor-closed; meet ≠ ⊥ for NCCd; no bridge on lines for CBy/CBm).
- `probes/patchcc367.py` → `probes/cc367.py` from `direct366/cc4.py`, columns `CYd`, `CBy`, `CBm` (second encoding;
  launched once, stopped, no result — see below).
- `probes/anat*.py` — bank anatomy (samples only).

**Runs** (all exact, single lattice, under `timeout`, logs in `runs/`):

| # | command essence | result |
|---|---|---|
| 1 | ex367 k=3 HU2 #11 NCCr NCCd CBy CBm | NCCr SAT, NCCd unsat, CBy unsat, CBm SAT; 337 s |
| 2 | ex367 k=3 HU2 #18 same | NCCr SAT, NCCd unsat, CBy unsat, CBm unsat; 847 s |
| 3 | ex367 k=4 HU3 #18 NCCr NCCd CBy | all unsat; 50 s |
| 4 | ex367 k=3 HU1 #11 NCCd | SAT (triangle above height-2 element 12; depth 1); 28 s |
| 5 | ex367 k=3 HX02 #11 NCCd | SAT (chordless 4-cycle [25,29,36,32] above atom 2; depth 2); 73 s |
| — | cc367 k=3 HU2 #11 CYd | stopped by the briefer after ~4.5 min before any output; no result |

Plus k = 2 smoke runs of ex367/cc367 (`runs/smoke/`, tester checks, not evidence) and a no-search bank replay
(`runs/bank_replay.txt`). Every SAT model was re-checked by `verify367.py` (`runs/verify_r1.txt`, and inline for runs 2,
4, 5): run-1 NCCr and run-2 NCCr have HU true, a cycle, meet ⊥; run-1 CBm fails the k + 1 mutant; run 5 has HX02 true,
HU_1 false exactly at the meet 2, chordless meet height 1.

**Bank replay (no search).** All HU_2 bank models (`s362_upband_k3_h6/h7`, `s364_hutk_k3_h7`, `s365_hutb/hutl_k3_h6`,
`s366_hubk/hulf_k3_h6`, `s360_lmcc_k3_h6`, and the ex46/ex47/cc4 models) pass MaxDepth and CycleBridge; their chordless
meets are all ⊥. Non-HU models `s364_topstage_k3_h6`, `s358_meetcycle_k3_h9` fail MaxDepth with meet height 2.

**Report lines.**

```
MaxDepth(3) (NCCd) | #11 (exact) | ∀ cycles S under HU_2, k=3: ⨅S = ⊥; SAT = a cycle above an atom
  room: h 6, width 17, depth 2 (the only open depth at k=3); anatomy hosted on #11 (run 5)
  HU2: hypothesis models 1 (NCCr SAT) | candidate failures 0 | mutant HX02 (depth-2 relative) SAT,
       mutant HU1 SAT (depth 1, not calibrated for depth 2) -> provisional
MaxDepth(3) (NCCd) | #18 (exact) | same
  HU2: hypothesis models 1 | candidate failures 0 | no mutant run on #18 -> silent
CycleBridge(3) (CBy) | #11 (exact) | ∀ cycles under HU_2: a height-3 bridge below a landing of the cycle;
                                     SAT = a cycle with none
  HU2: hypothesis models 1 | candidate failures 0 | mutant CBm (height k+1, relative of s366_hubk) SAT -> provisional
CycleBridge(3) (CBy) | #18 (exact) | same
  HU2: hypothesis models 1 | candidate failures 0 | CBm unsat -> silent
MaxDepth(4), CycleBridge(4) | #18 (exact) | k=4, HU_3
  HU3: hypothesis models 0 (NCCr unsat) -> vacuous here
Mutant "HU_{k−2} excludes cycles above an atom" | #11 (exact) | refuted: b367_hu1_depth_mutant_k3_h6
Mutant "HT at heights {0,2} excludes cycles above an atom" | #11 (exact) | refuted: b367_hx02_depth2_mutant_k3_h6
```

**Banked (`cex/`, each with `sets`, `F`, `k` and a statement; re-checked by `verify367.py` / `bf.py`):**
`b367_cbm_mutant_k3_h6.json` (run 1 CBm), `b367_hu1_depth_mutant_k3_h6.json` (run 4: triangle 30, 35, 31 above
height-2 element 12, HU_1 true, HU_2 false), `b367_hx02_depth2_mutant_k3_h6.json` (run 5: depth-2 cycle above atom 2,
HX02 true, HU_1 false at the meet).

**Sharpness read (two exact models, not a theorem).** The depth-d exclusion fails when HT is dropped at height k − d,
the meet's height: depth 1 needs height 2, depth 2 needs height 1.

## Pushes owed

- MaxDepth(3): HX02 mutant on #18; second encoding (`cc367.py CYd`) on #11 and #18; width (a corpus with more height-3
  elements above one atom); k = 4 (depths 2 and 3) on a corpus with room.
- CycleBridge(3): second encoding (`cc367.py CBy CBm`) on #11, #18; calibrated mutant on #18.
- BridgeLand(3), FullLand(3): second encoding (still owed from §34.3z³⁶⁶).
- A k = 4 corpus with room under `HU_3` (none known; #18 has none).

## Already failed (do not repeat)

From frontier §4: choose-the-row and anchor-at-tops routes; SelfDip; cut restriction `F ⊓ w`; collapse at q; extremal
landings; EverySinkGood, GoodIsSink; C1 from one lower row's HT (polygon, MeetCycle, MCc `s359_mcc_k2_h6`, LMCc
`s360_lmcc_k3_h6`); HT bands (HT_3, HT_4, AH_3 at k = 3; UpBandC1(3) `s362_upband_k3_h6/h7`; HTK(3), TopStage(3)
`s364_topstage_k3_h6`; HU ∧ TB / TL); XSecondLine `s361_xsecondline_k2`; bridges of height k + 1 only
(`s366_hubk_k3_h6`); stage-restricted full landings LF1 (`s366_hulf_k3_h6`). This brief: "the bridge is a diagonal
point" (`s364_hutk_k3_h7`, samples), HU_{k−2} above an atom (`b367_hu1_depth_mutant_k3_h6`), HT at heights {0, 2}
(`b367_hx02_depth2_mutant_k3_h6`).

## Hard constraints

- Sharpness: `HU_{k−2}` admits cycles at k = 3 (depth 1); HT at heights {0, 2} admits depth-2 cycles; HU_2 ∧ NB_2
  alone (UpBandC1(3)) admits cycles, so the stage or world must enter.
- Design rules on file: goodness cannot be certified backwards across a non-tight stage; non-tightness of `R_k` enters
  only through ExitUpExists; C1 statements concern any height-k rows.
- No sorry, no new axioms, no `native_decide` / `bv_decide`.

## Formalization order

1. Audit and move the `Brief367.lean` theorems (ladder-audit lemmas first: `noCycleK_cover_hu`, `noTriangleK_hu`,
   `topOut_succ_mono`, `hu_of_world`, `hu_iff_bcol`, `noBridgeK_of_th`, `mem_of_lowB`, `lowB_three_iff`,
   `top_mem_of_flatFull`; then `iter_sup_eq`, `sup_cell_iff`).
2. Transfer step 3 (landings and edges of G equal those of F on `[t, ⊤]`), stated on α for elements ≥ t with a
   height-like ρ, avoiding the subtype.
3. A ρ-form of `noClosedCycleK_up` / `meet_lines` (check which uses of `height` need more than strict monotonicity).
4. DepthTwo(3) conditional on UpBandC1^ρ(2); then MaxDepth(3) as a conditional lemma.

## Expected report

One verdict per programme: Lead (LevelTransfer/MaxDepth): expected `conditional lemma` (DepthTwo ⟸ UpBandC1^ρ(2)) plus
`provisional` (MaxDepth(3)), or `collapses onto UpBandC1(2)` if the ρ-form is the height form. B (CycleBridge(3)):
`provisional` → `new conjecture` after the pushes, or `refuted`. C (FlatBridge / general-k bridge): `untestable here`
until a k = 4 corpus exists; `normal form` for the placement lemmas. D (TopBandW): `normal form` (proved). Each with its
ladder update.

## Frontier corrections

1. Depth 1 and triangles under `HU_{k−1}` alone were not Lean theorems at the pin (the cited StageNB lemmas take
   `TK_{k−1}`); now `noCycleK_cover_hu`, `noTriangleK_hu`. Ladder line "TopBandH open beyond depth 1 and triangles"
   should cite them.
2. Missing rung: `C1(world) ⟸ TopBandW(k) ⟸ TopBand(k)` (`topOut_succ_mono`, `hu_of_world`).
3. FullLand(3) is unplaced on the ladder (no lemma relates it to TH or the world).
4. Normal form `hu_iff_bcol` (pairs with `tk_iff_bstage`).
5. General-k Bridge placement: `noBridgeK_of_th`, `mem_of_lowB`, `lowB_three_iff`; the literal bridge implies
   TopBandH(k) for all k ≥ 3.
6. Testers (frontier §7): ex47 adds BH0/BK0/BJ0/BL0 as well as LFj/LG0, cc4 adds BJ0; both are in the log (§34.3z³⁶⁶),
   not "not yet in the log".
7. Tools line: `closed_sInf`, `tallCap_world` are in MeetCycle.lean (file not named in the frontier).
8. Corpora: #18 has no cycle at k = 4 under `HU_3` (ex367, 50 s); #11 and #18 are not graded (10 and 16 non-unit
   covers), which matters for any interval argument.
9. direct366 logs do not print parsed flags (the BL0 incident class); ex367 prints `WORLD FLAGS PARSED`.
10. Anatomy (samples only): every chordless cycle in the HU_2 bank models has meet ⊥; the non-HU models
    `s364_topstage_k3_h6`, `s358_meetcycle_k3_h9` have meet height 2.
11. NEXT should split the open step by depth: depth < k reduces by LevelTransfer to lower levels in ρ-form; the
    bottom-meet case is what remains at each level.
