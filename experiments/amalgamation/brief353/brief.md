# Brief run 41 — CellProduction at level k ≥ 2 (outside briefer, frontier-only)

## Repository, pin
`/home/user/mordor` at `85c3fe2` ("§34.3z³⁵²: direct round on CellProduction — maximal landing is height-forced;
ExitLandingGood, MaxLandingGood refuted"). Read-only; nothing in the checkout was changed. Scratch Lean file checked
against the synced build at `scratchpad/leanw` (`lake env lean`, `import Mordor.CellExit`).

All paths below are under
`/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run77/brief/`:
`brief.md`, `Brief41.lean`, `probes/pc8.py`, `probes/room41.py`, `runs/` (logs, `runs.txt`, `room41.txt`, SAT dumps),
`cex/` (3 banked models), `work/` (samples-only scans, `bankreplay.py`).

## Mission
Stop naming the certifier. Put a structure on ALL on-time rows at once (the exit-up digraph), prove what is forced by
heights, and look for the certificate in a class that structure defines (its sinks), not in one row picked in advance.

## Frontier (checked at source)
- World W(k): ⊤ ∉ R_{k+1}, R_{k+1} tight (h ≤ k+1), R_k not tight; plus DiagFree(k) (`DiagBackGood.lean`: no r ∈ R_i,
  1 ≤ i < k, h r ≥ i, with r ≤ F(r,r)). Everything follows from ResGood(k ≥ 2) (`cutMaps_all_of_diagFree`).
- On-time q: q ∈ R_k, h q = k, q ≠ ⊤. λ_q: first element of height ≤ k+1 on row q's descent ⊤, F(q,⊤), …
- Proved: ResGood ⟺ CellK (`isGood_iff_cellK`); own cells exit (`landExit_of_ownCell`); ExitCell normal form
  (`isGood_iff_exitCell`); CommonLanding (`commonLanding_of_good`); SDCell (`good_of_superDesc`); DL base
  (`base_good_of_DL`, `dl_of_rowDesc`, LateParent.lean); feeder identity (`feeder_identity_stage`, `_le_four`,
  FeederStage.lean); PhiTransfer (`good_of_phiTransfer`, LevelKTransfer.lean); level 1 (`certAtom_all`).
- Level-1 tools re-read for this brief: `noTriangle`, `noTriangle_core`, `helly_landings` (NoTriangle.lean), `hinge`,
  `noClosedCycle`, `exists_pendant`, `walk_acyclic` (WalkHinge.lean), `star_W0` (SelfStar.lean), `fixed_of_raise`,
  `envNv`, `upLines` (RaiseLift.lean), `certAtom_of_noCut` (IntervalCut.lean).
- **Exact open target (CellProduction(k))**: in W(k) ∧ DiagFree(k), some on-time q has q ≤ F(q, λ_q).

## Ladder audit (all proved in `Brief41.lean`; axioms propext, Classical.choice, Quot.sound; no sorry; `_le_four`
uses `ohAt_lt_four` only)

| Lemma | Statement | Verdict on the rung it touches |
|---|---|---|
| `good_of_raiseCell` (RaiseLift_k) | q on time, g : α →o α with F q ≤ g pointwise, p = g^[m] ⊤, h p ≤ k+1, q ≤ F(q,p) ⟹ q good | level-k `fixed_of_raise`: raises transfer down for FREE at level k, provided the cell is read in F |
| `good_of_cell_onRowAbove` (SuperCell) | the same with g = F x, x ≥ q (any row, any height) | cells can be read on any row above q |
| `isGood_iff_raiseCell` | good ⟺ ∃ raise g reaching a cell point | **restatement**: every envelope / meet-of-descents / raise programme (direction (a)) searches for one p with DL F q p and q ≤ F(q,p) (`base_good_of_DL`). The level-1 device's raise lifts; its CUT does not (§350) |
| `isGood_iff_feeder_ohBelow`, `_le_four` (FeederCert) | good ⟺ q < a q ∨ b(λ_q) = q | **normal form**: the certificate is a rise or a column λ FED by q. CKl (the second half alone) is refuted (s345_ckl_h8), so the riser half is needed: in samples 376/934 models have only risers good |
| `exitUp_trichotomy_ohBelow`, `_le_four` | on-time q with λ_q ∉ R_k, q ≤ λ_q: riser (F q λ = λ, q < a q) ∨ mutual (F q λ = q = b λ) ∨ SIDEWAYS (F q λ ∥ q and λ = q ⊔ F(q,λ)) | **normal form**: the cell-less exit-up rows are exactly the sideways rows, whose landing is a "line" q ⊔ v. The level-1 line geometry comes back at level k |
| `rowTop_ne_top`, `phiK_top_ne_top` | q ∈ R_k, ⊤ ∉ R_{k+1} ⟹ F(q,⊤) ≠ ⊤, Φ_q(⊤) ≠ ⊤ | per-row candidate columns always exist; §350's blocking (Φ* = ⊤) concerns only the GLOBAL join over R_{k−1} |
| `line_eq_sup`, `exitUp_no_twoCycle` | two distinct height-k elements below a height-(k+1) element join to it; hence no 2-cycle in the exit-up digraph | the m = 2 case of the lead's NCC is free; NCC's content is polygons m ≥ 3 |

Where the CellExit hypotheses are used: `exitUp_trichotomy` uses OHAt below k only through `feeder_identity_stage` (to
exclude F(q,λ) < q). It does NOT use tightness, ⊤ ∉ R_{k+1}, non-tightness or DiagFree. `isGood_iff_feeder` uses
`hk1` (via `cellK_of_good`), `htop` (via `landExit_of_ownCell`) and OHAt below k. Of W(k), non-tightness is used by no
proved rung. It enters only through the existence statements below.

## Reuse
`cellK_of_good`, `isGood_of_landCell`, `landExit_of_ownCell`, `line_selfLand_seqK_cell`, `good_of_superDesc`,
`base_good_of_DL`, `dl_of_rowDesc`, `feeder_identity_stage`, `col_b`, `le_a`, `b_le`, `mem_succ_of_a`,
`mem_succ_of_cell`, `tbK`, `landK`, `not_good_of_ahead`, `eq_of_le_of_height_ge`, `height_strictMono`,
`iter_antitone_of_le`, `rowIter_succ_le`; level-1 `hinge`, `noClosedCycle`, `noTriangle_core`, `exists_pendant`,
`land_capture` (closedness of every landing for φ = F ⊥, any row), `helly_landings`.

## Lead programme — the exit-up digraph (ExitHinge_k)

**Objects (no row named).** X(k) = on-time q with λ_q ∉ R_k, q ≤ λ_q, λ_q ≠ q (exit-up rows; every good on-time row is
one, by `landExit_of_ownCell`). Edge c → e (c ≠ e ∈ X) iff e ≤ λ_c and λ_e ≠ λ_c; then λ_c = c ⊔ e (`line_eq_sup`).
Sink: c ∈ X with no out-edge.

**Candidates (conjectural).**
- (C1) **NoClosedCycle_k (NCC)**: in W(k) ∧ DiagFree(k), the exit-up digraph has no directed cycle. Equivalently there
  is no polygon c_1, …, c_m (m ≥ 3) of exit-up rows with λ_{c_i} = c_i ⊔ c_{i+1} pairwise distinct. m = 2 is proved.
- (C2) **SinkCert_k**: in W(k) ∧ DiagFree(k), some sink of the exit-up digraph is good (in particular X ≠ ∅).

**Conditional payoff (proof).** C2 ⟹ ResGood(k): a good sink c is on time, c ≠ ⊤, h c = k. Proof of C2 from parts:
(i) X ≠ ∅; (ii) C1, so the finite digraph on X is acyclic and has a sink; (iii) **SinkCell_k**: not every sink is
sideways. Then a non-sideways sink is a riser or mutual (`exitUp_trichotomy`), hence good (`isGood_iff_feeder`).
C2 ⟹ ResGood is unconditional. The step (i) ∧ (ii) ∧ (iii) ⟹ C2 is the trichotomy plus finiteness.

**Placement.** C2 ⟹ ResGood(k) (strict on samples: 18 good rows are non-sinks, but some sink was good in every sample,
so ResGood ⟹ C2 is open, not refuted). C1 is a structural rung of a new kind: it implies the existence of a sink and
nothing about cells. Its level-1 relatives are `noTriangle` (m = 3) and `noClosedCycle` (any m), both proved under ZT
for lines of height 2.

**Hypothesis world.** W(k) ∧ DiagFree(k) has models on every instance run (vac SAT on all 30 completed instances).
C1's counterexample needs a TRIANGLE in levels k, k+1 of L (three height-k points whose pairwise joins are three distinct
height-(k+1) elements). C2's counterexample needs |X| ≥ 2 with a good non-sink, i.e. a "V" (two lines sharing a point).

**Testability.** Both are finitely refutable and stronger than or independent of the target. Neither concludes "some
good element exists" unqualified: C1 concludes about named elements (cycles); C2 restricts the certifier to a
globally defined class.

**Mode.** Signature inversion (a set shown to contain a certificate, plus an invariant that holds for all rows) with
a set-aside reversal: the level-1 walk/hinge lineage (§318–§332, `WalkHinge.lean`) was set aside when route C proved
level 1. **Why the old reason no longer applies.** Route C's induction needs a global cut, and §350 found none at
level k. The walk lineage needs no cut. Its closedness (`land_capture` with φ = F ⊥) and ZT (F(⊥, B) ≠ ⊥ for high B,
which at level k is `tbK` at x = ⊥) both hold at every level. The level-1 walk ran on nodes with NON-exit landings,
where KHint stayed open. The lead's digraph runs on EXIT landings, where the certificates live (`landExit_of_ownCell`).

**Limit.** C1 gives a sink and nothing more. All the cell content is in SinkCell. The universal versions are refuted
(exact, banked): EverySinkGood (s41_everysinkgood_k2/k3); also, in samples only, "every sink line is a good row's
landing" fails on 29/934 and "every sideways row has a successor" on 281/315. So SinkCell must stay existential.

**Decisive open steps (named).**
- **TZ_k (for C1)**: the level-k replacement of the step of `hinge` / `noTriangle_core` where "φ(w) ≤ L₁, φ(w) ≠ ⊥"
  yields an ATOM t ≤ φ(T) of L₁. At level k one needs a height-k point t ≤ λ with t ≤ φ(T). For any v ≤ λ with v ≰ b,
  `line_eq_sup` already gives b ⊔ v = λ (this replaces `join_of_two_atoms`). The missing case is φ(w) ≤ b, which at
  level 1 is excluded by ZT and at level k is not. Candidates for φ: F ⊥ (closedness free by `land_capture`), or the
  meet row r = c_i ⊓ c_{i+1} (closedness along c_i's descent, ZT by `tbK` at r).
- **SinkCell_k**: in W(k) ∧ DiagFree(k), the sinks of the exit-up digraph are not all sideways. Level-1 analogue: the
  sink/star step (`selfStarLand`, `star_W0`), which needed KHint.
- **ExitUpExists_k**: X ≠ ∅. ResGood implies it, so it is untestable here. It needs a direct proof from
  non-tightness, and it is the only place where non-tightness can enter.

**Counterexample anatomy and room.** C1 needs a triangle at levels k, k+1. Triangle-bearing instances among those
run: k = 2: closure #1–#7, tall84 #2 #4 #5, tall86 #2 #5 (12 instances); k = 3: tall94 #1 (1 instance); H = 10: none
of the instances reached. Squares (m = 4) were not counted. C2 needs |X| ≥ 2; the SAT models of the mutant reached
|X| = 2–3.

## Other programmes

**P2 — Raise / envelope reading of the level-1 device (direction (a)).** Candidate: the level-k envelope raise
G_q(y) = ⨅ over late m ≥ q of envE(m, y) (the `envNv`/`upLines` construction with upLines replaced by late elements of
R_k above q). Payoff: `good_of_raiseCell` makes any G-cell point an F-certificate. Verdict: **restatement**
(`isGood_iff_raiseCell`). The raise is a super-descent, so it only searches for a DL point. What made level 1 work
was the cut w ≥ F(⊥,⊤) and the induction on [⊥, w], and that cut is what §350 lacks globally. Samples: a late row's
descent carries a cell for some row below it in only 325/934 models (`work/scan9.py`; consistent with §352 "late
elements are not producers"). Decisive step, if pursued: a cut that only needs `phiK_top_ne_top` per row, not the
global Φ*. Not probed (no exact run).

**P3 — Derived-map audit (direction (d)).**
- Upper interval [z, ⊤] with F_z = F ⊔ z makes on-time q ≥ z atoms. It names z (the signature). The transfer fails
  where it matters: an F_z-cell is q ≤ F(q,λ) ⊔ z, which is weaker than the F-cell.
- {⊥} ∪ {h ≥ k} with the interior map is a complete lattice and F is monotone on it, but this generalizes
  CollapseExists. **Collapses onto CollapseExists** (refuted, brief 40).
- Truncating to {h ≤ k+1} ∪ {⊤} breaks descents (a_G = ⊤).
- Collapsing R_{k−1} to a base is possible only if R_{k−1} = ↓z. That is the FullBase / CKb family (refuted).
Verdict: **collapses**. No probe.

**P4 — Counting / parity (direction (b)).** 13 natural counts (on-time rows, late elements, exit landings, exit-up
rows, fed columns, column cells, distinct landings, …) have no fixed parity over 934 stored models (`work/scan8.py`,
samples only). Two existence facts hold in every sample: X ≠ ∅ and "some sink is good" (C2). Verdict: no invariant
found (samples only). C2 is the counting statement that survives.

## Probe scripts
- `probes/pc8.py` = `verdict351/pc7.py` (one-hot `amalg_sat.Enc`: F monotone one-hot, A = gfp, B = lfp exact, stages
  r(i,z); descents DD, LAND) plus four columns, selector-guarded. The anchors were asserted to match exactly once.
  X(q) ⟺ r(k,q) ∧ LAND(q,z) ∧ ¬r(k,z) for some z ≥ q, z ≠ q. Edge EG(c,e) ⟺ X(c) ∧ X(e) ∧ ∃z ≥ e: LAND(c,z) ∧
  ¬LAND(e,z) (landings are unique). **NCC**: SAT = a world model with a nonempty S ⊆ X where every member has an in-edge
  and an out-edge in S. **NCCm** (mutant): the same with edges "e ≠ c, e ≤ λ_c" (landings may coincide).
  **SK**: SAT = no sink is good (X = ∅ included); good = OR_v≥q A(q,v) ∨ OR_i D(q,i,q). **SKm** (mutant): SAT = some
  sink is not good. Replay: every SAT model goes through brute force (`ivl.stagesOf`, recomputed X, edges, the greatest
  closed S, sinks, goodness). Usage: `python3 probes/pc8.py k vac,NCC,NCCm,SK,SKm CORPUS… [part i n]`, run from a
  scratch cwd.
- `probes/room41.py`: order-only room count (triangles at levels k, k+1). No SAT.
- `work/bankreplay.py`: C1, C2 and mutants on every bank model in W(k) ∧ DiagFree(k). No search.

## Report lines (exact runs: 5 of 5 used, all on the lead; logs in `runs/`, summary in `runs/runs.txt`)
```
NCC (C1) | exact | SAT = world model with a nonempty S ⊆ X, every member with in- and out-edge in S
  closure 6 12 9 8, k=2: |L| 18–29, H 5–6, width@k 4–11 | anatomy: triangle (7 of 8 instances have one)
     world 8 | candidate failures 0/8 | mutant NCCm 8/8 -> provisional
  tall 8 4 1 8, k=2: |L| 19–33, H 8, width@k 4–7 | triangles on 3 of 8
     world 8 | 0/8 | NCCm 8/8 -> provisional
  tall 9 4 1 8, k=3: |L| 22–34, H 9, width@k 3–7 (7 of 8 done; #7 timed out) | triangle on 1 of the 7
     world 7 | 0/7 | NCCm 5/7 -> provisional (room: 1 instance)
  tall 10 4 1 8, k=2: |L| 33–34, H 10 (2 of 8 done) | 0 triangles in the 2 done
     world 2 | 0/2 | NCCm 2/2 -> silent (no room)
  tall 8 6 1 8, k=2: |L| 22–39, H 8, width@k 5–10 (5 of 8 done) | triangles on 2 of the 5
     world 5 | 0/5 | NCCm 5/5 -> provisional
SinkCert (C2) | exact | SAT = world model in which no sink is good (X = ∅ included)
  closure k=2: world 8 | 0/8 | mutant SKm (EverySinkGood) 8/8 -> provisional
  tall84 k=2: world 8 | 0/8 | SKm 8/8 -> provisional
  tall94 k=3: world 7 | 0/7 | SKm 7/7 -> provisional
  tall104 k=2: world 2 | 0/2 | SKm 2/2 -> provisional (2 instances only)
  tall86 k=2: world 5 | 0/5 | SKm 5/5 -> provisional
Bank replay (26 bank models in the world): NCC 26/26, SinkCert 26/26; NCCm fails 12, EverySinkGood fails 10.
```
UNSAT rows are solver output, not proof. SAT rows were replayed by brute force.

## Pushes owed
- C1: room at k = 3 (only 1 triangle instance), at H = 10 (tall104 #4 #5 #7 carry triangles and were not reached), at
  width (tall86 #4 #6 #7), and squares (m = 4: a corpus with 4-cycles of lines at levels k, k+1, e.g. the §323
  `poly r 4` generator recast at level k). A second encoding (the worker's).
- C2: |X| ≥ 4, k = 3 at width 6, H = 10 in full, second encoding.

## Already failed (do not repeat)
Everything in the frontier's refuted list (violators on L, SelfDip, Dip ∨ Cut, Rise ∨ Dip ∨ Cut, CutTransfer without
Φ, CommonLanding ⟹ good, ExitLandingGood, MaxLandingGood, CollapseExists, ZTExists, CKb, CKl, DGC/EDG, PreDiagCollapse,
global roundings, top-anchored and full-base forms, FullBaseExists, BackGood(j, m ≥ 2), DiagTopK). New this run:
**EverySinkGood** (exact, banked: s41_everysinkgood_k2 |L| 18 H 6; s41_everysinkgood_k3 |L| 22 H 9) and
**NoClosedCycle with distinct rows** (exact, banked: s41_noclosedcycle_rows_k2 |L| 18 H 6). Samples only, not banked:
every sideways row has a successor in X (281/315 fail); every sink line is a good row's landing (29/934 fail); a late
row's descent carries a cell for a row below it (609/934 fail); every on-time feeder of an exit column of height k+1
is good (71 columns fail; the bad feeder and its column are order-disconnected from every good row and its landing in
all 71: certificates are not order-local to failed configurations).

## Hard constraints
Sharpness: ResGood holds on every finite instance tested, so only stronger or class-restricted statements are
testable. Level 1 is proved, and the level-k residue is k ≤ H − 2. Design rules: no named certifier (the signature);
the cell is read in F, never in a raised or restricted map, unless a transfer is proved (`good_of_raiseCell`,
`good_of_phiTransfer`).

## Formalization order
1. Install `Brief41.lean`'s lemmas (all proved): `good_of_raiseCell`, `good_of_cell_onRowAbove`,
   `isGood_iff_raiseCell`, `isGood_iff_feeder_ohBelow/_le_four`, `exitUp_trichotomy_ohBelow/_le_four`,
   `rowTop_ne_top`, `phiK_top_ne_top`, `line_eq_sup`, `exitUp_no_twoCycle`.
2. NCC for m = 3 (level-k `noTriangle_core`), then the decisive TZ_k step.
3. NCC for all m (level-k `noClosedCycle`; `wellFounded_of_acyclic` in WalkAcyclic.lean gives the sink).
4. C2 ⟹ ResGood (one line), then the finite assembly (i) ∧ (ii) ∧ (iii) ⟹ C2.
5. SinkCell, ExitUpExists (direct proofs; untestable as independent claims).
No sorry, no new axioms, no `ohAt_lt_five`.

## Expected report
One verdict per programme: Lead C1 (NCC), Lead C2 (SinkCert), P2 (raise: expected restatement), P3 (derived maps:
expected collapses), P4 (counting: samples only). Each with its ladder update.

## Frontier corrections
1. Add to the ladder as **normal forms**: FeederCert (good ⟺ rise ∨ b(λ_q) = q) and the exit-up trichotomy (cell-less
   exit-up = sideways, λ = q ⊔ F(q,λ)). Both are proved in `Brief41.lean` from `feeder_identity_stage`.
2. Mark the whole "raise / envelope / meet of shifted descents" direction as **restatement** at level k
   (`isGood_iff_raiseCell`). The level-1 device's raise transfers for free. Only its cut is missing.
3. §350's "Φ* = ⊤" concerns the global join only. Per row, Φ_q(⊤) ≤ F(q,⊤) < ⊤ always (`phiK_top_ne_top`). The
   level-1 base case `certAtom_of_noCut` (F(⊥,⊤) low) has no level-k obstruction per row; the obstruction is purely
   the global cut condition (blocked by ⊥ and R_1 rows, as §350 says).
4. The level-1 walk/hinge lineage (§318–§332) should be listed under **set-aside choices** at level k, with the
   reason it was set aside (route C closed level 1) and the reason that reason fails at level k (no global cut).
   The level-k lift is this brief's lead.
5. Widen the failure signature: besides naming one element, the refuted statements also share "EVERY member of a
   class certifies" (ExitLandingGood, MaxLandingGood, EverySinkGood, every sink line, every exit-column feeder). What
   survives is "SOME member of a globally defined class certifies" plus a structural invariant.
6. Bank: add s41_everysinkgood_k2, s41_everysinkgood_k3, s41_noclosedcycle_rows_k2 (in `cex/`, coordinates in the
   files; these are the smallest models found, not minimized further).
7. Room vector: add "triangles (and squares) at levels k, k+1" as a room dimension for every statement about landings
   of several rows. tall 10 4 1 8 #0 and #2 have no triangle. A corpus with planted polygons at level k is owed.
