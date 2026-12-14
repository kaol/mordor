# Brief run 43: depth split of C1, a second-line certificate for goodness

All paths below are relative to `B = /tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run84/brief/`
unless they start with `/` or name a repository file (repository root `/home/user/mordor`).

## Repository, pin

`/home/user/mordor` at `9e1506c` (HEAD, "§34.3z³⁵⁹: MCc refuted on open configurations; local form LMCcK implies C1 in
Lean"). Read-only throughout. The Lean scratch copy `.../scratchpad/leanw` was checked identical to `lean/` at the pin
(`diff -rq` empty). Every Lean statement below compiles against it, with `#print axioms` = `propext, Classical.choice,
Quot.sound` (no `sorry`, no `native_decide`, no `ohAt_lt_five`).

## Mission

Stop naming ONE lower element. C1 at depth 2 needs HT at the meet and HT at the edge meets `c ⊓ e`, which are
different elements for different edges. At depth ≥ 3, HT does not suffice anywhere below the rows, and the missing
clause lives at elements that are NOT below any row. Separately, goodness can be certified by an incidence (a
second line through the exit row) without naming a sink.

## Frontier (used, checked at source)

- Definitions: `IsGood` (LateParent.lean), `Rk`, `height H`, W(k), `ResGood`, `DiagFree` (DiagBackGood.lean). Exit-up
  digraph X: on-time `q ∈ R_k`, `h q = k`, `q < λ_q ∉ R_k`, where λ_q is the first point of height ≤ k+1 on row q's
  descent. Edge `c → e` iff `e ≤ λ_c` and `λ_e ≠ λ_c`; then `λ_c = c ⊔ e` (`line_eq_sup`, ExitUp.lean).
- HT at t: no B with `h B ≥ k+2` and `F(t,B) ≤ t` (from `tbK`, PhiBase.lean, for every t ∈ R_k).
  Ta at t (a-side): no y with `h y ≥ k+2` and `y ≤ F(t,y)`.
- Chordless cycle = minimal successor-closed set (`SuccClosedK`, MeetCycleMin.lean). **Depth** of C = `k − h(⨅C)`.
  **Edge meets** `e_i = c_i ⊓ c_{i+1}`. A **triple** is an edge meet below three consecutive rows (`e_{i−1} = e_i`).
- Proved: `cutMaps_all_of_diagFree` (all from ResGood(k), k ≥ 2); `isGood_iff_exitCell`; `exitUp_trichotomy_ohBelow` /
  `_le_four` (exit row is riser / fed / sideways); `exitUp_no_twoCycle`; `noTriangleK_world` (TightPoly.lean);
  `noCycleK_cover` / `noCycleK_world` (depth 1, TightCycle.lean); `hingeK_gen`; `noCycleK_world_of_mcc`,
  `noCycleK_world_of_lmcc` (MeetCycleMin.lean); `exitRow_of_good` (MeetCycle.lean).
- Open target: ResGood(k), k ≥ 2. Route: C1 (no cycle in X) ∧ ExitUpExists (X ≠ ∅) give a sink; SinkCell (some
  sink is good) then gives ResGood.

## Ladder audit

| rung | status at 9e1506c | audit |
|---|---|---|
| CutMaps ⟸ ∀k≥2 ResGood(k) | P `cutMaps_all_of_diagFree` | confirmed |
| ResGood ⟺ CellProduction | P `isGood_iff_exitCell` | confirmed; equivalent to the target, carries no leverage |
| ResGood ⟸ C1 ∧ ExitUpExists ∧ SinkCell | paper (finite digraph) | confirmed. ExitUpExists is implied by ResGood (`exitRow_of_good`), so it is **untestable here** |
| C1(world) ⟸ LMCcK | P `noCycleK_world_of_lmcc` | **LMCcK is FALSE at k = 3** (cex/b43_lmcc_k3_h6.json, depth 3). The lemma is a conditional with a refuted hypothesis for k ≥ 3; at k = 2 LMCcK stays provisional |
| "C1 needs only HT_{k−1}" (§354, HTPoly_k) | listed as holding with power | **refuted at k = 3**: the same model has HT at EVERY element of height ≤ k = 3 and a chordless 6-cycle of the exit-up digraph among ALL height-3 rows. The §354 evidence is k = 2 only |
| CycCover (HT-only world) | listed as holding with power (k = 2) | **refuted at k = 3** by the same model (X = the cycle, meet ⊥, no cycle above a height-2 element) |
| hereditary MeetCycle (MeetCycle.lean docstring: "does not refute this hereditary form") | conjectural | refuted at k = 3 by the same model |
| C1(world) ⟸ EdgeMCcK ∧ DepthBound | **new, P** `noCycleK_world_of_edge` (EdgeCycle.lean, this brief) | at k = 2 DepthBound holds trivially (`k ≤ h(⨅C) + 2`), so C1(k = 2) ⟸ EdgeMCcK(k = 2) |
| EdgeMCcK (depth ≤ 2) | **new, provisional** | k = 2: 89/89 open configurations; k = 3 depth 2: 22/22 |
| EdgeMCc without a depth bound | **refuted** cex/b43_edgemcc_k3_h7.json | |
| ResGood ⟸ XSecondLine | **new, P** `good_of_secondLine_ohBelow` / `_le_four` | sufficient, strictly stronger than ResGood (it excludes risers). Unprobed |

Room note. The §356 and §358 k = 3 evidence (tall 9 4 1 8, tall 9 6 1 8) had no room. Those corpora contain 0
chordless cycles of length ≥ 4 with meet height ≤ k−2 (scan3.py, edge.py run 2). The k = 3 open configurations exist
only on closure 7 14 10 20 (lattices #17, #18), closure 7 14 13 20 (#11), and possibly tall 9 10 1 6 (15 shapes,
n 66–78, untested). closure 7 14 12 20 has no meet-⊥ shapes.

## Anatomy (asked first: where HT fails in the MCc refutations)

probes/anat.py on s359_mcc_k2_h6 and on 42 stored abs2/abs3 models (43 in total, runs/anat.txt):

- s359_mcc_k2_h6: cycle 7→8→11→12→10, edge meets e = [3,2,5,5,1]. HT fails only at atom **5 = e_2 = e_3**, which lies
  below the three consecutive rows c2 = 11, c3 = 12, c4 = 10 (witnesses B = 22, 23, with F(5,22) = 5). Atom 5 is also
  the hingeK_gen point ψ for edges 1 and 4 with s = ⊥.
- In all 43 models the violating atom is an edge meet, and it is a hingeK_gen ψ (43/43). It is never below exactly one
  row (0/43).
- probes/triple.py: 67/67 depth-2 models have an HT-violating edge meet that is a triple, i.e. below ≥ 3 consecutive
  rows. The 2 depth-3 models have no violating edge meet, but they do have one among the SECOND-order edge meets.
- probes/poly.py, 60 stored models. The distinct edge meets a_j with junction rows J_j form a level-(k−1) polygon for
  F s (s = meet). The level-(k−1) closing step `a_j ≤ F(s,T') ⊔ s` (AtomHinge) fails at some atom in 60/60 models.
  In 0/60 do all failing atoms violate HT, so the per-atom repair is refuted (abs2#0: atoms 2 and 1 have HT but fail
  AtomHinge). Every hinge witness w has `h w = k+1` and `F(s,w) ≤ s`, i.e. it is a FLAT column (480/480). 470 of these
  are cycle lines; the other 10 are `J ⊔ J'` of height 3.
- Line-image dichotomy (P `line_image_le_edge`): for φ = F s, every cycle line L_i is flat or `F s L_i ≤ c_i ⊓ c_{i+1}`.

## Reuse

TightPoly.lean: `land_capture_row`, `meet_lines`, `noTriangleK_core`. TightCycle.lean: `hingeK_gen`, `hingeK`,
`noClosedCycleK`, `noCycleK_cover`. MeetCycle.lean: `closed_inf`, `closed_point`, `closed_sInf`, `exitRow_of_good`,
`splitClose_collapse`. MeetCycleMin.lean: `SuccClosedK`, `MCcK`, `LMCcK`, `noCycleK_world_of_lmcc` (template for the
least-ncard argument). ExitUp.lean: `exitUp_trichotomy_ohBelow` / `_le_four`, `line_eq_sup`. DiagBackGood.lean:
`isGood_of_landCell`. LateParent.lean: `rowIter_succ_le`, `eq_of_le_of_height_ge`. GapPotential.lean:
`height_strictMono`. FeederStage.lean: `ohAt_lt_four`. WalkHinge.lean: `exists_pendant` (ported below).

New, in `B/EdgeCycle.lean` (namespace `Mordor.OrbitHeight`, imports `Mordor.MeetCycleMin`, all proved):
`EdgeMCcK` (def), `lmcc_depth_of_edge`, `noCycleK_world_of_edge`, `exists_pendantK`, `image_le_of_closed`,
`line_image_le_edge`, `lowCell_of_secondLine`, `good_of_secondLine_ohBelow`, `good_of_secondLine_le_four`.

## Lead programme A: C1 by depth. Edge HT at depth 2 (EdgeMCc), then DepthBound

**Candidate (conjectural) EdgeMCcK(H,k,F).** Let `idx` be a choice of descent point per row. Let C be a minimal nonempty
successor-closed set of height-k rows `c ≤ λ_c := (F c)^[idx c] ⊤` with `h λ_c ≤ k+1`, and suppose
`k ≤ h(⨅C) + 2` (depth ≤ 2). Then it is impossible that HT holds at `⨅C` and at `c ⊓ e` for every edge `c → e` in C.
(Lean `EdgeMCcK`. HT at only ≤ m+1 named lower elements, one per edge plus the meet.)

**Conditional payoff, PROVED** (`noCycleK_world_of_edge`, finite α). If EdgeMCcK holds, every minimal successor-closed
subset of S has depth ≤ 2 (DepthBound), `R_{k+1}` is tight, and `S ⊆ R_k` is a nonempty successor-closed family of rows,
then False. Proof: take a successor-closed C ⊆ S of least `ncard`; it is minimal. Each lower element needed lies
below a row in `R_k`, which is a down-set (`Rk_down`), so `tbK` gives HT there. At k = 2 DepthBound is automatic,
so **C1(k = 2) ⟸ EdgeMCcK(2)**. A one-line corollary is owed.

**Placement.** EdgeMCcK ⟹ LMCcK at depth ≤ 2 (`lmcc_depth_of_edge`); EdgeMCcK is strictly stronger, because its
hypothesis names fewer elements. It is implied by nothing on file. MCcK (HT at the meet only) is refuted (§359).
"HT at edge meets only" is refuted (cex/b43_edgeonly_k2_h6.json, where HT fails at the meet ⊥).

**Mechanism (why several elements).** Depth 2: the distinct edge meets a_j (height k−1) form a level-(k−1) polygon
for F s, closed by the level-(k−1) hinge except at FLAT columns w (F(s,w) ≤ s, `h w = k+1`, almost always a cycle
line). By `line_image_le_edge` a non-flat line maps into its own edge meet. The surviving open shapes always carry a
triple t (an edge meet below three consecutive rows, measured 67/67 above). HT at t puts the arc c_{i−1}, c_i, c_{i+1}
above one height-(k−1) element, which is the depth-1 situation of `noCycleK_cover`, with `hingeK_gen` at s = t giving
ψ = c_i. Triple-free depth-2 configurations were all closed by the single-map abstraction with HT at the meet alone:
27/27 on the complete c6 + t8 corpora. The mutant "triple configurations are closed" fails 11/37.

**Testability.** Finitely refutable in the relaxation. Hypothesis world: in W(k) (HT on all of R_k) cycles have no
model, so EdgeMCcK is tested in the abstraction that keeps HT only on the named set. That is the relaxation, and it
drops tbK everywhere else. Counterexample anatomy: a chordless first-landing cycle with m ≥ 4, meet height k−2, HT at
the meet and at every edge meet. Smallest coordinates seen for open shapes: k = 2, n ≥ 26, H 6, width ≥ 8, m 5.

**Mode.** Signature inversion: HT at m+1 different lower elements in one argument, one per edge. **Limit.** Only depth
≤ 2. At depth 3 it is refuted, and so is every HT-only statement (Programme B).

**Decisive open steps (named).**
1. **TF** (triple-free closure): a depth-2 chordless cycle with no triple is excluded by HT at its meet alone. This is
   a single-element statement, legitimate only on the triple-free branch. Probe evidence: exact 27/27 on complete
   corpora (no SAT beyond the filter). Proof route: flat-line analysis via `line_image_le_edge` plus level-(k−1)
   `noClosedCycleK` for F s.
2. **TripleReduction**: with HT at a triple t (`h t = k−1`, below c_{i−1}, c_i, c_{i+1}), `hingeK_gen` at s = t over
   the lines L_{i−1}, L_i gives `c_i ≤ F t T ⊔ t`. The step owed is to turn this into a chord or a shorter
   successor-closed set. Untested. A sharper candidate is TripleMCc (HT at the meet and the triples only).

## Programme B: DepthBound, i.e. what kills depth ≥ 3 (world clause beyond HT)

**Finding (exact + replay).** k = 3, closure 7 14 13 20 #11 (n 61, H 6, width 17): a chordless exit-up 6-cycle with
meet ⊥ (depth 3) and first landings, among ALL height-3 rows. HT holds at every element of height ≤ 3, and Ta holds on
↓C. That is cex/b43_lmcc_k3_h6.json, checked by brute force in probes/replay_k3.py. A bank replay done for this brief
shows **Ta fails at 17 elements of height ≤ 3, none of them below a row** (atom 6, six of height 2, ten of height 3).
The same holds for b43_edgemcc_k3_h7: 21 Ta failures at height ≤ 3. Both models violate W(3): ⊤ ∈ R_4, R_2 = L.

**Candidate (conjectural) HTTa_k-C1.** No chordless cycle of the exit-up digraph exists (any depth) when HT and Ta
hold at every element of height ≤ k. The intended reading is that the clause killing depth-3 cycles is a-side
tightness off the down-set of the rows, which is exactly what LMCcK and every one-element route never use.
**Payoff:** W(k) gives HT and Ta on all of R_k (tightness of R_{k+1}: `a(R_k)` and `b⁻¹(R_k)` have height ≤ k+1). If
R_k ⊇ {h ≤ k} along the cycle's support, the candidate gives C1. The decisive open step is otherwise to replace "every
element of height ≤ k" by "every element of R_k". Note that R_k need not contain the off-row Ta-failures, which is
why the world itself must be probed.
**Placement:** strictly between "HT at h ≤ k" (refuted, b43) and C1(world). **Testability:** finitely refutable in
the relaxation "HT_k ∧ Ta_k global, no stage clauses". **Owed probe (first in the next round):** direct355/ex4.py at
k = 3, NCC restricted to depth 3, on closure 7 14 13 20 (#11) and closure 7 14 10 20 (#18), with flags HT3 + AH3
(candidate) against mutant HT3 alone (SAT by b43, calibrated), then ablations TKj / tight1 / tightk. If the full world
W(3) is SAT there, C1 itself is refuted at k = 3 and the route must go to Programme C.

## Programme C: SinkCell / C2 bypassed. A second line certifies goodness (no named sink)

**Candidate (conjectural) XSecondLine(k).** Under W(k) ∧ DiagFree, some on-time exit row q (q ∈ R_k, `h q = k`,
landing λ = (F q)^[i] ⊤ of height k+1 not in R_k, q ≤ λ) lies on a descent point D = (F x)^[j] ⊤ of height k+1 of some
row x ≥ q with D ≠ λ.

**Payoff, PROVED** (`good_of_secondLine_ohBelow`, all k given OHAt below k; `good_of_secondLine_le_four`, k ≤ 4
unconditionally). Such a q is good. λ and D are F q-closed (`land_capture_row`, using q ≤ x), so the point q is
F q-closed (`closed_point`). From `F q λ ≤ λ` (`rowIter_succ_le`) and `image_le_of_closed` we get `F q λ ≤ q`.
The trichotomy rules out riser (the height count fails) and sideways, so q is fed, and `isGood_of_landCell` closes.
`lowCell_of_secondLine` is the lattice core. The proof uses W(k) only through `hk1` (R_{k+1} tight); `⊤ ∉ R_{k+1}`,
"R_k not tight" and DiagFree are not used. Those clauses must therefore enter through the EXISTENCE of the incidence.

**Placement.** ResGood ⟸ XSecondLine. XSecondLine is not implied by ResGood, since a riser need not lie on a second
line. Every proof of it is non-sink and non-digraph: it asks for an incidence, not a named element. The general form
is "some on-time exit row is F q-closed", which follows from the same proof; it is not separately formalized.
**Testability:** finitely refutable, because it can fail where ResGood holds through a riser. Calibrated mutant:
"EVERY exit row lies on a second line". It must fail wherever a non-good exit row exists, and EverySinkGood is refuted
(§353). **Unprobed** (budget spent): the first worker probe goes on brief353/probes/pc8.py (one-hot, full W(k)) on
closure 6 12 9 8 and tall 8 4 1 8 (k = 2), plus tall 9 4 1 8 (k = 3). **Decisive open step:** a production argument
for the incidence. Rows of R_k enter through a(R_{k−1}) and b⁻¹(R_{k−1}); the guess is that two different generators
above q give two lines.

## Programme D: ExitUpExists (X ≠ ∅)

**Candidate.** W(k) ∧ DiagFree ⟹ some on-time q ∈ R_k has λ_q ∉ R_k and q < λ_q. **Untestable here**: it is implied
by ResGood (`exitRow_of_good`), which holds on every corpus. Relaxation: drop DiagFree and the IH, keep W(k), and test
as a stage form (pc8.py world minus DiagFree). It must fail somewhere for the relaxation to say anything. **Payoff:**
with C1 it gives a sink. It is the only place where "R_k not tight" can enter. **Decisive step:** from z ∈ R_k with
`h z = k+1`, a height-k q ≤ z whose first landing escapes R_k. No mechanism is known; needs direct proof. Lowest
priority.

## Probe scripts (encodings in words)

- **probes/edge.py** (built on direct359/abs3.py `solve2` / `replay2`, imported unchanged). Per configuration, exact
  CaDiCaL search. The lattice is fixed. The configuration is a chordless cycle (m ≥ 4) of height-k points with lines
  `c_i ⊔ c_{i+1}` of height k+1 and meet height ≤ k−2 (or meet ⊥ with `meet0`). It is kept only if the single-map
  abstraction (HT at the meet) is SAT ("open"). F is two-argument, one-hot, monotone; lines are closed for every
  F(x,·) with x ≤ c_i; λ_i is the FIRST landing. HT is imposed on the column's set: M = meet (mutant MCcK), E = edge
  meets, Em = meet + edge meets (lead), LH1 = all of height ≤ k−1 below rows, I = meet + iterated edge meets,
  LHd / G1 / Gk = down-set incl. rows / global h ≤ k−1 / global h ≤ k, M2 / Em2 = without first landing.
  **SAT = counterexample to the column.** Run-5 bug: the columns then called LH2 / G2 ran without first landing; it is
  documented in the docstring and conclusions rest only on LH1 / G1 / I.
- **probes/replay_k3.py**: independent brute force on SAT models. It checks monotonicity, first landings, a chordless
  exit-up cycle among ALL height-k rows, closedness, HT (global and ↓C), Ta on ↓C, stages and width.
- **probes/anat.py, poly.py, triple.py, tripcount.py, scan3.py**: brute force on stored models or shape counts, no SAT.

## Report lines (5 exact runs used: runs/r1–r5; budget exhausted)

```
EdgeMCc depth<=2 (col Em) | edge.py exact per configuration | SAT = cycle survives with HT at meet+edge meets
  k=2: closure 6 12 9 40 (n 26-38, H 6, width 8-12) open 5; tall 8 4 1 24 (#22 n 45, H 8, width 11) open 6;
       closure 7 14 10 20 parts to #8 / #11 (n 34-63, H 6-7, width 11-19; jobs hit the 590s cap: partial corpus) open 78
  room: m 5-6 (m=7: no open configuration on c6/t8), meet height 0, edge meets atoms | anatomy needs: triple + flat line
  branch depth 2: hypothesis models 89 | candidate failures 0 | mutant M (MCcK, refuted §359) failures 89/89;
                  second mutant E (edge meets only) failures 40/89 -> provisional
EdgeMCc without first landing (Em2) | edge.py exact, c6 + t8 | 11 open | Em2 failures 0 | M2 failures 11 -> provisional
EdgeMCc depth 2, k=3 | closure 7 14 10 20 complete (#17 n 46 w 14; #18 n 63 w 19), meet height 1
  hypothesis models 22 | candidate failures 0 | mutant M failures 22/22 -> provisional (one corpus)
EdgeMCc depth 3, k=3 | closure 7 14 10 20 #18, closure 7 14 13 20 #11 (n 61 H 6 w 17), meet 0
  hypothesis models 9 | candidate failures 9/9 -> REFUTED (bank b43_edgemcc_k3_h7)
IterEdge (col I) depth 3 | same | failures 2/9 -> REFUTED (b43_lmcc_k3_h6)
LMCcK (col LH1; LHd/G1 replayed) k=2 | runs 1, 3 | failures 0/89, mutant M 89/89 -> provisional at k=2
LMCcK k=3 depth 3 | c7s13 #11 | failures 2/9; replay: HT at every h<=3 -> REFUTED
k=3 room scan: tall 9 6 1 8, tall 10 6 1 8: 0 open shapes -> silent (no room); closure 7 14 12 20: no meet-0 shapes
TF (triple-free depth-2 closed by single map) | c6 + t8 complete, shape counts | 27/27 closed; mutant "triple
  configurations closed" fails 11/37 -> provisional (two corpora, k=2 only)
```

## Pushes owed (lead)

Second encoding (ex5 full search with an edge-meet HT set, or an ex4-order encoding). k = 4 at depth 2 (no corpus
known). Width > 19. Length ≥ 7 (no open 7-cycle found: the room is absent, not the evidence). tall 9 10 1 6 at k = 3.
The full c7 k = 2 corpus (parts beyond #8 / #11).

## Already failed (do not repeat)

- Single-element routes: MCc / MCcK (§359), MeetCycle simple / closed / succ-pred (§357), CycCover in the HT world
  (k = 3, this brief), HTPoly_k at k = 3, hereditary MeetCycle (k = 3), LMCcK (k = 3).
- GoodIsSink, EverySinkGood (§353 / §357). Edge meets without the meet (b43_edgeonly). EdgeMCc at depth 3.
- Per-atom hinge repair (HT at each failing atom of the level-(k−1) polygon): 0/60.
- HT3 at the meet (threshold k+1) fails 60/60, so level-(k−1) `noClosedCycleK` cannot be applied verbatim. The
  obstruction is the flat columns.

## Hard constraints

Sharpness: a cycle with HT at the meet only exists (§359). A depth-3 cycle with HT everywhere at height ≤ k exists
(b43). Hence C1 at k ≥ 3 must use a non-HT clause of W(k) (Ta off the rows, or the stage structure of R_k). Testers
run only from scratch dirs. Lean: no `sorry`, no `native_decide`, no `ohAt_lt_five`.

## Formalization order

1. Port EdgeCycle.lean into the repo as is (audit lemmas: `lmcc_depth_of_edge`, `noCycleK_world_of_edge`,
   `line_image_le_edge`, `exists_pendantK`, `lowCell_of_secondLine`, `good_of_secondLine_*`). Add the k = 2 corollary
   C1(2) ⟸ EdgeMCcK(2).
2. `good_of_closedExit`: the general form of Programme C.
3. TF as a k-general lemma, then TripleReduction.
4. Record in the MeetCycleMin.lean docstrings that LMCcK fails at k = 3, and in MeetCycle.lean that the hereditary
   form fails.

## Expected report

A: provisional → (TF, TripleReduction) proved or refuted; conditional lemma already in hand. B: the result of the
world probe (C1 at k = 3 refuted, or HTTa provisional). C: probe of XSecondLine vs. mutant; conditional lemma in hand.
D: untestable here / relaxation result.

## Frontier corrections

1. Header line 3 says "§34.3z³⁵⁴ commit"; the pin is §34.3z³⁵⁹ (9e1506c).
2. §354 "C1 needs only HT_{k−1}" holds at k = 2 only. Refuted at k = 3 (HT even at every h ≤ k): cex/b43_lmcc_k3_h6.json.
3. CycCover (HT-only world) refuted at k = 3 (same model).
4. LMCcK refuted at k = 3, so `noCycleK_world_of_lmcc` is a conditional lemma with a false hypothesis for k ≥ 3. k = 2
   stays provisional.
5. The MeetCycle.lean hereditary-form docstring is now refuted at k = 3.
6. The §356 / §358 k = 3 evidence (tall 9 4 1 8, tall 9 6 1 8) had no room: 0 open shapes. k = 3 open corpora are
   closure 7 14 10 20 and closure 7 14 13 20; tall 9 10 1 6 is untested.
7. Anatomy sharpened: the HT violator is an edge meet below ≥ 3 consecutive rows (a triple), and a hingeK_gen ψ. At
   depth 3 it is a second-order edge meet. Add depth and triple count to the room vector.
8. Per-atom hinge repair refuted on stored models (poly.py, 0/60). Every level-(k−1) hinge failure is at a flat column.
9. k = 2 open configurations have m ∈ {5, 6} only on the corpora checked. There are no open 4-cycles.
