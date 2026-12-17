# Brief run 46 (brief370): the two-level hinge

## Repository and pin

- Repository: `/home/user/mordor`, read-only, at commit `5acb49d` ("§34.3z³⁶⁹: RelUpBand(3) in two encodings
  (LevelTransfer exact), CycleBridge #18, row-⊥ landing time"). Checked with `git -C /home/user/mordor log --oneline -1`.
- Everything this brief wrote is under `experiments/amalgamation/brief370/`. No tracked file was edited and nothing was
  committed.
- Lean 4.28.0. `Brief370.lean` compiles against `import Mordor` with no sorry. Its 9 declarations use only
  `propext`, `Classical.choice` and `Quot.sound` (`runs/lean_compile.txt`).

## Mission

Stop arguing from HT at one lower element. Treat a depth-2 cycle as two levels at once:

- its edge meets form a level-(k−1) polygon;
- `noClosedCycleK_up` excludes that polygon given HT at the base over a band one column height lower;
- so the whole open step becomes this: kill the flat columns of height exactly k+1 that sit above junction rows, plus
  free edges, using HT at the second height (h t + 1, the cycle's triples).

## Failure signature (recomputed from frontier §4, checked against §34.3z³⁶⁰–³⁶⁹)

Every refuted or stalled route picks one lower element and argues from HT there:

- ⊥ (UpBandC1(3), WideBase, HT_3/HT_4/AH_3);
- the meet (MCcK; RU1 = HT at t only);
- one edge meet, or the edge meets alone (edge-only mutants);
- the bridge (Bridge, CycleBridge);
- a(⊥) (AB, which collapses onto MaxDepth).

Every route uses a single height of that element's level. §368–369 only moved the anchor: MaxDepth ⟺ LandMeet, then
RelUpBand(3), i.e. HT on [t, ⊤]. The gap-2/gap-3 boundary is where one height stops being enough.

The inversion used here, stated in the problem's terms:

- A depth-2 cycle is a polygon over the polygon. Its edge meets (height k−1) are the points of a level-(k−1) cycle.
- That polygon's lines are the junction rows. Each one is F(t,·)-closed, being the meet of two closed descent points.
- The level-(k−1) hinge uses HT at t over columns of height ≥ k+1. That is one height lower than "high" (≥ k+2).
- So the base t and the height-(k−1) elements above it are used together, at their two consecutive heights.

## Frontier

### Definitions (restated; checked at source)

- **Setting.** Finite lattice, longest-chain height h, F monotone in both arguments.
- **Rows and landings.** λ_q is the first descent point (F q)^i ⊤ with h ≤ k+1. Nodes are rows q of height k with
  q < λ_q (then h λ_q = k+1).
- **Exit-up edge.** c → e iff e ≤ λ_c and λ_e ≠ λ_c.
- **Chordless cycle.** A minimal nonempty successor-closed set (MeetCycleMin.lean `SuccClosedK`).
  - The probes also use chordless directed cycles z_0 → … → z_{m−1} → z_0 with no chord edge. Every directed cycle
    satisfies the `hsucc`/`hpred` interface of the hinge lemmas.
- **Cycle structure.**
  - The meet is t = ⨅Z; depth = k − h t.
  - Edge meets are em_i = z_i ⊓ z_{i+1}.
  - A **triple** is an x with x = em_i = em_{i+1}.
  - A **run** is a maximal cyclic interval of equal consecutive edge meets.
  - A **junction row** is z_{j+1} where em_j ≠ em_{j+1}.
  - A **free edge** is an edge with em_i = t.
- **HT forms.**
  - HT-up at x over band b: no y ≥ x with h y ≥ b and F(x,y) ≤ x. High band: b = k+2.
  - HU_j (`HU F H k j`, StageNB.lean:103) is HT-up at every element of height ≤ j over the high band.
  - EdgeMCcK uses the FULL form instead: every high B, not only B ≥ x (EdgeCycle.lean:35–45).
- **Flat column over t.** A column B with F(t,B) ≤ t. At t = ⊥, flat ⟺ b B = ⊥, and then B ∈ R_1
  (`flat_bot_iff_b`, `flat_bot_mem_one`, Brief370.lean).
- **TH_j** (`TH F H k j`): no r ∈ R_j with h r ≥ k and F(r, ⊤) = ⊤.
- **Bridge.** F(⊥,r) = ⊥, F(r,⊤) = ⊤, h r = k.

### Established results used (all at source)

- `noClosedCycleK_up` (StageHinge.lean): the level-k hinge. Lines are F s-closed, h s + 1 = k, with HT at s over
  columns B ≥ s of height > k+1.
  - The proof calls `hingeK` only on columns B ≥ L p (a line), so HT is needed only above lines.
  - `hingeK_gen` (TightCycle.lean) uses F s only as a monotone map.
- `meet_lines` (TightPoly.lean): two distinct height-(k+1) elements above a height-k element meet in it.
- `land_capture_row` (TightPoly.lean): every descent point of row c is closed for F(x,·), x ≤ c.
- `closed_inf`, `closed_point`, `splitClose_collapse` (MeetCycle.lean).
- `noCycleK_cover_hu`, `noTriangleK_hu`, `cycle_above`, `cycle_above_aBot`, `hu_iff_bcol`, `iter_sup_eq`,
  `sup_cell_iff` (HUCycle.lean).
  - `noCycleK_cover_hu` uses HT only at the common cover s (proof: `hu s …`).
- `bridge_mem_one`, `noBridge_of_th`, `th_of_topOut`, `th_zero` (StageNB.lean).
- `flatLine_mem`, `exitLine_not_flat`, `meet_diagPre` (StageHinge.lean).
- `line_image_le_edge`, `EdgeMCcK`, `noCycleK_world_of_edge`, `lmcc_depth_of_edge` (EdgeCycle.lean).
- Ladder status (frontier §3, re-read in the round log): UpBandC1(2) has 2 encodings; RelUpBand(3) has 2 encodings on
  #11 and #18; MaxDepth(3), TopBandH(3), Bridge(3) and CycleBridge(3) have 2 encodings each. UpBandC1(3) is refuted
  (`s362_upband_k3_h6`/`_h7`). MCcK is refuted (`s359_mcc_k2_h6`; §34.3z³⁵⁹ finds MCc on closure 6 12 9 40 #10 and
  #12, round log line 23779).

### Exact open targets

- **(A) GapTwo(k).**
  - Statement: for every t with h t = k−2, no cycle of height-k rows lying above t, given HT-up (high band) at every
    x ∈ [t, ⊤] with h x ≤ k−1.
  - Its t = ⊥ case is UpBandC1(2). Its atom case at k = 3 is RelUpBand(3).
- **(B) BotCycleH(3).** HU_2 ∧ TH_1 exclude meet-⊥ cycles of height-3 rows.

## Ladder audit

1. **GapTwo gives depth 2 at every k directly. LevelTransfer is not needed.**
   - Take a cycle with meet m, h m = k−2. GapTwo with t := m needs HT-up at x ∈ [m, ⊤], h x ≤ k−1, which HU_{k−1}
     supplies.
   - GapTwo is stated in F's own heights, so no ρ-form appears.
   - The frontier ladder routes "depth d < k" through LevelTransfer (`iter_sup_eq`, `sup_cell_iff`). It lists
     UpBandC1(2) as "needed in ρ-form for depth 2 at k = 3 via LevelTransfer" (frontier line 292, and line 299).
   - Depth 2 at k = 3 is RelUpBand(3) itself, which needs no ρ-form. LevelTransfer is needed only to turn the t = ⊥
     instance into a statement about a different lattice.
   - Rung change: **GapTwo(k) ⟹ MaxDepth-at-depth-2(k)** [trivial, any k], replacing "depth 2 ⟸ UpBandC1^ρ(2) via
     LevelTransfer".
2. **RelUpBand(k) ⟹ MaxDepth(k) is trivial, as placed.**
   - A cycle with meet m ≠ ⊥ lies above an atom t ≤ m.
   - HU_{k−1} gives HT at every x ∈ [t, ⊤] with h x ≤ k−1.
   - Confirmed; no change.
3. **EdgeMCcK is the FULL-HT form.**
   - Its HT clauses quantify over every high B, not B ≥ x (EdgeCycle.lean:42–45).
   - Its HU-form at depth exactly 2 is a different rung, called **EdgeGap(k)** here: no chordless cycle with meet t,
     h t = k−2, given HT-up at t and at every edge meet.
   - EdgeGap ⟹ EdgeMCcK-at-depth-2, because full HT ⟹ HT-up.
   - EdgeGap ⟹ GapTwo(k), at depth 2 and below:
     - take a chordless directed cycle Z inside the cycle; h(⨅Z) ∈ {k−2, k−1};
     - if h(⨅Z) = k−1, use `noCycleK_cover_hu`'s argument, with HT at ⨅Z ∈ [t, ⊤];
     - if h(⨅Z) = k−2, then ⨅Z = t and EdgeGap applies, since every edge meet lies in [t, ⊤] with h ≤ k−1.
   - The frontier places EdgeMCcK only on the world branch (C1 ⟸ EdgeMCcK ∧ DepthBound). The HU-form sits on the HU
     branch above GapTwo.
   - New rungs: **TripleGap(k) ⟹ EdgeGap(k) ⟹ GapTwo(k)**. The first step holds because triples ⊆ edge meets.
4. **WideBase(t) is refuted. Its meet-exact, free-edge-free form is a theorem.**
   - WideBase(t): HT-up at t alone, over band ≥ h t + 3 = k+1, excludes cycles above t.
   - It is refuted by bank `s353_polygon_tight1_k2` and `s364_topstage_k3_h6` (replay `runs/bank_replay_s35x_s36x.txt`).
     There the cycle's meet lies strictly above t.
   - Restricted to a chordless cycle with meet exactly t and no free edge, it is proved: `noRunPolygon` plus the glue
     under the lead below. HT is needed only above junction rows.
   - New rung, proved modulo the glue: **PolygonGap(k)**.
5. **WideBot(3) collapses onto Bridge(3).** WideBot(3) is: HU_2 ∧ no flat column over ⊥ of height ≥ k exclude cycles.
   Its hypothesis forbids height-k flat columns over ⊥, hence bridges. So Bridge(3) ⟹ WideBot(3) trivially, and its
   probe (Programme B) measured a consequence of a rung that already has two encodings.
6. **The S-form and chordless form of TripleGap/EdgeGap agree in the direction that matters.**
   - The tester's S needs only that every member has a successor in S.
   - A chordless directed cycle Z is such an S. Its S-triples and S-edge-meets are its own, since a chordless cycle has
     no inner chord.
   - So tester unsat ⟹ the chordless statement on that instance.

## Reuse

- Lean, at the pin: `noClosedCycleK_up`, `hingeK`, `flatLine_mem`, `exitLine_not_flat`, `meet_diagPre`
  (StageHinge.lean); `hingeK_gen` (TightCycle.lean); `meet_lines`, `land_capture_row` (TightPoly.lean); `line_eq_sup`
  (ExitUp.lean); `closed_inf`, `closed_point`, `splitClose_collapse` (MeetCycle.lean); `noCycleK_cover_hu`,
  `noTriangleK_hu`, `cycle_above`, `hu_iff_bcol`, `iter_sup_eq`, `sup_cell_iff` (HUCycle.lean); `bridge_mem_one`,
  `noBridge_of_th`, `th_of_topOut`, `th_zero`, `HU` (StageNB.lean); `EdgeMCcK`, `line_image_le_edge`,
  `exists_pendantK` (EdgeCycle.lean).
- New in `brief370/Brief370.lean`, namespace `Mordor.OrbitHeight`, standard axioms:
  - `noEdgePolygon`: abstract polygon of height-(k−1) points above t, with junctions that are meets of two
    F t-closed elements; HT-up at t over h B ≥ k+1 ⟹ False.
  - `noEdgePolygon_rows`: the same, with junctions as height-k elements on two distinct height-(k+1) descent points
    of rows above t.
  - `noClosedCycleK_upL`: `noClosedCycleK_up` with HT at s only at columns above some line L c.
  - `noEdgePolygonL`: `noEdgePolygon` with HT needed only at columns above a junction row.
  - `noClosedCycleK_upI`: indexed points, so a point value may recur with different lines. Successors carry a
    different value.
  - `noRunPolygon`: the run-indexed polygon, which is the exact interface a chordless cycle provides.
  - `flat_of_not_ht_band`: high-band HT plus a failure of the widened band gives a flat column of height exactly k+1.
  - `flat_bot_iff_b`, `flat_bot_mem_one`.
- Probes: `brief370/probes/ex370.py` (generated by `patch370.py` from direct369/ex49.py by asserted exact patches),
  `hu370.py` (from verdict362/hu.py), and the independent brute force `bf370.py` with `verify370.py`, `agg_m3.py`,
  `junc370.py`, `bridge370.py`, `anat370.py`, `anat_wb.py`, `replay370.py`.

## Lead programme: the two-level hinge, TripleGap(k)

**Candidate lemma (conjectural). TripleGap(k).**

- Setting: any finite lattice, any F monotone in both arguments, any k ≥ 2.
- Statement: there is no chordless directed exit-up cycle Z of height-k rows q < λ_q such that all of the following
  hold:
  - t := ⨅Z has height k−2;
  - HT-up holds at t: no y ≥ t, h y ≥ k+2, F(t,y) ≤ t;
  - HT-up holds at every triple x of Z.

**Proved normal form: PolygonGap(k), via `noRunPolygon`.**

- Setting: Z chordless with ⨅Z = t, h t = k−2, and no free edge.
- Claim: Z is excluded by HT-up at t over columns of height ≥ k+1 lying above a junction row of Z.
- Glue, on paper; not yet in Lean:
  1. Every em_i lies in [t, z_i) and is ≠ t, so h em_i = k−1.
  2. Not all em_i are equal: otherwise em_0 ≤ every z_i and so em_0 ≤ t. Hence there are R ≥ 2 runs.
  3. Index the runs cyclically by r. Set pt r := the run's value and J r := its end row z_{j+1}.
  4. Check `noRunPolygon`'s hypotheses with nx r = r+1 and pv r = r−1:
     - pt(r+1) ≤ J r, since J r is the start row of run r+1;
     - J(r+1) ≠ J r and pt(r+1) ≠ pt r, since R ≥ 2, the rows are distinct and runs are maximal;
     - pt r ≤ J(r−1) and J r ≠ J(r−1).
  5. Closedness: J r = z_{j+1} lies on λ_{z_j} (from the edge z_j → z_{j+1}) and on λ_{z_{j+1}}. These are distinct
     (edge condition) and both of height k+1. So `meet_lines` gives J r = λ_{z_j} ⊓ λ_{z_{j+1}}, and
     `land_capture_row` makes both closed for F(t,·).
- Consequence: under high-band HT at t, a depth-2 chordless cycle survives only if it has
  - a free edge, or
  - a **polygon-flat column**: B ≥ some junction row, h B ≥ k+1, F(t,B) ≤ t. By `flat_of_not_ht_band`, B then has
    h B = k+1 exactly.

**Conditional payoff: TripleGap(k) ⟹ GapTwo(k) ⟹ {UpBandC1(2), RelUpBand(3), MaxDepth at depth 2 for every k}.**

- Proof. Let S be a cycle above t under GapTwo's hypotheses, and take a chordless directed cycle Z ⊆ S.
  - ⨅Z ≥ t, and h(⨅Z) ∈ {k−2, k−1}: two distinct height-k rows meet below k, and there are no self-loops.
  - If h(⨅Z) = k−1, apply `noClosedCycleK_up` with s = ⨅Z, as in `noCycleK_cover_hu`. This needs HT at ⨅Z ∈ [t, ⊤]
    only.
  - If h(⨅Z) = k−2, then ⨅Z = t by `eq_of_le_of_height_ge`. GapTwo's hypotheses give HT-up at t and at every triple,
    since triples lie in [t, ⊤] with h ≤ k−1. TripleGap then excludes Z.
- Specialisations:
  - t = ⊥ at k = 2 gives UpBandC1(2) (with `th_zero`, also TopBandH(2));
  - t an atom at k = 3 gives RelUpBand(3), hence MaxDepth(3);
  - t := the meet gives depth 2 at every k (ladder audit item 1).

**Placement.**

- Chain: TripleGap(k) ⟹ EdgeGap(k) ⟹ GapTwo(k) ⟹ UpBandC1(2) / RelUpBand(3) / MaxDepth-depth-2.
- TripleGap(k) ⟸ (PolygonGap, proved) ∧ FlatTriple(k). Given the glue, TripleGap ⟺ FlatTriple; see the decisive open
  step below.

**Testability class.** Finitely refutable (exclusion statement, SAT = counterexample).

**Hypothesis world.** No world clauses (`noworld`). The world without HT has models on every corpus:

- M1 or M2 is SAT on 28/40 lattices at k = 2, and on #11 and #18 at k = 3.

Not vacuous.

**Counterexample anatomy.**

- A depth-2 chordless cycle in which:
  - HT holds at t and at the triples;
  - HT fails only at non-triple edge meets or other height-(k−1) elements of [t, ⊤];
  - and, by PolygonGap, there is a free edge or a polygon-flat column of height k+1.
- The smallest known relative is s359 (n 26, H 6, w 8, length 5, k = 2): it has HT at t and fails only at the triple 5.
- Room needed: cycle length ≥ 4 at depth 2. That means k = 2 with H ≥ 6, or k = 3 on #11 / #18 (n 61–63, H 6–7,
  w 17–18).

**Mode.** Signature inversion (two heights at once). The mechanism is a loop certificate one level down: a polygon over
the polygon.

**Limit.**

- PolygonGap handles everything except polygon-flat columns and free edges, and those are exactly where the work is.
- TripleGap is equivalent to its decisive step given the glue, so the normal form localises TripleGap but does not
  prove it.
- At gap 3 the level-(k−1) polygon has base at gap 2 relative to its own level. A second descent is needed there
  (Programme D).

**Decisive open step, named: FlatTriple(k).**

- Statement: in a chordless cycle Z with meet t (h t = k−2) and HT-up at t, a free edge or a flat column of height
  k+1 above a junction row forces HT-up to fail at a triple of Z.
- Anatomy from stored models (`runs/junc_replay.txt`; replay, not evidence):
  - 23 depth-2 chordless cycles across the bank and the runs; noEdgePolygonL holds on all of them, with 0 violations.
  - In the 3 cycles with HT at t, the polygon-flat columns include cycle LINES:
    - s359: rows 8 and 10 have flat lines 19 and 18.
    - #11 M1 model: every line, with F(4, λ) = ⊥.
    - Also non-line columns appear (44 and 49 on #11).
  - In every case HT fails at the triple.
  - In s359 the middle line of the triple run maps onto the triple: F(⊥, 16) = 5, as `line_image_le_edge` predicts.
    The two flat lines belong to row 8 (junction between em = 3 and em = 2) and row 10 (end row of the triple run).
- Free edges occur: `ex370_TG_EG_M1_M1x_M2_2_closure_6_12_9_40.json` model 59 has the cycle (7, 9, 12, 11) with meet ⊥
  and em = [0, 2, 5, 0]. HT fails at t there.
- Suggested mechanism (not yet tested):
  - B flat over t with J ≤ B makes F(t,·) collapse the interval [J, B].
  - Take the hinge's minimal w (from `hingeK_gen`'s Nat.find step) restricted to B. It should produce a cell
    F(x, w) ≤ x at the edge meet x = pt r of the run ending at J.
  - When run r has length ≥ 2, x is a triple.
  - The length-1 case is the one to attack first.

### Lead report lines

TripleGap uses mutants M1 (HT at t only; calibrated relative RU1 / MCcK), M2 (HT at the edge meets only; relative
`s360_edgeonly_k2_h6`) and M3 (HT at t and at the non-triple edge meets only; relative s359). EdgeGap is the same
statement with "edge meets" in place of "triples".

```
TripleGap(3), EdgeGap(3) | closure 7 14 13 20 #11, exact (ex370 R1, 157 s) | ∃ S, base t (h t = 1), HT-up at t and at S-triples [resp. all S-edge meets]; SAT = counterexample
  room reached: n 61, H 6, w 17, cycle length ≤ 6, depth 2 | anatomy needs: depth-2 cycle, length ≥ 4
  depth-2 branch: hypothesis models (M1 ∪ M2 SAT) 1/1 | TG 0, EG 0 | mutants M1 SAT (depth-2 calibrated: (26,33,34,29,27), meet atom 4, HT@4, triple 11 fails), M2 SAT (depth-2: (28,32,34,29), meet 2) -> provisional
TripleGap(3), EdgeGap(3) | closure 7 14 10 20 #18, exact (ex370 R2, 392 s) | same
  room reached: n 63, H 7, w 18
  depth-2 branch: hypothesis models 1/1 | TG 0, EG 0 | M2 SAT depth-2 calibrated ((25,32,34,28), meet 1); M1 SAT only via depth-1 sub-cycles (meets 14, 15 of height 2) -> provisional for the HT@t clause; the triple clause is uncalibrated at depth 2 on #18
TripleGap(2), EdgeGap(2) | closure 6 12 9 40, 40 lattices, exact (ex370 R3) | same, t = ⊥
  room reached: H 4–6, w 4–12, n ≤ 38, depth-2 cycles of length 4–6
  depth-2 branch: hypothesis models 28/40 | TG 0/40, EG 0/40 | M2 SAT 10/40, all 10 depth-2 calibrated (verify_r3); M1/M1x SAT 28/40, all shallow (0/28 at depth 2) -> provisional
TripleGap(2) vs M3 | closure 6 12 9 40, exact (ex370 R5) | M3 SAT = HT-up at t and at every NON-triple edge meet
  TG 0/40 | M3 SAT 28/40, all shallow (agg_m3: 0/28 depth-2 witnesses). Depth-2 calibration of the triple clause on this corpus comes from the bank: s359 (lattice #10, n 26) has a meet-⊥ chordless 5-cycle (7,8,11,12,10) with HT@⊥ and HT at the non-triple edge meets 3, 2, 1, and only the triple 5 failing; §34.3z³⁵⁹ finds MCc on #10 and #12 -> calibrated by the bank, not by this search
bank replay (37 models, bank/s3[5-6]*.json, verify370) | TG failures 0, EG failures 0 (runs/bank_replay_candidates.txt)
```

**Pushes owed (lead).**

- H 7 at k = 2.
- The other lattices of closure 7 14 13 20 and closure 7 14 10 20 at k = 3.
- A depth-2-calibrated triple-clause mutant on #18 and on k = 2 by search. Today M3/M1 return only shallow witnesses;
  a mutant that forbids depth-1 sub-cycles would fix that.
- k = 4: no corpus with room under HU_3; owed in the frontier.
- A second encoding: the worker's, written from the statement.

## Other programmes

### Programme B: WideBot(3), the gap-3 band. Verdict: collapses onto Bridge(3)

**Candidate.** HU_2 ∧ HT-up at ⊥ over h y ≥ 3 (no flat column over ⊥ of height ≥ k) exclude cycles of height-3 rows.

**Payoff, if it held.** It would exclude the gap-3 cycles from flatness alone.

**Placement.** Bridge(3) ⟹ WideBot(3), because no flat column of height k ⟹ no bridge. It is therefore below a rung
with two encodings.

```
WideBot(3) [WB3] | #11, exact (R1) | ∃ cycle with HU_2 and HT-up at ⊥ over h y ≥ 3; SAT = counterexample
  hypothesis models: cycles under HU_2 exist (WB4 SAT) | WB3 0 | WB4 (band ≥ 4) SAT: HU_2 true, meet-⊥ 6-cycle, bridge 25 below landings 41, 42, 47 -> provisional, but implied by Bridge(3)
WideBot(3) [WB3] | #18, exact (R2) | same
  WB3 0 | WB4 0 -> silent
bank: WB4 refuted by s360_lmcc_k3_h6 (HU true, ⊥ band ≥ 4 true, cycle); no HU_2 bank cycle model has ⊥ band ≥ 3
```

The finding worth keeping: the band at ⊥ fails exactly at height k, which is where the bridges sit. This is the
flat-column face of CycleBridge(3).

### Programme C: AbsGapTwo(2), GapTwo without the exit structure. Status: provisional

**Candidate.**

- Setting: k = 2, a chordless cycle c_0 … c_{m−1} with meet ⊥, lines λ_i = c_i ⊔ c_{i+1}, F monotone in both
  arguments.
- Assumptions:
  - every λ_i is closed for F(x,·) for every x ≤ c_i;
  - F(c_i, λ_i) ≤ λ_i;
  - HU_1 holds (HT-up at ⊥ and every atom, high columns).
- Conclusion: False. No first-landing condition is used.

**Payoff.** At gap 3, the level-(k−1) polygon's lines are the junction rows J = λ ⊓ λ′. Each is closed for F(x,·) for
x ≤ the adjacent edge meet, but none is a first landing. So a GapTwo for abstract closed lines is the statement that
the second descent step (Programme D) needs.

**Placement.** AbsGapTwo(2) ⟹ UpBandC1(2), since first landings are closed (`land_capture_row`) and prefixed.

```
AbsGapTwo(2) [AbsHU] | closure 6 12 9 40 and tall 8 4 1 24: all 11 open configurations (c6 #10 ×1, #12 ×4; t8 #22 ×6), exact (hu370 R4) | ∃ F with closed, prefixed lines and HU_1; SAT = counterexample
  room reached: chordless, length 5–6, meet ⊥ | anatomy: an s359-shaped configuration
  hypothesis models: AbsMCc2 (HT at the meet only) SAT 11/11 | AbsHU 0/11 | mutant AbsMCc2 SAT 11/11 (abs2 relative, MCcK) ; HU3 (= verdict362 HU, first landing) 0/11 consistency -> provisional
```

**Pushes owed.** The remaining 28 of hu.py's 39 configurations (all on closure 7 14 10 20) at k = 2; k = 3 configurations;
a second encoding.

### Programme D: gap descent for BotCycleH(3). Status: needs direct proof (bank replay only, no run spent)

**Candidates.**

- **EdgeFull(3).** Under HU_2, every chordless meet-⊥ cycle of height-3 rows has all edge meets of height 2.
  - Bank and stored replay: 11/11 HU_2 meet-⊥ cycles (`runs/bridge_replay.txt`). This is replay, not evidence.
- Given EdgeFull, the gap-3 cycle's level-2 polygon is nondegenerate, with no free edge relative to the level-2 base
  ⊥ … height 1. Its lines (junction rows) are closed for F(x,·), x ≤ the adjacent edge meets.
- **Descent.** AbsGapTwo at level 2 (Programme C's statement one level up) would exclude that polygon. It uses HT-up at
  ⊥ and atoms over columns of height ≥ k+1 = 4, one lower than HU_2's band.
  - The surviving obstruction is flat columns over ⊥ or an atom, of height 4, above a junction row.
  - At ⊥ those are R_1 elements of height ≥ k (`flat_bot_mem_one`), which is TH_1's domain.

**Anatomy, by replay.** In all 11 HU_2 meet-⊥ cycles:

- the TH_1 failure includes a height-3 bridge below a landing of a cycle row, consistent with CycleBridge(3);
- the bridge is never a cycle row and never above a junction row;
- in s366_hubk the TH_1 witnesses are only height-3 bridges, with no height-4 top-out flat.

So TH_1 does not kill the height-4 flats directly. The route must convert "a height-4 flat above a junction" into "a
height-3 bridge below a landing". That conversion is the decisive open step, unprobed.

**Testability.** EdgeFull(3) is finitely refutable, and its one-run probe is owed. The conversion step needs direct
proof.

## Probe scripts (encodings in words)

- **`probes/ex370.py`** (generated by `probes/patch370.py` from `direct369/ex49.py`; anchors asserted unique).
  - Usage: `cd probes && PYTHONPATH=..:/home/user/mordor/experiments/separation python3 ex370.py K COLS CORPUS… noworld`.
  - Header: `WORLD FLAGS PARSED [] noworld`. Every column's SAT meaning is printed in the header.
  - Variables: S ⊆ nodes, each member with an exit-up successor in S; base t one-hot over height k−2 with every
    member of S above t.
  - Columns:
    - TG: HT-up (high band) at t and at every S-triple.
    - EG: at t and every S-edge meet.
    - M1: t only.
    - M1x: M1 and no upper cover of t below all of S.
    - M2: edge meets only.
    - M3: t and the non-triple S-edge meets. Triple-ness is a defined variable with both directions.
    - WB3/WB4: HU_{k−1} and HT-up at ⊥ over h y ≥ 3 / ≥ 4, with no base.
  - Every SAT model is replayed by brute force inside the tester and stored in `runs/ex370_*.json`.
- **`probes/hu370.py`** (from verdict362/hu.py): per open configuration, AbsMCc2 / AbsHU / HU3 as stated in its header.
  Every SAT model is replayed.
- **`probes/bf370.py`**: independent brute force from the statements. It builds its own lattice from sets and computes
  descents, λ, nodes, edges, the core, stages R_j, a, b and chordless directed cycles.
- **Checkers built on bf370** (none imports tester code):
  - `verify370.py`: chordless-form evaluation of TG, EG, M1 and M2 per gap-2 base, plus HU and the ⊥ bands.
  - `agg_m3.py`: depth calibration of M3 models.
  - `junc370.py`: noEdgePolygonL consistency, free edges, polygon-flat columns.
  - `bridge370.py`: bridges and TH_1 witnesses relative to cycle rows, junctions and landings.
- **Runs.** R1 `runs/r1_k3_p11.txt`, R2 `runs/r2_k3_p18.txt`, R3 `runs/r3_k2_c6_40.txt`, R4 `runs/r4_hu370_c6_t8.txt`,
  R5 `runs/r5_k2_c6_40_M3.txt`. Checks: `runs/verify_r1.txt`, `verify_r2.txt`, `verify_r3.txt`, `verify_r5.txt`.
  - Five exact runs were used out of the budget of five; R1–R3 and R5 carry the lead.
  - Not counted as runs, and not evidence: smoke tests on single bank lattices (`runs/smoke/`) and replays of stored
    or bank models (`runs/bank_replay_*.txt`, `junc_replay.txt`, `bridge_replay.txt`).
- **`cex/`** is empty: no candidate was refuted. Every SAT model belongs to a mutant column and stays in `runs/`.

## Already failed (do not repeat)

- **WideBase(t)** (HT at t alone, band ≥ h t+3): bank `s353_polygon_tight1_k2`, `s364_topstage_k3_h6`. The cycle's
  meet lies above t; depth-1 sub-cycles and triangles need HT at height h t+1.
- **WideBot(3)**: collapses onto Bridge(3). WB4 is refuted (R1 #11; bank `s360_lmcc_k3_h6`).
- **HT at one element at one height.**
  - M1 = RU1 / MCcK (`s369_ru1_mutant_k3_h6`, `s359_mcc_k2_h6`).
  - M2 = edge meets only (`s360_edgeonly_k2_h6`; R1–R3).
  - M3 = non-triple edge meets (s359 at depth 2).
- **From the frontier's list:**
  - UpBandC1(3) (`s362_upband_k3_h6`/`_h7`);
  - LMCcK at k = 3 (`s360_lmcc_k3_h6`);
  - EdgeMCc without the depth bound (`s360_edgemcc_k3_h7`);
  - HTPoly and CycCover HT-only at k = 3;
  - AbsMCc single-map;
  - HT_3, HT_4 and AH_3 alone (§34.3z³⁶¹).
- **Pointwise meet φ_C of the row maps** (anatomy, not a route on file): it does not remove flatness in s359.

## Hard constraints

- **Sharpness boundary.** UpBand holds at gap 2 (UpBandC1(2), RelUpBand(3)) and fails at gap 3 (UpBandC1(3)).
  HU_{k−1} alone admits meet-⊥ cycles at k = 3. Any gap-3 argument must use TH_1 or a bridge, i.e. stage information.
- **Design rules.**
  - HT must be read locally (§34.3z³⁵⁷).
  - Cycle lines are flat or map into their edge meet (`line_image_le_edge`).
  - The hinge uses HT only above a line (`noClosedCycleK_upL`).
- **Corpora.** k = 3 room exists only on #11 and #18. There is no k = 4 room.
- Never report samples. Keep the checkout frozen while briefers run.

## Formalization order

1. **Glue lemma** `noGapTwoPolygon` (cycle form). From a chordless directed cycle given as `Fin m → α` with meet t,
   h t = k−2, no free edge, build `noRunPolygon`'s runs (pt, J, nx, pv) as in the payoff proof. The only combinatorics
   is run extraction on `Fin m` with R ≥ 2.
2. **PolygonGap(k)** as a theorem: chordless directed cycle + meet t + no free edge + HT-up at t above junction rows
   ⟹ False.
3. **GapTwo ⟸ TripleGap.** The h(⨅Z) = k−1 case via `noClosedCycleK_up` at s = ⨅Z; the ⨅Z = t case via TripleGap.
   Then GapTwo ⟹ UpBandC1(2) (t = ⊥) and ⟹ RelUpBand(3) (t an atom); then the depth-2 rung of audit item 1.
4. **Smallest new theorem to try: FlatTriple, run of length 1.** A flat height-(k+1) column above a junction row
   between two length-1 runs contradicts HT-up at t and at the two adjacent edge meets. This is EdgeGap's local case;
   start from `hingeK_gen`'s minimal w.
5. **Programme D.** Prove EdgeFull(3) by hand, or refute it by one exact run on #11 / #18.

No sorry, no new axioms, no native_decide/bv_decide.

## Expected report (one verdict per programme)

- **Lead (TripleGap / EdgeGap / PolygonGap).**
  - PolygonGap: `normal form` (Lean, modulo the glue in step 1).
  - TripleGap and EdgeGap: `provisional` (R1–R3, R5) until the pushes are done; then `new conjecture` or `refuted`.
  - If FlatTriple is proved: `proves` GapTwo, hence UpBandC1(2) and RelUpBand(3).
- **Programme B (WideBot(3)).** `collapses onto Bridge(3)`.
- **Programme C (AbsGapTwo(2)).** `provisional` (11/11 with power); pushes owed.
- **Programme D (gap descent / EdgeFull(3)).** `untested` here (bank replay 11/11 only); expect `needs direct proof`
  or one decisive run.

## Frontier corrections

1. **LevelTransfer is not needed for depth 2** (frontier ladder line 292 and the open-rungs line 299).
   GapTwo / RelUpBand are stated in F's own heights and give depth 2 at any k directly. UpBandC1^ρ(2) is required only
   to derive the result from the t = ⊥ instance.
2. **EdgeMCcK is the full-HT form** (EdgeCycle.lean:42–45). The frontier does not say so. Its HU-form at depth 2
   (EdgeGap) is a separate, stronger rung placed above GapTwo. Add **TripleGap ⟹ EdgeGap ⟹ GapTwo**.
3. **WideBase(t) is refuted** (bank `s353_polygon_tight1_k2`, `s364_topstage_k3_h6`). Its meet-exact, free-edge-free
   form **PolygonGap** is proved modulo the glue (`noRunPolygon`, `noEdgePolygonL`). Add both to the ladder.
4. **Flatness at ⊥ is b⁻¹(⊥) ⊆ R_1** (`flat_bot_iff_b`, `flat_bot_mem_one`). "Lines flat over ⊥" in s362 therefore
   means lines lying in R_1.
5. **`noClosedCycleK_up` uses HT only above a line.** The frontier describes its HT as "at columns above s". The
   narrower form is `noClosedCycleK_upL`.
6. **Bridge(3) ⟹ WideBot(3)** (trivial). The gap-3 band at ⊥ fails exactly at height k (WB4 SAT on #11; bank
   `s360_lmcc_k3_h6` has HU_2 and ⊥ band ≥ 4 with a cycle). This belongs in the vacuity / boundary notes.
7. **Observation, replay only.** In all 11 HU_2 meet-⊥ cycles on the bank and in the runs, every edge meet has height
   k−1, and a bridge lies below a landing (never a row, never above a junction). Unverified; EdgeFull(3) is owed one
   exact run.
8. **The commission text** says GapTwo at t = ⊥ needs "39 open configurations" on closure 6 12 9 40. At source,
   §34.3z³⁵⁹ (round log line 23774) counts 5 open single-map configurations on closure 6 12 9 40 and 6 on tall
   8 4 1 24. The "39/39" of §34.3z³⁶² (hu.py) counts across c6, t8 and c7 (verdict362/hu.py `CORP`), and hu370 found 5 + 6 on c6 + t8. So 28 of the 39 are on closure 7 14 10 20.
9. The rung names TopBandW/TopBandH/UpBandC1/RelUpBand/MaxDepth/CycleBridge/BotCycleH are paper names with no Lean
   `def` at the pin (grep). The frontier is consistent with that, but a reader may assume they are definitions.
