# Brief run 47 (brief373): pointer propagation around the cycle

## Repository and pin

kaol/mordor at **23bd4cc** (`git -C /home/user/mordor log --oneline -1`: `23bd4cc §34.3z³⁷²: LineGap at k = 3 in the
second encoding (tg3 LB5 unsat on #11)`). Nothing outside `experiments/amalgamation/brief373/` was modified.

Read: `docs/frontier.md`. Re-read at source: `docs/rounds/26-v3.7.md` §34.3z³⁷⁰–³⁷²; `lean/Mordor/TightCycle.lean`
(`hingeK_gen`, `hingeK`, `noClosedCycleK`), `EdgePolygon.lean` (`noClosedCycleK_upL`, `noClosedCycleK_upI`,
`noRunPolygon`, `flat_of_not_ht_band`), `TripleCell.lean` (`tripleCell`), `MeetCycle.lean` (`closed_inf`,
`closed_point`, `lineStep`, `lineStep_point`, `tallCap`), `EdgeCycle.lean` (`image_le_of_closed`,
`line_image_le_edge`), `TightPoly.lean` (`land_capture_row`, `meet_lines`), `ExitUp.lean` (`line_eq_sup`),
`StageHinge.lean` (`noClosedCycleK_up`); `experiments/amalgamation/direct372/{ej3,tg3,verify372,psi372}.py`,
`runs.txt`; bank files `s370_*`, `s371_*`, `s372_*`.

## Mission

Stop naming one witness: run the hinge at **every** cycle line in both orientations at once, propagate the
order relation it produces (domination `z ≤ F t T ⊔ z'`) around the cycle, close at **any** `F t`-closed element
rather than at the meet, and locate the obstruction in a count over the whole cycle: extra **peaks** must be paid
for by triple **sinks**.

## Failure signature (recomputed from frontier §4)

Every refuted route names one object in advance and argues from HT (or a cell) at it: one lower row `s` (MeetCycle,
MCc, LMCc), one element (⊥, the meet, an edge meet, a bridge, a(⊥)), one height band (UpBandC1, HT_j), one column
set (JoinGap, SingleJoin, LineGap2), one witness at a triple (AllFlat, PenultTriple, EndJoin, StartJoin, EitherJoin).
The frontier's own statement of the open step after §34.3z³⁷² has the same shape: "turn the ψ into **a row** below
`F t T ⊔ t`", i.e. one row, and the closing always at `c = s` (the meet). Inversion used here: (i) all hinge outputs
at once, (ii) an invariant that propagates (domination by `φ T`), (iii) closing at a closed element chosen after the
fact, (iv) a certificate that is a count over the cycle (peaks vs sinks), not a named member.

## Frontier

**Setting.** Level `k ≥ 2`, `NoChain α (H+1)`, `F` monotone in both arguments. Exit-up rows: height-`k` `q < λ_q`,
`λ_q` the first element of height `≤ k+1` on `(F q)^i ⊤`. Edge `c → e` iff `e ≠ c`, `e ≤ λ_c`, `λ_e ≠ λ_c`. `Z =
(z_0..z_{m−1})` a chordless (induced) simple cycle, `t = ⨅Z`, `h t = k−2` (depth 2). Lines `λ_i = λ(z_i)` (height
`k+1`, `λ_i = z_i ⊔ z_{i+1}` by `line_eq_sup`), `z_{i+1} = λ_i ⊓ λ_{i+1}` (`meet_lines`), edge meets `em_i = z_i ⊓
z_{i+1}`; a triple is `em_i = em_{i+1}` (middle row `z_{i+1}`). `φ = F t`. Closed: `A ≤ φ A ⊔ c → A ≤ c`. Every line
(`land_capture_row`), row (`closed_point`) and edge meet (`closed_inf`) is closed; `φ λ_i ≤ λ_i` (`rowIter_succ_le`
via the row `z_i ≥ t`) and `φ λ_i ≤ em_i` (`line_image_le_edge`). All checked at source.

**LH (LineGap's hypothesis).** No high `y` (`h y ≥ k+2`) above some cycle line with `F(t, y) ≤ t`. This is `hne` of
`hingeK_gen` at `s = t` for every line used as `L₀`.

**Objects of this brief.** `T` = least `φ`-prefixed element above all lines; `D = φ T ⊔ t`. `U_i` = least
`φ`-prefixed above `λ_i, λ_{i+1}`. `Ω⁺_i = {w : λ_i ≤ w ≤ U_i, h w ≥ k+2, φ w ≤ λ_i}`, `Ω⁻_i` the same with
`U_{i−1}`. Hinge points `ψ = φ w ⊔ t`. "`z` is dominated by `z'`": `z ≤ φ T ⊔ z'`.
- A **D-row**: `z_j ≤ D`.
- **Pointer**: a non-D row `z_j` points back (to `z_{j−1}`) if its hinge point is not `em_{j−1}`, forward if it is
  not `em_j`; a pointer is a domination (theorem below).
- **PEAK** at line `λ_l`: `z_l`, `z_{l+1}` non-D and no `w ∈ Ω⁻_l ∪ Ω⁺_l` has `φ w ≤ em_l` (mutual pointers across
  `λ_l`).
- **SINK** at row `z_j`: non-D, `em_{j−1} = em_j =: x` (triple) and some `w ∈ Ω⁻_j` has `φ w ≤ x` (its hinge point is
  the triple point: no pointer).
- **VALLEY** at `em_j`: `z_j, z_{j+1}` non-D, `em_j` not a triple point, and `em_j` is the hinge point of both rows.

**Established results used** (all [P] at the pin): `hingeK_gen`, `noClosedCycleK_upL`, `noClosedCycleK_upI`,
`noRunPolygon`, `flat_of_not_ht_band`, `tripleCell`, `closed_inf`, `closed_point`, `lineStep_point`, `tallCap`,
`line_image_le_edge`, `image_le_of_closed`, `land_capture_row`, `meet_lines`, `line_eq_sup`.

**Exact open targets.** TripleGap(k) = TripleExists(k) ∧ TripleFail(k); TripleExists ⟸ **LineGap(k)**: LH excludes
triple-free chordless depth-2 cycles (two encodings with power at k = 2 (#12) and k = 3 (#11), frontier §2b).

## Ladder audit

1. **LineGap is `noClosedCycleK_upL` lifted to depth 2.** Same hypothesis (HT at `s` only at high columns above a
   line), same closed lines; the only difference is `h s = k−2`. The depth-1 proof uses `hingeK` (`ψ = b` because
   `h s = k−1`); at depth 2 `hingeK_gen` gives only `ψ ∈ (t, b]`, possibly of height `k−1`. Placement TripleExists ⟸
   LineGap re-derived: columns above a line are `≥ t`. Correct as filed.
2. **The open step as filed is stronger than needed.** Frontier §8 asks for a row below `D`. The closing step of
   `noClosedCycleK_upI` works at any closed `c ≤ T`: `closing_at` (proved here, Lean) — if every line is below
   `φ T ⊔ c` then `T ≤ c`. So a closed `c` dominating all rows suffices (for instance a row `z_l`). In the 10 LH bank
   cycles no row is below `D`, yet the pointer argument below goes through; exact SAT models at length 6 do contain
   D-rows. The target moves from "some row ≤ D" to "at most one peak".
3. **New proved rung (paper; every lattice step in Lean, the cycle assembly owed): PointerForm(k).** In a triple-free
   chordless depth-2 cycle under LH: (a) every non-D row has exactly one hinge point, of height `k−1`, and a pointer
   (`le_of_two_points`, `row_pointer`); (b) for every closed `c` with `t ≤ c ≤ T` lying below some line, some PEAK has
   both rows undominated by `c` (`pointer_closing`, `cycle_pointer`, `all_dom_fwd`, `closing_at`); hence (c) a PEAK
   exists (`c = t`) and a second one exists (`c = z_l` for the first peak `λ_l`): **at least two peaks**; (d) every
   PEAK line is **flat** over `t` (`edge_le_of_nonflat` + `le_of_two_points`: a non-flat line puts `em_l` below `D`,
   and `em_l` with the row's hinge point would put the row below `D`), and carries a **third point** `p = ψ(z_l) ⊔
   ψ(z_{l+1})` of height `k` (else `λ_l ≤ D`). Consequences: LineGap holds for every cycle with at most one peak;
   LineGap(k) ⟺ "no triple-free LH cycle has two peaks" (normal form). Placement: normal form of LineGap, strictly
   locating the obstruction (≥ 2 flat peak lines, so `m ≥ 4`).
4. **Peaks are PolygonGap's obstruction.** A peak line is flat, height `k+1`, above a junction row (in a triple-free
   cycle every row is a junction row), i.e. exactly the column `flat_of_not_ht_band` produces. So in any
   TripleExists/LineGap counterexample the hypothesis of `noRunPolygon` fails at the peak lines; FlatTriple's
   "polygon-flat column" disjunct is the live one in the triple-free case. No misplacement, a link the ladder lacked.
5. **TripleGap ⟸ PeakSink ∧ SomeSinkWitness** (paper, below). New conditional route covering TripleExists and
   TripleFail at once; the stronger SinkWitness is refuted (run 3).
6. Re-derived and correct as filed: TripleGap ⟺ TripleExists ∧ TripleFail; GapTwo ⟸ EdgeGap ⟸ TripleGap (a minimal
   successor-closed set is an induced simple cycle: a chord gives a proper successor-closed subset; its meet is `t`
   or of height `k−1`, the latter excluded by `noClosedCycleK_upL`); `tripleCell` (`F x λ_b ≤ b ⊓ c = x`) is a lemma,
   not a rung, and is not used by PointerForm.
7. **LineGap(3) on closure 7 14 10 20 #18**, owed and not in the frontier's owed list: run 5 (order encoding, ej373
   = ej3 columns TB/TY unchanged): TB4, TB5 unsat, TY4, TY5 SAT. One encoding.

## Reuse

`hingeK_gen` (TightCycle.lean); `noClosedCycleK_upI`, `noClosedCycleK_upL`, `noRunPolygon`, `flat_of_not_ht_band`
(EdgePolygon.lean); `closed_inf`, `closed_point`, `lineStep_point`, `tallCap` (MeetCycle.lean);
`line_image_le_edge`, `image_le_of_closed` (EdgeCycle.lean); `land_capture_row`, `meet_lines` (TightPoly.lean);
`line_eq_sup` (ExitUp.lean); `rowIter_succ_le`, `eq_of_le_of_height_ge` (LateParent.lean); `height_strictMono`
(GapPotential.lean); `tripleCell` (TripleCell.lean).

New, in `brief373/Pointer373.lean` (compiles with `import Mordor` + `Mathlib.Data.ZMod.Basic`; no sorry; axioms
propext, Classical.choice, Quot.sound): `closing_at`, `dom_trans`, `le_of_two_points`, `edge_le_of_nonflat`,
`arrow_of_psi`, `row_pointer`, `hingeK_gen_w`, `cycle_pointer`, `all_dom_fwd`, `pointer_closing`.

## Lead programme: PeakSink(k)

**Candidate lemma (conjectural).** For every complete lattice with `NoChain α (H+1)`, every `F`, every `k ≥ 2` and
every chordless simple cycle `Z` of height-`k` exit-up rows with `h(⨅Z) = k−2` (triples allowed) under LH:
`#PEAK(Z) ≤ #SINK(Z) + 1`.

**The theorem it builds on (PointerForm, proof).**
1. *Hinge points.* For each `i`, `hingeK_gen_w` at `s = t` with `(L₀, L₁) = (λ_i, λ_{i+1})`, `b = z_{i+1}` gives
   `w ∈ Ω⁺_i` (`w ≤ U_i ≤ T`) with `ψ ∈ (t, z_{i+1}]`; with `(λ_{i+1}, λ_i)` it gives `w' ∈ Ω⁻_{i+1}`, `ψ' ∈ (t,
   z_{i+1}]`. Both `≤ D` (`φ w ≤ φ T`). Every `w ∈ Ω` works, not only the minimal one (the minimality in
   `hingeK_gen` only produces `φ w ≤ L₀`).
2. *Row dichotomy* (`row_pointer`). If `ψ ≠ ψ'` or one has height `k`, `z_{i+1} ≤ D` (`le_of_two_points`). Otherwise
   one point `ψ` of height `k−1`. If `ψ ≠ em_i` then `ψ ≰ z_i` (a height-`(k−1)` point below `z_i ⊓ z_{i+1}` is
   `em_i`), and `arrow_of_psi` gives `λ_i ≤ φ T ⊔ z_i`, so `z_{i+1}` is dominated by `z_i`; symmetrically forward.
   With no triple at `z_{i+1}`, `ψ` differs from one of `em_i ≠ em_{i+1}`: every non-D row has a pointer.
3. *Propagation* (`pointer_closing`). Fix a closed `c` with `t ≤ c ≤ T`, `c` below some line. Rows not dominated by
   `c` are non-D; a pointer from such a row leads to another such row (`dom_trans`). On `ZMod m` a nonempty
   pointer-closed set with no mutual pair is the whole cycle with one direction (`cycle_pointer`); one direction
   makes every row dominated by `z_0` (`all_dom_fwd`), and `closing_at` with `c = z_0` gives `T ≤ z_0 < λ_0`. If the
   set is empty, `closing_at` gives `T ≤ c`, impossible for `c` below a line. So a PEAK lies outside `c`'s
   domination.
4. *Two peaks, flat.* `c = t`: a peak `λ_l`. `c = z_l`: a second peak. A non-flat peak line puts `em_l ≤ D`
   (`edge_le_of_nonflat`), and with `ψ(z_l) ≠ em_l` below `D`, `z_l ≤ D` (`le_of_two_points`): contradiction.

**Conditional payoff.** *PeakSink ⟹ LineGap.* A triple-free cycle has no SINK, so PeakSink allows at most one peak;
PointerForm gives two. *PeakSink ∧ SomeSinkWitness ⟹ TripleGap* (SomeSinkWitness: an LH cycle with a SINK has a SINK
at whose triple point HT-up fails). Under TripleGap's hypothesis (HT-up at `t`, hence LH, and HT-up at every triple
point) SomeSinkWitness leaves no SINK. A triple-middle row that is no SINK has hinge point `≠ x` and so both pointers.
Every non-D row has a pointer, PeakSink allows `≤ 1` peak, and step 3 with `c = z_l` (or `c = t`) closes.

**Placement.** PeakSink ⟹ LineGap ⟹ TripleExists. On triple-free cycles PeakSink ⟺ LineGap (PointerForm), so its
content beyond LineGap is the triple world: each extra peak is paid by a sink. Not implied by any rung on file.

**Testability.** Finitely refutable. **Hypothesis world.** LH chordless depth-2 cycles with triples allowed: models
exist (column HY SAT at k = 2, lengths 5–6, and k = 3, length 5, on #11 and #18). The triple-free branch is vacuous
wherever LineGap holds (TB unsat): there PeakSink is LineGap restated, and only the triple branch is evidence.

**Counterexample anatomy and room.** `#PEAK ≥ #SINK + 2`. Peaks are flat lines with two non-D rows and a third
point; between peaks lie troughs (valleys or sinks) or D-rows. (i) Triple-free: `m ≥ 4`. (ii) With D-rows and no
sink (triples whose middle row is a D-row or has hinge point `≠ x`): one arc with two peaks and a valley, `m ≥ 5`, or
two arcs, `m ≥ 6`. These fit the corpora's lengths, and D-rows occur in exact models at length 6. (iii) With `s`
sinks and no D-row: `#valleys ≥ 2`, `m ≥ 3s + 4`, so `m ≥ 7` for one sink, **beyond the room probed** (lengths 4–6).
Room vector reached: k = 2 (n ≤ 55, H 5–7, width ≤ 16, lengths 4–6) and k = 3 (#11 n = 61 width 17, #18 n = 63 width
18; length 5 only, since lengths 4 and 6 have no hypothesis model on #11); constant "+1": cycles with up to two sinks
seen.

**Mode.** Signature inversion (all outputs, propagated invariant, closing after the fact, count certificate) plus a
ladder audit. **Limit.** It does not say why a second peak needs a sink. The pointer form is pure order bookkeeping
around the hinge; the decisive input must come from HT above the flat peak lines at heights `≥ k+2`. Two
facts were derived and not used: at a peak, `w⁺ ⊓ w⁻ = λ_l` for `w⁺ ∈ Ω⁺_l`, `w⁻ ∈ Ω⁻_l` (else a flat high column
above `λ_l`); and `λ_l ≤ φ T ⊔ em_l` (via the third point). **Decisive open step.** **TwoPeak**: two PEAK lines `λ_l
≠ λ_j` (flat, each with its third point) in a cycle whose rows all carry pointers force a closed `c`, `t ≤ c ≤ T`,
below a line, dominating the rows of both, or force a SINK. Anatomy (samples: 10 bank cycles plus every exact
replay line printed in runs 2–5): all peaks of a cycle share **one** third point `p`, `p` lies on two cycle lines
(so `p = λ_l ⊓ λ_j` is closed, `closed_point`), and `D = φ T ⊔ t = p` in every model where `D` was printed. A first
target: `c = p`.

## Other programmes

**B. SinkWitness(k) — refuted; replaced by SomeSinkWitness(k).** SinkWitness: under LH, every SINK has HT-up
failing at its triple point. Payoff (with PeakSink): TripleGap. Exact: unsat at lengths 4–5 everywhere (k = 2, 3),
mutant ValleyWitness (HT-up fails at every valley) SAT. **Refuted at length 6** on closure 7 14 10 20 #0 and #11
(`cex/s373_sinkwitness_k2_c7_0.json`, `_11.json`): two sinks; HT-up holds at one triple point (6, resp. 5) and fails
at the other (1: columns 39, 43; 2: columns 43, 45), so TripleGap is untouched. The weakening **SomeSinkWitness** (some
SINK fails HT-up) keeps the payoff PeakSink ∧ SomeSinkWitness ⟹ TripleGap. It is implied by SinkWitness wherever
the latter held (lengths 4–5) and holds on both length-6 models (samples). Exact run owed: column "all SINKs have
HT-up, at least one SINK". Mode: signature inversion on the TripleFail side (where the HT failure must sit, not which
column fails). Decisive open step: from a SINK `z_{i+1} ≰ D` with hinge point `x`, use the hinge at `s = x` (rows
`z_i, z_{i+1}, z_{i+2} ≥ x`, `h x = k−1`, lines `λ_i, λ_{i+1}` are `F x`-closed by `land_capture_row`, `F t ≤ F x`)
to derive a high flat column over some sink.

**C. PeakDominator(k) — unprobed (budget spent), needs direct proof.** Under LH, every chordless depth-2 cycle has a
closed `c`, `t ≤ c ≤ T`, below some line, with every row of every PEAK dominated by `c` (`z ≤ φ T ⊔ c`).
Payoff (Lean-complete apart from the assembly): on triple-free cycles `pointer_closing` gives `T ≤ c`, contradiction,
so PeakDominator ⟹ LineGap; it is the hypothesis of `pointer_closing` with the peak clause discharged. In the triple
world it is consistent with the bank only if sinks absorb the pointers, and it has not been evaluated. Candidates for
`c`: the common third point `p` (closed in the samples), a peak row `z_l`, an edge meet `em_l`. Bank replay first (it
costs nothing): `probes/pointer373.py` already computes T, D, the pointers and the peaks, so only the test of `c`
over the closed elements needs adding. Mode: inversion (closing chosen after the fact). Limit: the existential over
`c` is one quantifier more than PeakSink.

## Probe scripts

All in `brief373/probes/`. Report format:
`candidate | corpus (exact | samples only) | quantifier, SAT meaning` /
`branch: hypothesis models | candidate failures | mutant failures -> holds with power | silent | refuted`.

- **`pointer373.py`** (brute force, written from the statements; also the replay inside `ej373.py`). Enumerates
  chordless cycles (length ≤ 7) of exit-up rows, keeps depth 2, checks LH, computes `T`, `D`, `U_i`, all of `Ω±_i`,
  the hinge-point sets, asserts the paper claims (hinge points in `(t, z] ∩ ↓D`; non-D rows have one hinge point of
  height `k−1`; each pointer is a domination), and prints D-rows, hinge points, pointers, peaks with their third
  points, sinks, valleys, HT-up status at every edge meet, and PK/PX/ED/SW/NF.
- **`ej373.py`** (order lineage = `direct372/ej3.py` + columns; noworld; selector `only`). Columns over a chordless
  depth-2 m-cycle with LH, triples allowed: `HYm` (hypothesis), `PSm` (SAT = `#PEAK ≥ #SINK+2`, refutes PeakSink),
  `PMm` (SAT = `#PEAK ≥ #SINK+1`, the calibrated mutant "PEAK ≤ SINK", whose nearest refuted relative is banked in
  s370/s371), `SWm` (SAT = a SINK with HT-up at its triple point, refutes SinkWitness), `SVm` (SAT = a VALLEY with
  HT-up, mutant). Encoding: `T`, `U_i` one-hot as least `φ`-prefixed upper bounds (prefixedness through the order
  variables `P(t*, y, u)` of the selected meet `t*`), `D` by value, `Ω` by element, PEAK/SINK as defined, the count
  by a sequential counter. Every SAT model is replayed by `pointer373.analyse` (assertions on the column's property).
  The original ej3 columns are unchanged and still accepted (TB/TY used in run 5).
- **`verify373.py`** (second brute force, no shared code: least prefixed points by Kleene iteration from the join of
  the generators). Re-checks every file in `cex/`.

Runs (5 of 5 used; outputs in `brief373/runs/`):

```
Run 1  bank replay (samples only): pointer373.py on bank s370_m3_* (5), s371_* (5), s372_* (3)  -> run1_bank_replay.txt
  10 LH cycles (all s370, s371), 4 non-LH (s372). All paper assertions pass; NF (peak or sink exists) 10/10.
  Every LH cycle: exactly 2 peaks, 1-2 sinks, 0-1 valleys, 0 D-rows; the 2 peaks share one third point p (height k);
  λ_l ≤ φT ⊔ em_l at every peak.
  NoPeak (PK) false 10/10; PX (some w hits em_l at every line) false 10/10; EdgeD (every non-free em ≤ D) false 10/10;
  PeakSink true 10/10; SinkWitness true 10/10.

PeakSink | closure 6 12 9 40 #10,#12, k=2 (exact; run 2) | ∃ LH depth-2 chordless m-cycle with #PEAK ≥ #SINK+2; SAT = counterexample
  m=4: HY 0/2 | PS 0 | PM 0 -> silent (no hypothesis model)
  m=5: HY 2/2 | PS 0 | PM 2/2 -> holds with power
  m=6: HY 1/2 | PS 0 | PM 0/1 -> silent (mutant holds)
PeakSink | closure 7 14 10 20 #0,#1,#2,#5,#10,#11,#17, k=2 (exact; run 3) | same
  (#8: stopped by hand after ~47 CPU-min with no instance output -> silent, returned; run3_k2_c7_g0.txt)
  m=4: HY 0/7 -> silent
  m=5: HY 5/7 (#0 #1 #2 #10 #11) | PS 0 | PM 5/5 -> holds with power
  m=6: HY 4/7 (#0 #2 #11 #17) | PS 0 | PM 3/4 (#0 #11 #17) -> holds with power
PeakSink | closure 7 14 13 20 #11, k=3 (exact; run 4) | same
  m=4, m=6: HY 0 -> silent;  m=5: HY 1 | PS 0 | PM 1 -> holds with power
PeakSink | closure 7 14 10 20 #18, k=3 (exact; run 5) | same
  m=5: HY 1 | PS 0 | PM 1 -> holds with power

SinkWitness | same corpora (exact; runs 2-5) | ∃ LH cycle with a SINK whose triple point has HT-up; SAT = counterexample
  m=5 (k=2 c40, k=2 c7, k=3 #11, #18): HY 9 | SW 0 | SV (mutant) 9/9 -> holds with power at m=5
  m=6 k=2 c7: HY 4 | SW 2 (#0, #11) -> REFUTED (cex/s373_sinkwitness_k2_c7_0.json, _11.json)
  m=6 k=2 c40: HY 1 | SW 0 | SV 1 -> holds with power there

LineGap (ej3 TB, unchanged) | closure 7 14 10 20 #18, k=3 (exact; run 5) | ∃ triple-free LH cycle; SAT = counterexample
  m=4: TB unsat | TY (mutant: no HT) SAT;  m=5: TB unsat | TY SAT -> holds with power (one encoding)
```

Status: **PeakSink provisional** (one encoding; holds with power at k = 2 lengths 5–6 and k = 3 length 5). SinkWitness
**refuted**. PeakDominator **untested**. All five refuting/mutant models in `cex/` were re-checked by `verify373.py`.

**Pushes owed** (PeakSink): length 7 (branch (iii), one sink plus three peaks, needs `m ≥ 7`); a second encoding (cc/tg
lineage, from the definitions above, not from ej373); k = 3 length 6 on #18; k = 4 (no corpus with room on file); the
c7 #8 lattice (run 3 stalled there with no instance output before encoding finished; a lattice-size or encoding
blow-up in ej373's pointer columns, not diagnosed).

## Already failed (do not repeat)

Frontier §4 in full, plus this brief's results:
- **NoPeak** (no PEAK in any LH cycle): refuted by the bank (every s370_m3_* and s371_* model has two peaks). On
  triple-free cycles it is LineGap restated (PointerForm), so it is no rung.
- **PX** (every line has a hinge column hitting its own edge meet) and **EdgeD** (every non-free edge meet `≤ D`):
  refuted by the bank (10/10).
- **"Some row ≤ D"** as the open step: not needed (`closing_at`) and false in all 10 LH bank cycles.
- **#PEAK ≤ #SINK** (mutant): refuted (`cex/s373_peakLeSink_k2_c40_10.json`, and search at lengths 5–6 on 9 lattices).
- **SinkWitness** (every sink's triple point fails HT-up): refuted at length 6 (`cex/s373_sinkwitness_k2_c7_{0,11}`).
- **ValleyWitness** (mutant): refuted (`cex/s373_valleywitness_k2_c40_12*.json`).
- The level-(k−1) triangle inside a peak line (points `ψ(z_l)`, `em_l`, `ψ(z_{l+1})`, lines `z_l`, `z_{l+1}`, `p`):
  `noTriangleK_core` at level `k−1` needs HT at the column `λ_l` itself, and peak lines are flat. Dead by
  `edge_le_of_nonflat`.

## Hard constraints

- Sharpness: HT at `t` alone admits depth-2 cycles (WideBase; `s353_polygon_tight1_k2`, `s364_topstage_k3_h6`); HT at
  `t` plus non-triple edge meets admits them (M3, `s370_m3_*`); HT only at consecutive joins / one join / height
  exactly `k+2` above lines admits triple-free ones (`s372_*`). LH (all heights `≥ k+2` above lines) is the weakest
  column set on file under which triple-free cycles vanish (two encodings).
- Design rules (frontier §4): goodness is not certified backwards across a non-tight stage; do not anchor at a top;
  residue statements do not lift, each level is probed separately.
- Lean: Lean 4.28.0, no sorry, no new axioms, no native_decide/bv_decide; check `#print axioms`.

## Formalization order

1. `brief373/Pointer373.lean` as is (done here; 10 declarations; standard axioms; one compile with `lake env lean`).
   Install next to `TripleCell.lean` (it needs `Mathlib.Data.ZMod.Basic` for `ZMod.natCast_zmod_val`).
2. **Assembly `lineGap_of_onePeak`** (suggested name, not yet existing): a cycle `z : ZMod m → α` of height-`k`
   rows with lines `(F (z i))^[idx i] ⊤` of height `k+1`, `z (i+1) ≤ λ_i`, chordless enough for `λ_i ≠ λ_{i+1}`,
   meet `t` with `h t + 2 = k`, LH, triple-free, at most one ψ-peak ⟹ False. Steps: closedness (`land_capture_row`,
   `closed_point`, `meet_lines`), `T`/`U_i` as `sInf`, `hingeK_gen_w` in both orientations, `row_pointer` (refined
   to name which pointer from `ψ ≠ em`), `pointer_closing` with `c = z_l` (or `t`).
3. `peak_flat` (assembly of `edge_le_of_nonflat` + `le_of_two_points`) and the third-point lemma.
4. `PeakSink` as a `def` and `lineGap_of_peakSink`; then the TripleGap payoff with SomeSinkWitness.

## Expected report

One verdict per programme, in the taxonomy: proves / conditional lemma / normal form / new conjecture / collapses onto
X / restatement / refuted / untestable here / vacuous here. Suggested: PointerForm → `normal form` (LineGap ⟺ no
triple-free LH cycle with two peaks; proved case: at most one peak) once item 2 is in Lean. PeakSink → `provisional`
until re-encoded and pushed to length 7, then `new conjecture` or `refuted`; its payoff → `conditional lemma`.
SinkWitness → `refuted` (banked), SomeSinkWitness → `provisional` after its exact run. PeakDominator → bank replay,
then `conditional lemma` (payoff) plus a verdict on the hypothesis.

## Frontier corrections

1. §2d anatomy line: "every cycle line is flat over t (F(t, λ_c) = ⊥)". The log (§34.3z³⁷⁰) says `F(t, λ_c) = t`;
   flatness is `F(t, λ_c) ≤ t`. At k = 3 (t an atom) "= ⊥" is a different statement.
2. The section "(superseded) NEXT — after §34.3z³⁷¹" is still in the file. Delete it (snapshot rule).
3. §8 and the §2b LineGap row state the missing step as producing **a row** below `F t T ⊔ t`. Not needed:
   `closing_at` closes at any closed `c ≤ T`. Not true in the samples either: 0 D-rows in all 10 LH bank cycles.
   Replace the step with PointerForm / TwoPeak.
4. §2d / §8 "no row lies below F t T ⊔ t" (psi372, five models) is false in general: exact LH models with D-rows
   exist (run 3 replay, closure 7 14 10 20 #0, length 6: `Drow [F, F, T, F, F, F]`).
5. psi372's "the hinge point is the same in both orientations" is now a theorem for non-D rows (two distinct hinge
   points put the row below `D`: `le_of_two_points`). "It is an edge meet" stays samples.
6. Owed list: add "LineGap(3) on closure 7 14 10 20 #18". Now done in one encoding (run 5: TB4, TB5 unsat; TY4, TY5
   SAT). Second encoding owed.
7. §9: `noClosedCycleK_up` is in `StageHinge.lean`. Its hypothesis is HT at high columns `≥ s`; only its proof is
   confined to columns above a line, which `noClosedCycleK_upL` (EdgePolygon.lean) states.
8. §7 testers: the ej-family JSON dump name (`ex5_<first three cols>_<k>_<corpus>.json`) ignores `only`/`part`, so
   parallel runs on one corpus overwrite each other's models. Here this was caught and the models were copied by
   hand (`runs/g1_models.json`).
9. §3 ladder: add PointerForm (proved on paper, Lean skeleton), PeakSink ⟹ LineGap, PeakSink ∧ SomeSinkWitness ⟹
   TripleGap, SinkWitness [R `s373_sinkwitness_k2_c7_0`].
