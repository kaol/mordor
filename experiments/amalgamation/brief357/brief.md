# Brief run 42: one element's HT is not enough. Chordless MeetCycle and an audit of the exit-up route

## Repository, pin
- Repository: /home/user/mordor at dd4f88c (HEAD). The research log docs/rounds/26-v3.7.md runs to §34.3z³⁵⁶.
  Nothing in the checkout was modified.
- Brief directory: /tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run81/brief/
  - brief.md
  - Brief42.lean
  - probes/: make_sc.py → sc.py, make_sc2.py → sc2.py, make_gs.py → gs.py, anat.py, mcc_bank.py, replay_mc.py,
    replay_cex.py
  - runs/: outputs and model dumps
  - cex/: two banked counterexamples

## Mission
Exclude level-k cycles without choosing a lower row and without moving the cycle. Use only the meet of the cycle's
rows, which is canonical and lies in R_k for free. Then find out whether "one element" can work at all.

**Answer, by counterexample: no.** HT at the meet of a simple cycle does not exclude it (MeetCycle REFUTED, banked).
It does exclude it on every corpus tested once the cycle is chordless, and a shortest cycle is always chordless.

Separately, an audit shows that the sink half of the exit-up route (C2/SinkCell) is the target in other words if
GoodIsSink holds. GoodIsSink is supported by samples only; its exact probe is owed.

## Frontier (results used; each checked at source)
- **Setting.**
  - L is a complete lattice with `NoChain α (H+1)`; F is monotone in both arguments; h = `height H`.
  - a(x) = νY.F(x,Y), b(y) = μX.F(X,y). The stages are `Rk`.
- **World and target.**
  - W(k): ⊤ ∉ R_{k+1}, R_{k+1} tight (h ≤ k+1), and R_k not tight.
  - ResGood(k), for k ≥ 2: W(k) ∧ DiagFree(k) ⟹ some good g ∈ R_k with g ≠ ⊤ and h g ≥ k. ResGood at every k gives
    `cutMaps_all_of_diagFree`.
  - Equivalently: some on-time q has q ≤ F(q, λ_q) (`isGood_iff_exitCell`, CellExit.lean). Here λ_q is the first
    element of height ≤ k+1 on row q's descent (F q)^i ⊤.
- **Exit-up digraph (§353).**
  - Vertices X: on-time q ∈ R_k with q < λ_q ∉ R_k.
  - Edge c → e iff e ≤ λ_c and λ_e ≠ λ_c.
  - Then λ_c = c ⊔ e (`line_eq_sup`), and two consecutive lines meet exactly in their shared row (`meet_lines`,
    TightPoly.lean). There are no 2-cycles (`exitUp_no_twoCycle`).
- **HT.**
  - HT at s: ∀ B, k+1 < h B → ¬ F s B ≤ s.
  - In the world, HT holds at every s ∈ R_k (`tbK`, PhiBase.lean).
  - HT_j means HT at every x with h x ≤ j.
- **Closedness.** If s ≤ x, every descent point of row x is closed for F s: from A ≤ F s A ⊔ c with c ≤ the point,
  infer A ≤ the point (`land_capture_row`).
- **Proved cycle exclusions.**
  - Triangles: `noTriangleK_core` and `noTriangleK_world`.
  - Cycles lying above one s of height k−1 with HT at s: `noClosedCycleK`, `noCycleK_cover`, `noCycleK_world`.
  - `hingeK_gen`: some s < ψ ≤ b lies below F s T ⊔ s.
- **Still open from §356.**
  - (i) C1 / CycCover.
  - (ii) C2 = SinkCell: some sink of X is good.
  - (iii) ExitUpExists: X ≠ ∅.

## Ladder audit
**Lean status.** Brief42.lean compiles against `import Mordor.TightCycle` in the leanw copy. `#print axioms` on every
declaration shows only [propext, Classical.choice, Quot.sound] (closed_sInf: [propext, Quot.sound]). There is no
sorry and no native_decide.

1. **No single lower element's HT excludes uncovered cycles.** This item is a refutation, banked in
   cex/b42_meetcycle_k2_h8_w8.json.
   - The model: 32 elements, H 8, width 8, k = 2, no world. It was replayed twice: by sc.py and by the
     independently written probes/replay_mc.py.
   - It contains a simple 5-cycle 5→7→10→8→9→5 of height-2 rows whose meet is ⊥, and HT holds at ⊥.
   - HT fails at the atoms 2 and 4 and at the rows 5, 8 and 10.
   - The chord 7→9 closes the triangle 5→7→9. That triangle is covered by atom 2, where HT fails. So CycCover holds
     in this model and SimpleCycleCover fails.
   - The set forms MCp and MCm are also SAT here.
   - **Consequence.** The lead's first form (MeetCycle, HT at the meet of a simple cycle) is refuted. The failure
     signature "one element" is not merely a habit: one element's HT is provably not enough for a cycle with a chord.
2. **A chord is the whole anatomy, and shortest cycles have none.**
   - In a simple directed cycle, a chord c_i → c_j with j ≠ i+1 makes a strictly shorter cycle, so a shortest cycle
     is chordless.
   - A chordless cycle in a successor-closed family is successor- and predecessor-closed. Its meet lies in R_k
     (`Rk_down`), so HT holds there (`tbK`).
   - So the chordless form MCc implies `MeetCycle` (hereditary set form, Lean def) on finite families, and that
     implies C1 in the world (`noCycleK_world_of_meetCycle`, Lean).
3. **The sink half is the target if GoodIsSink holds.**
   - Lean, `exitRow_of_good`: every good on-time row of R_k lies in X (its first landing is strictly above it and
     outside R_k). The proof uses `isGood_iff_exitCell` and `landExit_of_ownCell`.
   - Paper: under GoodIsSink ("every good member of X is a sink"), ResGood ⟹ a good sink, i.e. SinkCell. Conversely
     SinkCell ⟹ ResGood trivially.
   - So under GoodIsSink, SinkCell ⟺ ResGood, and C1 and ExitUpExists carry no leverage toward existence.
4. **C1 is used only through SinkExists** (finite L: X ≠ ∅ ⟹ X has a sink).
   - Bank replay of s355_polygon_girth5_k2 (24 elements, H 6, width 6, HT at ⊥) shows Xr = the five cycle rows and
     no sink.
   - So SinkExists already needs more than HT_{k−2}. Weakening C1 to SinkExists gains nothing.
5. **What the world supplies versus what was tested.**
   - The world gives HT on R_k, which is a down-set containing every row of a cycle. It does not give HT_{k−1} or
     HT_{k−2} globally: elements of height ≤ k−2 outside R_k are possible.
   - The exact local consequence is **LH**: HT at every element of height ≤ k−1 that lies below some row of the
     cycle.
   - Placement: LH ⟹ C1 in the world. MCc ⟹ LH, because under LH's hypothesis HT holds at the meet, and a shortest
     cycle is chordless. LH ⟹ HTPoly (§354, global HT_{k−1}).
   - The §355 ladder line "C1 ⟸ CycCover + noCycleK_world" is valid only when CycCover's hypothesis is read
     locally, as HT on elements of height ≤ k−2 below the rows. The two readings agree at k = 2 (HT_0 = HT at ⊥) and
     differ at k = 3.
6. **Moore family.** In Lean: `closed_inf`, `closed_sInf`, `closed_point`.
   - The rows of a cycle, and all their meets, are F s-closed for any s below every row.
   - Paper: ⨅ lines = ⨅ rows for any cycle.
7. **"A different lower row for each edge" collapses.** In Lean: `covers_eq`, `splitClose_collapse`.
   - Suppose each edge has a lower cover s_i ≤ c_i ⊓ c_{i+1} of height k−1, and all s_i lie below one row c₀. Then
     all s_i coincide, so the cycle is covered and `noCycleK_cover` already excludes it.
   - The hypothesis "all s_i ≤ c₀" is what the closing step needs when closedness for F(⨆ s_i) comes from
     `land_capture_row`.
   - The same applies to "T prefixed for every F s_i at once" (NEXT §356): the closing step again needs ⨆ s_i below
     an owner row.
8. **No low cap.** In Lean: `tallCap`, `tallCap_world`.
   - Take closed lines of height k+1 whose common lower bounds lie below s, with HT at s. Every φ-prefixed upper
     bound of them has height ≥ k+3.
   - The level-1 cap at height k+2 (h ⊤ = 3 at level 1) is therefore unavailable.
9. **Lower-level induction.**
   - Level-2 cycles exist under HT_0 (bank: s355_polygon_girth5_k2 and s353_polygon_tight1_k2, each with HT failing
     only at the covering atom).
   - Any reduction to level k−1 data must therefore use a hypothesis that fails in those models: HT at a height-(k−1)
     element below the rows.
   - Item 1 shows that this element cannot be the meet alone.
10. **World samples** (run 1; samples only, not evidence): 53 stored W(k) models.
    - |X| is 1 in 26 models, 2 in 25, and 3 in 2.
    - 46 have no edge.
    - 52 have exactly one good member of X.
    - No good member of X is a non-sink. There are no cycles.

## Reuse
- TightCycle.lean: `hingeK_gen`, `hingeK`, `noClosedCycleK`, `noCycleK_cover`, `noCycleK_world`.
- TightPoly.lean: `land_capture_row`, `meet_lines`, `noTriangleK_core`, `noTriangleK_world`.
- ExitUp.lean: `line_eq_sup`, `exitUp_no_twoCycle`, `isGood_iff_feeder_*`, `exitUp_trichotomy_*`.
- CellExit.lean: `landExit_of_ownCell`, `isGood_iff_exitCell`, `commonLanding_of_good`.
- PhiBase.lean: `tbK`, `landK`. Orbit.lean: `Rk_down`. LateParent.lean: `eq_of_le_of_height_ge`,
  `not_good_of_ahead`. GapPotential.lean: `height_strictMono`. DiagBackGood.lean: `cutMaps_all_of_diagFree`.
- Brief42.lean (new):
  - `closed_inf`, `closed_sInf`, `closed_point`
  - `lineStep`, `lineStep_point`
  - `tallCap`, `tallCap_world`
  - `covers_eq`, `splitClose_collapse`
  - `exitRow_of_good`
  - `MeetCycle` (def), `meetCycle_cover_case`, `noCycleK_world_of_meetCycle`

## Lead programme: Chordless MeetCycle (MCc), for (i)

**Candidate (conjectural).** Fix k ≥ 2.
- Let c_0, …, c_{m−1} (m ≥ 3, indices mod m) be distinct height-k elements.
- Each satisfies c_i < λ_i = (F c_i)^{idx c_i} ⊤, where h λ_i ≤ k+1 and idx c_i is the first such index.
- They form a cycle: c_{i+1} ≤ λ_i and λ_{i+1} ≠ λ_i.
- The cycle is chordless: there is no edge c_i → c_j with j ≢ i+1.
- If HT holds at s = ⨅_i c_i, whatever the height of s, then no such cycle exists.

**Conditional payoff.**
- Paper step: if MCc holds and S is a finite family closed under successor and predecessor with hereditary HT, take a
  shortest cycle in S. It is chordless and has HT at its meet, so MCc gives a contradiction. Hence `MeetCycle`.
- Lean step: `noCycleK_world_of_meetCycle` turns `MeetCycle` into C1 in W(k) with no cover and no CycCover step.
- In relaxations: MCc ⟹ LH ⟹ C1 (ladder item 5).

**Placement.**
- Proved instances:
  - m = 3 (`noTriangleK_core`; a triangle is chordless);
  - meet of height k−1 (`meetCycle_cover_case`, which covers chorded cycles too).
- At k = 2 the open case is a chordless cycle of length ≥ 4 with meet ⊥ and HT at ⊥.
- MCc is strictly weaker than the refuted MC, because cex/b42_meetcycle_k2_h8_w8.json separates them.

**How it differs from the failure signature.**
- The element is canonical: the meet. Nothing is chosen and the cycle is not moved.
- Item 1 shows that one element does not suffice on chorded cycles, so the restriction to chordless cycles is forced.
- The proof cannot be the relativised level-1 hinge. Its atom step (ψ ≤ b of height k ⟹ ψ = b) fails when
  h(s) < k−1, and item 7 shows per-edge splitting does not repair it.

**Proof skeleton.** Steps 1–4 are Lean; step 5 is paper; step 6 is open.
1. Set φ = F s. The lines λ_i are φ-closed (`land_capture_row`, using s ≤ c_i) and φ-prefixed (descents decrease).
2. Let J = ⨆ λ_i and let T be the least prefixed point of X ↦ φX ⊔ J, so T = φT ⊔ J and h T ≥ k+3 (`tallCap`).
3. `lineStep` (U = T) gives, for each i, a high w_i ∈ [λ_i, T] with v_i = φ w_i ≤ λ_i and v_i ≰ s.
4. `lineStep_point`: for an endpoint p ∈ {c_i, c_{i+1}} with v_i ≰ p, λ_i ≤ φT ⊔ p ≤ φT ⊔ (the next line).
5. Closing: if J ≤ φT ⊔ λ_0, then T ≤ φT ⊔ λ_0. Then T ≤ λ_0 because λ_0 is closed, which contradicts
   T ≥ λ_1 ≠ λ_0. Chaining the free endpoints closes when the free directions form one forward run and one backward
   run that meet at λ_0.
6. Not covered:
   - (a) alternating directions with two or more sources;
   - (b) blocked lines, where v_i ≤ c_i ⊓ c_{i+1}. This is impossible if h(s) = k−1 and possible below.

**Decisive open step: BlockedLine for chordless cycles.**
- Statement: in a chordless cycle with HT at s, some line λ_0 has J ≤ φT ⊔ λ_0.
- Chordlessness says c_j ≤ λ_i ⟹ λ_j = λ_i for j ∉ {i, i+1}. So each line contains no foreign row except rows
  sharing it.
- In the counterexample this fails at exactly one place: the chord 7→9 puts row 9 under λ_7.
- Suggested attack: show that a blocked v_i ≤ c_i ⊓ c_{i+1}, with v_i ≰ s, forces some other row c_j (one with
  v_i ≰ c_j) below λ_i, which is a chord. Use the closedness of c_i ⊓ c_{i+1} (`closed_inf`) with w_i taken minimal
  above λ_i ⊔ λ_{i+1}.

**Testability.**
- Finitely refutable in the relaxation "no world, HT at the meet only".
- The world is the wrong place to test: in the world C1 holds on every corpus (HTPoly §354; evidence, not proof),
  so there are no cycles to search.
- Calibrated mutants, nearest refuted relatives on the same corpora:
  - **MC**: chords allowed. Refuted; banked as cex/b42_meetcycle_k2_h8_w8.json.
  - **MCm**: closed-set form with HT at ⨅S. Refuted; banked as cex/b42_meetcycle_closedset_k2_h8.json (19 elements,
    H 8, width 4). Anatomy: a triangle covered by atom 3, where HT fails, plus a tail row that lowers the meet to ⊥.
  - **MCp**: the set form closed under successor and predecessor. Refuted by the same 32-element model.
- Relation between columns: MCc SAT ⟹ MC SAT, so MCc holds wherever MC is UNSAT.

**Counterexample anatomy.**
- A chordless cycle with m ≥ 4, h(meet) ≤ k−2 and HT at the meet.
- At least 4 rows of height k and 4 lines of height k+1, and h ⊤ ≥ k+3 (`tallCap`).
- At k = 2: H ≥ 5, width ≥ 4.
- The refuted relative needed width 8 and length 5, so MCc's first failure, if any, should be looked for at width
  ≥ 9 and length ≥ 5.

**Mode:** signature inversion, then repair by counterexample.

**Limit.** Provisional at k = 2 only. At k = 3 every corpus is silent (no mutant fails).

## Programme B: GoodIsSink (GIS), audit of (ii)
**Candidate (conjectural).** In W(k) ∧ DiagFree(k), no good member of X has an out-edge.

**Payoff.** By `exitRow_of_good` (Lean) plus one line: GIS ⟹ (SinkCell ⟺ ResGood).
- The expected verdict for SinkCell is then `restatement`. The sink route has content only if an argument for
  SinkCell uses "is a sink" essentially. EverySinkGood is refuted (s353_everysinkgood_k2/k3), so being a sink alone
  does not certify goodness.

**Placement.** GIS is independent of C1. If GIS fails, some good row has an out-edge, and the digraph does carry
information beyond goodness.

**Testability.** Finitely refutable in the world, and its conclusion is not "a good element exists".
- Script: probes/gs.py, column GS. SAT means a good member of X with an out-edge.
- Mutant: SKm ("some sink is not good", the refuted EverySinkGood) on the same corpus.
- **NOT RUN.** The five exact runs went to the lead after it was refuted (see Report lines).
- Status: samples only, from 53 stored world models with 0 violations, which is not evidence.
- Owed run: `python3 ../probes/gs.py 2 GS,SKm closure 6 12 9 8` and the same with `tall 8 4 1 8`, from runs/.

**Counterexample anatomy.** A good c and a row e ≤ λ_c with λ_e ≠ λ_c, so |X| ≥ 2 and width ≥ 2 at height k.

**Decisive step (proof of GIS).**
- Setup: q good, so q ≤ F(q, λ), and λ = q ⊔ e with λ ⊓ λ_e = e (`meet_lines`).
- Tools: the feeder form a(q) = λ or b(λ) = q (`isGood_iff_feeder_*`), and `commonLanding_of_good` for rows above q.
- What is needed: e's descent reaches λ, which contradicts λ_e ≠ λ.
- No paper proof yet.

## Programme C: ExitUpExists (iii), needs direct proof
**Candidate.** In W(k) ∧ DiagFree(k), X ≠ ∅.

**Placement (Lean).** ResGood ⟹ ExitUpExists by `exitRow_of_good`.
- In the world it is `untestable here`: it holds wherever ResGood holds, which is every corpus.
- The contradiction-mode hypothesis X = ∅ is `vacuous here`.
- **Relaxation.** RGo (R_{k+1} of height ≤ k+2), where ResGood fails (§344). Testing "R_k not tight ⟹ X ≠ ∅" there
  separates ExitUpExists from ResGood. Not probed.

**Paper start.**
- Non-tightness gives a z ∈ R_k with h z = k+1.
- `tbK` at z gives λ_z ≰ z, and then z ≤ λ_z is impossible by heights, so z is not self-landing.
- Every lower cover of z is an on-time row whose descent lies pointwise below z's.

**Decisive step.** Some on-time q ≤ z has q < λ_q ∉ R_k. As stated this names a generator, which is the signature
again. The form that names nothing: "the late elements of R_k are not closed under the landing map".

## Probe scripts
All scripts live in probes/ and are run with runs/ as cwd. sys.path entries are absolute. Every patch asserts its
anchor matched exactly once.
- **sc.py** (from direct356/cc2.py, via make_sc.py).
  - Base encoding, unchanged from cc2: one-hot F with a down-set shadow, descents, first landings.
  - Rows: height-k q with q < first landing. With world none, R_k membership is dropped.
  - Edges: as in §353.
  - Simple cycle:
    - position variables P(p, q) for p < min(#rows, 10);
    - the used positions form a prefix of length ≥ 3 (≥ 4 for MC4);
    - each row appears at most once;
    - consecutive positions are joined by edges, and the last joins back to the first.
  - Meet: t ≤ every cycle row, and no upper cover of t is. HT at the meet: no y with h y ≥ k+2 has F(t, y) ≤ t.
  - Columns:

    | Column | SAT means |
    |---|---|
    | SCC | a simple cycle with no common element of height k−1 below it |
    | SCCm | a closed set S with no such common element |
    | MC | a simple cycle with HT at its meet |
    | MC4 | MC with cycle length ≥ 4 |
    | MCm | a closed set S with HT at ⨅S |
    | MCp | an S closed under successor and predecessor, with HT at ⨅S |

  - Replay: brute force on monotonicity, landings, edges, simplicity and the column property.
- **sc2.py** (from sc.py, via make_sc2.py).
  - Adds column MCc. For each cycle row q at position p and each cycle row r with an edge q → r, r must sit at the
    next position: p+1 if that position is used, else 0.
  - Replay additionally checks that no chord exists among the cycle rows, using recomputed edges.
- **gs.py** (from direct355/ex4.py, via make_gs.py).
  - Base: the order encoding with the full world W(k) ∧ DiagFree(k).
  - Column GS is a disjunction over X(c) ∧ GD(c) ∧ ED(c, e).
  - The replay recomputes X, edges and goodness. Not run.
- **Bank and model replays** (no search):
  - mcc_bank.py: every simple cycle of every stored model, with chordless status, meet, HT at the meet, and LH.
  - replay_mc.py, replay_cex.py: independent replays that export cex/ JSON.
  - anat.py: the anatomy statistics of run 1.

## Report lines
- Room vector: n = |L|, H, width w, cycle length (encoding bound 10), k.
- Budget: 5 exact runs.
  - Run 1: bank and stored-model replay.
  - Run 2: the lead, on bank lattices plus closure and tall84.
  - Run 3: k = 3.
  - Run 4: the width and height push. One lattice was re-extracted alone after its part hit the cap with the model
    unsaved.
  - Run 5: the repaired lead. It had two parts: a bank replay of stored models (mcc_bank.py), then a search on
    tall86.
- Stopped jobs: tall86 #4 and #7 (590 s cap), tall104 #1 (cap) and #3 (stopped), tall94 #7 (cap). They are not
  counted as results.

```
MC  (lead, first form) | bank lattices (exact, run 2) | SAT = a simple cycle with HT at its meet, no world
  room: n 24, H 5–6, w 6–7 | 3 lattices: MC 0/3, MC4 0/3 | mutant MCm 3/3 SAT
SCC | bank lattices (exact, run 2), WORLD HT0 | SAT = a simple cycle without a common cover
  SCC 0/3 | SCCm 3/3 SAT;  WORLD none on s355_cyccover_noworld_k2: SCC SAT (sharpness: HT is needed)
MC  | closure 6 12 9 8, k=2 (exact, run 2) | room: n 18–29, H 5–6, w 4–11
  MC 0/8, MC4 0/8 | MCm 7/8 SAT
MC  | tall 8 4 1 8, k=2 (exact, run 2) | room: n 19–33, H 8, w 4–7
  MC 0/8, MC4 0/8 | MCm 3/8 SAT
MC  | tall 9 4 1 8, k=3 (exact, run 3) | room: n 22–34, H 9, w 4–8 | 7/8 finished
  MC 0/7 | MCm 0/7 -> SILENT
MC  | tall 8 6 1 8, k=2 (exact, run 4, width push) | room: n 22–39, H 8, w 5–10 | 5/8 finished
  MC 1/5 SAT (#2: n 32, w 8, 5-cycle, meet ⊥) | MCp 1/5 | MCm 2/5 -> REFUTED, banked cex/b42_meetcycle_k2_h8_w8.json
MC  | tall 10 4 1 8, k=2 (exact, run 4, height push) | room: n 33–34, H 10, w 6–7 | 2 finished
  MC 0/2 | MCp 0/2 | MCm 0/2 -> silent
MCc (repaired lead) | stored models (bank replay, mcc_bank.py) | SAT = a chordless simple cycle with HT at its meet
  195 models from 41 files (bank s35x, cex/, run dumps, direct35x dumps), 86 with cycles:
  MCc hits 0 | MC hits 2 (the banked model and its source dump) | LH hits 0 -> passes bank replay
MCc | tall 8 6 1 8, k=2 (exact, run 5) | room: n 22–39, H 8, w 5–10, length ≤ 10 | 6/8 finished
  MCc 0/6 | mutant MC (nearest refuted relative) 1/6 SAT (#2) -> provisional (sharpness: #2 has MC SAT, MCc UNSAT)
MCc | closure, tall84, tall104 (k=2), tall94 (k=3): derived from runs 2–4, no new search
  (MCc SAT ⟹ MC SAT, and MC was UNSAT there)
  closure 0/8 with MCm 7/8; tall84 0/8 with MCm 3/8 -> provisional; tall104 and tall94 -> silent
GIS | not run (samples only: 53 stored world models, 0 violations) -> silent
```

## Pushes owed
- **MCc at k = 3 with a failing mutant.** At k = 3, MCm and MC never fail on tall94, so a k = 3 corpus with uncovered
  cycles under HT at the meet is needed.
- **Width ≥ 11 and length ≥ 6 at k = 2.** The refuted relative first failed at width 8 and length 5.
- **An independent encoding of MCc.** For example, ex4's order encoding with a rank-free cycle and chordlessness
  stated over the edge relation.
- **The GIS exact runs** (Programme B).

## Already failed (do not repeat)
- From this brief:
  - **MeetCycle** in simple-cycle, MCm and MCp forms (HT at one meet): cex/b42_meetcycle_k2_h8_w8.json and
    cex/b42_meetcycle_closedset_k2_h8.json.
  - **Per-edge s of height k−1**, and one T prefixed for all F s_i: collapse (`splitClose_collapse`).
  - **SinkExists** in place of C1: s355_polygon_girth5_k2.
- Earlier refutations on file:
  - The single-s hinge for uncovered cycles (the signature).
  - CycCover with no world: s355_cyccover_noworld_k2.
  - EverySinkGood: s353_everysinkgood_k2/k3.
  - NoClosedCycle with only R_1 tight or only ZT: s353_polygon_tight1_k2.
  - ExitLandingGood and MaxLandingGood: s352_*.
  - CommonLanding ⟹ good: s351_commonlanding_k2.
  - SelfDip, Dip ∨ Cut, and Rise ∨ Dip ∨ Φ-cut: s348_*, s350_*.
  - CutTransfer: s349_cuttransfer_k2_h8.
  - FullBaseExists, CKb, DGC, EDG, CKA, CKl and PreDiagCollapse (i): s345_*, s347_*.

## Hard constraints
- **Sharpness.**
  - Cycles exist under HT_{k−2} (§354).
  - SCC and CycCover fail with no world.
  - HT at one meet fails on chorded cycles (item 1).
- **Every cycle exclusion must use** HT at a height-(k−1) element below rows (the cover case), or chordlessness
  together with HT at the meet. "One element" is not enough on its own.
- **Height of T.** The closing T has height ≥ k+3.
- **Do not test existence.** ResGood holds on every corpus, so never test "a good element exists".
- **k = 3 corpora** are silent on the world clause and on every MeetCycle variant.

## Formalization order
1. Done (Brief42.lean): the 13 declarations under Reuse. Port them to TightCycle.lean or a new MeetCycle.lean.
2. **Shortest-cycle extraction.** For a finite S closed under successor, a shortest cycle is chordless and closed
   under successor and predecessor. This makes MCc ⟹ `MeetCycle` a Lean theorem.
3. **The closing lemma.** With T the least prefixed point of φ ⊔ J, J ≤ φT ⊔ λ_0 gives False.
4. **MCc for m = 4 with meet ⊥ at k = 2.** This is the first case beyond `noTriangleK_core` and
   `meetCycle_cover_case`.
5. **If the GIS run supports it:** prove SinkCell ⟺ ResGood in Lean from `exitRow_of_good` and GIS.

## Expected report
- A (MCc): provisional at k = 2, or refuted and banked; plus a conditional lemma (the Lean payoff once step 2 is done).
- B (GIS): provisional or refuted after the owed run. If provisional, SinkCell gets the verdict `restatement`.
- C (ExitUpExists): untestable here; needs direct proof; the relaxation run is owed.

## Frontier corrections
1. **Stale header.** Header line 3 reads "at the §34.3z³⁵⁴ commit" and "latest §34.3z³⁵⁴". The pin and line 1 say
   §356.
2. **"C1 ⟸ CycCover + noCycleK_world" (§355).**
   - It holds only with CycCover's hypothesis read locally: HT at elements of height ≤ k−2 below the cycle's rows.
   - The world gives HT on R_k, not HT_j globally. The same caveat applies to "HTPoly ⟹ C1".
   - The world's exact consequence is LH (ladder item 5).
   - At k = 3 the tested relaxations (HT at every atom) are different statements from the needed ones.
3. **C1 is stronger than the route needs (SinkExists).** SinkExists also fails under HT_{k−2}
   (s355_polygon_girth5_k2: Xr = five cycle rows, no sink).
4. **NEXT §356's "T prefixed for all F s at once".** With per-edge s of height k−1 this collapses to the covered case
   (`splitClose_collapse`); record it as collapsed.
5. **Add to the refuted list with bank files:**
   - MeetCycle, simple-cycle form: cex/b42_meetcycle_k2_h8_w8.json, 32 elements, H 8, width 8, cycle length 5.
   - MCm, closed-set form: cex/b42_meetcycle_closedset_k2_h8.json, 19 elements, H 8, width 4.
   - MCp: the same 32-element model.
   - Move both files into experiments/amalgamation/bank/.
   - Both are stored as the solver found them on the corpus lattice. They are NOT minimized; the lattice is not
     reduced. Minimizing them is owed.
6. **The 32-element model is also a SimpleCycleCover counterexample under HT at ⊥.** CycCover ("some cycle is
   covered") survives in it. Record that CycCover cannot be strengthened to "every simple cycle".
7. **Ladder additions.**
   - Proved (Lean, after porting): MeetCycle ⟹ C1 (world); `exitRow_of_good`.
   - Paper: MCc ⟹ MeetCycle (finite, shortest cycle); MCc ⟹ LH ⟹ C1 (world); GIS ⟹ (SinkCell ⟺ ResGood).
   - Provisional: MCc at k = 2.
8. **Finiteness.** Line 9's caveat (NoChain bounds chains, not cardinality) applies to the route: "C1 ∧ ExitUpExists ⟹
   a sink" needs `[Finite α]` or well-founded reversed edges. `noCycleK_world` is a set-form statement (successor-
   and predecessor-closed families).
