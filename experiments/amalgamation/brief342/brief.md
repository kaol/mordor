# Brief run 36: the dirt is the certificate (EnvViolFix)

Outside briefer, frontier-only brief (adjoint-math-research v1.0). All paths are absolute. BRIEF = 
`/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run66/brief`.

## 1. Repository and pin

- Repository `/home/user/mordor` at commit 067c739 (HEAD). It was read-only throughout: no file was changed, no
  state-changing git command was run, and no tester was run with cwd inside the checkout.
- Research log: `docs/rounds/26-v3.7.md`. I checked §34.3z³³⁹ (around line 22698), §34.3z³⁴⁰ (lines 22747–22843) and
  §34.3z³⁴¹ (lines 22844–22918) at source. "## 34.4" is at line 22919.
- Lean files read in full: `lean/Mordor/RaiseLift.lean` and `lean/Mordor/EnvLand.lean`.
- Lean files where signatures were checked: `IntervalCut.lean` (lines 1–140 and 273), `LateParent.lean` (4095, 5596,
  5637), `StairB1.lean` (36), `ThinColour.lean` (32, 306), `Normalize.lean` (25), `PairTrap.lean` (106, 348, 365),
  `TwoColourShadow.lean` (206), `PLSTrap.lean` (210), `FrontierWalk.lean` (26–43), `SinkKHint.lean` (161),
  `WalkHinge.lean` (43, 100, 146, 174).
- Lean scratch copy, synced to 067c739:
  `/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/leanw`.
- New Lean file: `BRIEF/EnvViolFix.lean`. It compiles against the scratch copy with no sorry. Every declaration's
  `#print axioms` is `[propext, Classical.choice, Quot.sound]`; the log is `BRIEF/runs/lean_EnvViolFix.txt`.

## 2. Mission

**Stop naming the cut. Make the violators the certificate.** Prove that every envN violator at every candidate cut is
itself a μ-fixed atom. Under NoFix there is then no violator anywhere, so every candidate cut is an atom cut. The given
cut does the job, and no cut has to be chosen.

The failure signature, recomputed:
- Every route since §335 fixes one object in advance and argues that it is clean. The object has been a canonical
  element, then a canonical cut (Λ, φ(⊤), the least landing-closed element), then a cut family (landing-closed cuts).
- The violator (c, y) is treated as dirt to be avoided.

The inversion: a violator is a named atom c. Show that c is μ-fixed. The §339 version of this ("a violator of F is
itself fixed", VFc) was set aside on a counterexample. Section 6 explains why raising F to envN removes the old reason.

## 3. Frontier (used, checked at source)

**Setting.**
- L is a lattice of finite height (`NoChain α (H+1)`), and F : L → L → L is monotone in both arguments.
- φ = F(⊥,·) and Z = φ⁻¹(⊥).
- Row descent: u₀(x) = ⊤, u_{j+1}(x) = F(x, u_j(x)).
- λ(x) is the first u_i(x) of height ≤ 2 (the landing). "High" means height ≥ 3. A line is a height-2 element; a line
  of Z is a height-2 element of Z.
- A μ-fixed atom is an atom q ∈ Z with λ(q) ∉ Z and φ(λ(q)) = q. CertAtom (`Normalize.lean`) says one exists.
- W0 is CertAtom's hypotheses: a(⊥)=⊥, hk2, ⊤ ∉ Rk F 2, n1. `w0_facts` (IntervalCut.lean) derives ZT, Ta, landing,
  Tb at every row of Z, and NSL.

**envN** (RaiseLift.lean, checked).
- `envE F H x y`: at a high y, the meet of u_{j+1}(x) over all j with y ≤ u_j(x); at a low y it is F(x,y).
- `upLines F H c`: the lines of Z above c.
- `envNv F H c y`: for an atom c of Z, the meet of envE(m, y) over m ∈ upLines c, or envE(c, y) if c has no line of Z
  above it.
- `envN` is ⊤ on rows outside Z. In W0 it is a raise of F with the same row ⊥ (`envN_hk2`, `fixed_of_raise`).

**Cuts and violators.**
- A candidate cut is a w ≠ ⊤ with height(w) > 2 and φ(⊤) ≤ w.
- An envN violator at w is a pair (c, y): c an atom of Z with c ≤ w, y high with y ≤ w, and envNv(c,y) ⊓ w ≤ c.
- An envN atom cut is a candidate cut with no violator.

**Target and ladder (Lean).**
- `certAtom_of_reduceN_IH`: ReduceN (IH form) ⟹ CertAtom.
- ReduceN: W0 ∧ NoFix ∧ a candidate cut ∧ CertAtom for every map on every proper interval ⟹ some candidate cut is an
  envN atom cut.
- The open decisive step, as on file, is ReduceN or its NoFix-free relaxation RN4. RN4: in W0 + NSL + non-base
  (N ≥ 2, ≥ 3 colours, a bad pair, a pair-join, colours unbounded in Z) with a candidate cut, some candidate cut is an
  envN atom cut.

**EnvLand.lean (checked).**
- `iter_le_envE`: at a high y, envE(x,y) is above every low u_i(x), in particular λ(x).
- `land_not_le_row`: Tb at x implies λ(x) ≰ x.
- `envNv_noViol_lineFree`, `envNv_noViol_oneLine`, `envNv_noViol_common`: no violator when the landing (or a common
  lower bound of the landings) lies under w.
- `phi_le_envNv`: φ(y) ≤ envNv(c,y), so with ZT an envN violator has φ(y) = c.

## 4. Ladder audit

Each placement below was re-derived. "P" means proved in Lean and names the lemma; "paper" means not formalized.

1. **ReduceN ⟹ CertAtom** (P, `certAtom_of_reduceN_IH`, RaiseLift.lean). Checked.

2. **RN4 ⟹ ReduceN directly, with no IH** (paper; every branch is closed by a Lean theorem). Assume W0 ∧ NoFix. Each
   base case contradicts NoFix:
   - N = 1, i.e. φ(φ(⊤)) = ⊥: `certAtom_of_N1_all` (PairTrap.lean 106).
   - ≤ 2 colours: `certAtom_of_le_two_colours` (TwoColourShadow.lean 206), with ca = cb for one colour. With no colour
     at all, `certAtom_of_boundedAtoms` applies with hA vacuous.
   - No pair-join: under ZT, every element of Z above two colours is a line, so no PJ means thin, and
     `certAtom_of_thin` (ThinColour.lean 306) applies.
   - No bad pair with ≥ 2 colours: K(c) ≠ ∅ for every colour, so the hint holds and `certAtom_of_hint`
     (PLSTrap.lean 210) applies.
   - Colours bounded in Z: `certAtom_of_boundedAtoms` (PairTrap.lean 365).
   - NSL comes from `w0_facts`.

   So W0 ∧ NoFix forces the non-base world, and there RN4 gives the atom cut. **The IH of ReduceN is idle.** The
   worker should match "colour" (an atom of Z that is a φ-value) and "K" to the hint's hypotheses in Lean. That
   assembly is owed (section 11).

3. **RN4's non-base hypothesis is needed** (refuted without it; `BRIEF/cex/rn4_nonbase_needed.json`).
   - Coordinates: |L| 10, H 4, width 4, N 1, branch g.
   - The model is W0 + n1 with candidate cut 8 and no envN atom cut. The only violator is (1, 8), and atom 1 is
     μ-fixed.
   - So non-base does not rescue a weak statement. Its job is to exclude the base worlds, where the μ-fixed atom itself
     violates every cut. This is exactly what EnvViolFix predicts.

4. **EnvViolFix ⟹ ReduceN** (P, `reduceN_of_envViolFix`). It uses no IH, no non-base hypothesis and no NSL: under
   NoFix, EnvViolFix leaves no violator, so the given cut is an atom cut. Further rungs:
   - EnvViolFix2 ⟹ EnvViolFix in W0 (P, `envViolFix_of_2`).
   - EnvViolFix2 for all W0 maps ⟹ CertAtom for all maps (P, `certAtom_of_envViolFix2`).
   - LineDip ⟹ EnvViolFix2 (P, `envViolFix2_of_lineDip`).
   - LineDip0 ⟹ LC1 (P, `lc1_of_lineDip0`). LineDip ⟹ LineDip0 by definition.
   - So LC1 sits below a statement about violators, not about cuts.

5. **EnvViolFix vs RN4.** No implication either way is proved.
   - EnvViolFix allows every cut to carry a *fixed* violator. RN4 forbids that in the non-base world.
   - RN4 says nothing about which atoms violate.
   - Both imply ReduceN without the IH.
   - EnvViolFix is NoFix-free and names its conclusion's atom, so it is not the CertAtom trap. It is not the target
     restated: the same-shaped statements for F^T and for F fail on every corpus searched (section 8).

6. **NSL is redundant in W0** (P, `w0_facts`). "W0 + NSL" is W0, and the `nsl` guard in ks35/evf36 is implied by
   `w0`.

## 5. Reuse (real names, real files)

- `lean/Mordor/RaiseLift.lean`: `envE`, `upLines`, `envNv`, `envN`, `le_envNv`, `envN_hk2`, `fixed_of_raise`,
  `certAtom_of_raiseCut`, `ReduceN`, `certAtom_of_reduceN_IH`, `ReduceR`, `certAtom_of_JLand`.
- `lean/Mordor/EnvLand.lean`: `iter_le_envE`, `land_not_le_row`, `envNv_noViol_lineFree`, `envNv_noViol_oneLine`,
  `envNv_noViol_common`, `phi_le_envNv`.
- `lean/Mordor/IntervalCut.lean`: `w0_facts`, `lift_fixed`, `restrictF`, `certAtom_of_noCut`.
- `lean/Mordor/LateParent.lean`: `domCoLand`, `exitFixed_of_dom` (row m with a line landing p, an atom c ≤ m in Z,
  and φ(p) = c ⟹ row c lands and exits to c), `eq_of_le_of_height_ge`.
- `lean/Mordor/StairB1.lean`: `exists_first_low`. `lean/Mordor/ThinColour.lean`: `land_capture`, `certAtom_of_thin`.
- Base theorems: `certAtom_of_N1_all`, `certAtom_N1`, `certAtom_of_boundedAtoms` (PairTrap.lean),
  `certAtom_of_le_two_colours` (TwoColourShadow.lean), `certAtom_of_hint` (PLSTrap.lean).
- For P3: `hinge`, `noClosedCycle`, `exists_pendant`, `walk_acyclic` (WalkHinge.lean 43/100/146/174). Their placements
  are as on the frontier ladder (WalkAcyclic ⟸ noClosedCycle ⟸ hinge). I checked their signatures, not their proofs.
- For P1 (a): `frontier_link`, `frontier_link_le`, `frontier_link_Z` (FrontierWalk.lean 26/36/43) and
  `desc_meet_prefixed` (SinkKHint.lean 161).
- **New** (`BRIEF/EnvViolFix.lean`, namespace `Mordor.OrbitHeight`, imports `Mordor.EnvLand`):
  - `eq_atom_of_le`, `dip_land`
  - `envViol_fixed_lineFree`, `envViol_fixed_viaLine`, `envViol_fixed_oneLine`, `envViol_fixed_commonLanding`
  - defs `EnvViolFix` and `EnvViolFix2`; `envViolFix_of_2`, `reduceN_of_envViolFix`, `certAtom_of_envViolFix2`
  - def `LineDip` (Bool `strong`); `envViolFix2_of_lineDip`
  - def `LandClosed`; `lc1_of_lineDip0`

## 6. Lead programme P1: EnvViolFix (violators are fixed atoms)

**Candidate (conjectural; the Lean def `EnvViolFix F H`).** For every F in W0, every candidate cut w, every atom c of Z
with c ≤ w and every high y ≤ w: if envNv(c,y) ⊓ w ≤ c, then c is μ-fixed. That is, row c lands at some k with
φ(u_k(c)) = c.

**Conditional payoff (proved in Lean).**
- `reduceN_of_envViolFix`: under NoFix no (c, y) can violate, so the given cut w is an envN atom cut.
- With `certAtom_of_reduceN_IH`, this gives `certAtom_of_envViolFix2`: CertAtom for every map, from EnvViolFix2 for
  every W0 map.

**Proved cases (Lean, all axioms clean).** The key lemma is the **dip**, `dip_land`. If the landing λ(x) of a row x
satisfies λ(x) ⊓ w ≤ c (with w ≥ φ(⊤) and c an atom), then:
- the step before the landing, v = u_{i−1}(x), is high;
- so ⊥ ≠ φ(v) (by ZT) and φ(v) ≤ λ(x) ⊓ w ≤ c, hence φ(v) = c;
- hence c ≤ λ(x) and φ(λ(x)) ≤ λ(x) ⊓ w ≤ c.

Because envNv(c,y) ≥ λ(r) for every relevant row r (`iter_le_envE`), a violation makes some landing dip. Each case
follows:
- **Line-free c** (`envViol_fixed_lineFree`): λ(c) ∉ Z, because λ(c) would otherwise be a line of Z above c. So
  φ(λ(c)) = c.
- **Via a line** (`envViol_fixed_viaLine`): some m ∈ upLines c has λ(m) ⊓ w ≤ c, and λ(m) is not a line of Z above c.
  Then φ(λ(m)) = c, λ(m) is a line, and `exitFixed_of_dom` gives c μ-fixed.
- **One line** (`envViol_fixed_oneLine`): NSL excludes λ(m) = m.
- **Common landing** (`envViol_fixed_commonLanding`).

**Set-aside reversal.** §339 refuted "an F-violator is itself μ-fixed": VFc, bank `s339_violator_notfixed_width_h8`
(cut 29, c 5, y 15, with μ(5) = 1). The old reason was that F(c, y) need not lie above any landing. envNv(c, y) does,
by `iter_le_envE`, so a violation is a dip and a dip is an exit. The mutants in section 8 show that the reason still
applies to F and to F^T.

**Placement.**
- EnvViolFix2 ⟹ EnvViolFix ⟹ ReduceN ⟹ CertAtom, all in Lean.
- LineDip ⟹ EnvViolFix2 (Lean).
- Nothing known implies EnvViolFix except LineDip.
- EnvViolFix is incomparable on file with RN4 and LC1. LC1 sits under LineDip0.

**Testability.** Finitely refutable. The conclusion names c ("c is μ-fixed"). It is not "some μ-fixed atom exists", so
it is not the trap. SAT means a non-fixed violator, i.e. a named counterexample.

**Hypothesis world.**
- W0, NoFix-free, base and non-base alike: Run 1 and Run 2 drop CG, PJ and unboundedness.
- Hypothesis models are violators under ≥ 2 lines of Z (column EVv). They exist on 5/5 width lattices (Run 1), 13/14
  H12/H13 lattices (Run 2; none on #10, which has ≤ 2 height-2 elements over any atom) and 3/3 wide H8 lattices
  (Run 3). Not vacuous.

**Counterexample anatomy (from the Lean cases).** A counterexample must be in the residual EnvViolFix2:
- c is an atom of Z under ≥ 2 lines of Z. One line is excluded by `envViol_fixed_oneLine`.
- No common landing (`envViol_fixed_commonLanding`).
- Every line m above c whose landing dips (λ(m) ⊓ w ≤ c) lands on another line of Z above c.

Two shapes remain:
- **(a) NoDip:** no line's landing dips, yet the meet of their envelopes does.
- **(b) LineChain:** the dipping lines land on lines of Z above c that do not themselves lie under w. A dipping landing
  that is a line m′ ≥ c has m′ ⊓ w = c, so m′ ≰ w.

Smallest coordinates: 2 lines of Z over one atom and a candidate cut of height ≥ 3, so H ≥ 4. The smallest stored
model with an atom of Z under two lines and a candidate cut is the `landmeet` cex (H 5, |L| 15). The anatomy does not
fix the length of the descents. Closed lattices reach 6 height-2 elements over one atom.

**Room reached.** Details in section 8.
- H 8: width 8–10, |L| 28–36, up to 5 height-2 elements over one atom. Every lattice is closed (Run 1).
- H 12/H 13, closed: #2, #4, #11, #12, #13 (width 10–11, up to 6 over one atom).
- H 12/H 13, partial: up to width 13, |L| 59 and 7 over one atom.
- H 8, width 14: #5 closed (|L| 43). #0 (width 13) and #6 (width 14) are partial (Run 3).

**Mode.** Signature inversion (a set shown empty under NoFix, in place of a named cut), together with a set-aside
reversal of §339.

**Limit.**
- EnvViolFix says nothing when violators are fixed. It gives no cut in a model with fixed atoms, so it does not imply
  RN4.
- It covers W0 maps only; `certAtom_of_envViolFix2` needs it for every W0 map.
- It implies ReduceN and may be strictly stronger, so it could fail with more room while ReduceN holds. If it fails, bank the model
  and fall back to "EnvViolFix under NoFix-at-c" variants. Do not fall back to naming a cut.

**Decisive open step: EnvViolFix2** (the residual).
- Suggested route: `LineDip` (strong), proved as two lemmas.
- **(a) NoDip is impossible.** If c is under lines m₁, …, m_k of Z and no λ(m_i) meets w below c, then
  ⋀_i envE(m_i, y) ⊓ w ≰ c.
  - Tool: the two-line staircase D(j, k) = u_j(m₁) ⊓ u_k(m₂) ⊓ w.
  - Since φ ≤ F(m, ·) and φ(·) ≤ φ(⊤) ≤ w, we get φ(D(j,k)) ≤ D(j+1, k+1).
  - At Y = D(J₁, J₂), where J_i is the last index with y ≤ u_{J_i}(m_i), we have y ≤ Y and
    c = φ(y) ≤ φ(Y) ≤ D(J₁+1, J₂+1) ≤ envNv ⊓ w ≤ c. So φ(Y) = c and c ≤ D(J₁+1, J₂+1).
  - Descend diagonally. The measure is (i₁ − j) + (i₂ − k), where i_r is the landing index of m_r; it strictly
    decreases while both coordinates are high.
  - The open part is what happens when one coordinate lands first. One must show that the other row's remaining
    segment pushes D below c, i.e. that the landing dips.
  - Reuse `frontier_link` (FrontierWalk.lean 26): at a high meet u_p(c) ⊓ u_q(c′), φ of it is ≠ ⊥ and lies below
    u_{p+1}(c) ⊓ u_{q+1}(c′). This is exactly the staircase step without ⊓ w. Its hypothesis `hne` is ZT, read
    contrapositively.
  - Also `frontier_link_le`, `frontier_link_Z` (same file) and `desc_meet_prefixed` (SinkKHint.lean 161).
- **(b) LineChain exits.** A dipping line-on-line landing m → m′ (both lines of Z above c, m′ ⊓ w = c) is followed by a
  dipping landing of m′, or by a dipping landing that is not a line above c.
  - The order: the λ-chain of lines of Z above c, strictly progressing because there is no cycle. Samples: chains have
    length ≤ 2 and there are 0 cycles on 4481 chains.
  - Cycle exclusion route: a λ-cycle among lines above c consists of two distinct closed lines sharing atom c (landings
    are closed). `hinge` (WalkHinge.lean 43; hypotheses: closedness of both lines, `hne` above L₀) then gives
    c ≤ φ(T) for every prefixed T above both. `noClosedCycle` (WalkHinge.lean 100) excludes cycles of closed lines
    linked atom to atom under ZT. Whether a λ-cycle among lines above one atom is such a cycle is the first thing to
    check.

## 7. Other programmes

### P2: MaxCut (a maximal cut is clean)

- **Candidate.** In the RN4 world (W0 + non-base + a candidate cut; NoFix dropped), some maximal candidate cut is an
  envN atom cut. A maximal candidate cut is a high coatom of L above φ(⊤).
- **Payoff.** MaxCut ⟹ RN4 trivially, and RN4 ⟹ ReduceN (paper, section 4.2).
- **Placement.** MaxCut ⟹ RN4. Under NoFix, EnvViolFix ⟹ MaxCut.
- **Testability.** Finitely refutable: SAT means every high coatom above φ(⊤) has a named violator.
- **Calibrated mutant AllMax** ("every maximal candidate cut is clean"): refuted, `BRIEF/cex/allmax_refuted.json`
  (|L| 20, H 6, width 6, N 2, branch g; max cuts 12 clean and 18 with violator (1, 10)).
- **Mode.** Inversion at the level of a family: existential over coatoms, no canonical member.
- **Limit.** It still selects a family of cuts, a weak form of the signature. It is the fallback if EnvViolFix fails.
- **Decisive step.** If every coatom above φ(⊤) carries a violator, those violators are fixed atoms (by EnvViolFix if
  it holds). Show that a non-base model cannot have its fixed atoms covering every coatom.
- **Status.** Samples: 236/236 RN4-world pool models have a clean maximal cut; AllMax fails on 8. The exact run is
  Run 4 (section 8).

### P3: Residual decomposition (NoDip, LineChain)

- **Candidates.** (a) NoDip and (b) LineChain-exit, as stated in P1's decisive step.
- **Payoff.** (a) ∧ (b) ⟹ LineDip ⟹ EnvViolFix2. Proof: take a violator in the residual. By (a) some landing dips.
  By (b) follow the line-on-line chain to a dipping landing that is not a line above c, contradicting the residual
  hypothesis.
- **Placement.** Under LineDip.
- **Testability.** (b)'s cycle form ("no λ-cycle among lines of Z above one atom") is finitely refutable and names its
  configuration.
- **Status.** Samples only: 0 cycles and chain length ≤ 2 on the pool (`BRIEF/probes/explore6.py`). There was no exact
  run for (a) or (b) separately. EVR (LineDip itself) has exact runs: section 8.
- **Mode.** Mechanism: a ranking function along a staircase, and a cycle certificate.
- **Limit.** (a) may be false while LineDip holds, if the dip always comes through (b).

## 8. Probe scripts, runs and report lines

### Scripts (in `BRIEF/probes/`)

- `evf36.py`: built from brief run 35's `ks35.py` by `patch36.py`, which asserts that each anchor matches exactly once.
  Columns:
  - EVv (hypothesis): W0 and some envN violator at a candidate cut under ≥ 2 lines of Z.
  - EVR: some envN violator under lines of Z, none of whose landings dips without being a line above c. SAT = LineDip
    fails.
  - EVF: some envN violator that is not μ-fixed. SAT = EnvViolFix fails.
  - EVT (calibrated mutant): an F^T violator under ≥ 2 lines that is not μ-fixed.
  - EVM (calibration, VFc): an F violator that is not μ-fixed.
  - EVF2: a violator under ≥ 2 lines, in the residual, not μ-fixed. EVF SAT ⟺ EVF2 SAT by `envViolFix_of_2`.
  - MXC: RN4 world, and every maximal candidate cut has an envN violator. SAT = MaxCut fails.
  - AMX (mutant): RN4 world, and some maximal candidate cut has one. SAT = AllMax fails.

  Encoding in words:
  - envE(x, y) is encoded through ks35's exact-descent literals. It is the meet of u_{j+1}(x) over the j with
    y ≤ u_j(x), as the ideal "u ≤ envE iff u ≤ u_{j+1} for every such j".
  - envN(c, y) is the meet over the lines of Z above c, or envE(c, y) if there is none.
  - A violator is "every u ≤ envN(c,y) ⊓ w lies below c".
  - "Not μ-fixed" is "λ(c) ∈ Z, or φ(λ(c)) ≠ c" on c's exact descent.

  `check()` recomputes every column from the full table by definition. It is used to replay every SAT model.
- `evfsplit.py`: per-lattice driver for slow corpora (`only K`). It encodes EVv, EVT and EVF2 once. It solves EVv and
  EVT with a time limit, then EVF2 separately for each high w ≠ ⊤ (assumption `evf2w(w)`; the guard adds φ(⊤) ≤ w),
  with the limits cutlim, budget and Timer+interrupt. Each SAT is asserted through `check`. The verdict is UNSAT only
  if every w is UNSAT.
- `replay36.py`: definitional replay of all columns on stored models. Samples only.
- `envlib.py`: independent plain-Python definitions (cuts, envE, envN, violators, μ-fixed, RN4 world).
- `explore1–6.py`, `show.py`: samples analyses. `mkcex.py` writes the cex after a definitional re-check.
- Copies, unchanged: `ks35.py`, `cutlib.py`, `replay35.py`, `pool.py`, `ks_probe.py`, `ks35lc.py`, `lcsplit.py`.

### Bank replay (step 1, samples)

- `replay36.py` on all 144 bank models (`BRIEF/runs/bank_all.json`): EVF 0, EVR 0, MXC 0. Calibration: EVv 5, EVT 4,
  EVM 9 (VFc's bank model included), AMX 2.
- On the 786-model W0 pool: EVF 0, EVR 0, MXC 0; EVv 23, EVT 37, EVM 89, AMX 8.
- All 182 stored envN violator pairs are μ-fixed. Each one is covered by a proved Lean case (lineFree 20, viaLine with
  1/2/3/4 lines 38/89/33/2). The residual count is 0.

### Runs (exact; budget 5)

The commands are in `BRIEF/runs/runs.txt`.
- Every SAT model was asserted by `evf36.check` at solve time, and then replayed by the independent plain-Python
  definitions in `BRIEF/probes/replay_env.py` (envlib): Run 1 10/10 EVv and EVT (the 5 EVM models only through
  evf36.check), Run 2 27/27, Run 3 6/6, Run 5 8/8, Run 4 2/2 (envlib rn4world plus max cuts). All agree.
- Room coordinates: height-2 elements above one atom (the "lines over an atom" bound) are listed per lattice.

| Run | Programme | Corpus | Per-lattice result |
|---|---|---|---|
| 1 | P1 EVF, EVR (lead) | `planted 8 7 11 8 3 maxn 40`: #1 (32, H8, w8, 3), #2 (28, w8, 3), #3 (33, w10, 4), #4 (36, w10, 5), #7 (36, w9, 5) | EVv SAT 5/5; **EVR 0/5** (17–144 s); **EVF 0/5** (13–109 s); EVT SAT 5/5; EVM SAT 5/5 |
| 2 | P1 EVF2 per cut (lead) | `file hits.json hits2.json s281.json push.json`, 14 lattices, H12/H13 | see the table below |
| 3 | P1 EVF2 per cut (lead) | `planted 8 7 11 8 3` without maxn: #0 (49, H8, w13, 7), #5 (43, w14, 6), #6 (59, w14, 7) | EVv 3/3, EVT 3/3. EVF2: #5 **UNSAT 20/20**; #0 23/28 UNSAT, 3 timed out, 2 not reached; #6 9/36 UNSAT, 6 timed out, 21 not reached; **no SAT** |
| 4 | P2 MXC (MaxCut) | `planted 8 7 11 8 3 maxn 40 noCG`, same 5 lattices as Run 1 | **MXC 0/5** (2–71 s); AMX SAT on #1, #7 (2/5), UNSAT on #2, #3, #4 |
| 5 | P1 EVF2, re-solve of Run 2's open cuts | H12 #3 (5 cuts, 108 s each), #7 (4 cuts, 135 s), #0 (2 cuts, 270 s), #12 (1 cut, 540 s) | #3 0/5 (all timed out); #7 1/4 UNSAT (cut 48); #0 1/2 UNSAT (cut 45; 44 timed out at 270 s); **#12 1/1 UNSAT (cut 39, 178 s), which closes #12**; no SAT |

Run 2 per lattice. "cuts" are all high w ≠ ⊤; the guard adds φ(⊤) ≤ w, so a cut with no candidate-cut model is UNSAT.

| # | n = size of L | H | width | ≤ lines/atom | EVv | EVT | EVF2: UNSAT / cuts (timed out, not reached) |
|---|---|---|---|---|---|---|---|
| 0 | 47 | 12 | 11 | 5 | SAT | SAT | 28/30 (2, 0); Run 5 +1, so 29/30 |
| 1 | 46 | 12 | 11 | 7 | SAT | SAT | 21/28 (3, 4) |
| 2 | 44 | 12 | 11 | 6 | SAT | SAT | **29/29** |
| 3 | 48 | 12 | 11 | 5 | SAT | SAT | 23/28 (4, 1) |
| 4 | 40 | 12 | 10 | 4 | SAT | SAT | **26/26** |
| 5 | 59 | 12 | 11 | 4 | SAT | SAT | 6/43 (8, 29) |
| 6 | 49 | 12 | 13 | 5 | SAT | SAT | 25/28 (3, 0) |
| 7 | 50 | 12 | 13 | 5 | SAT | SAT | 27/31 (4, 0); Run 5 +1 |
| 8 | 51 | 12 | 13 | 5 | SAT | SAT | 27/33 (3, 3) |
| 9 | 52 | 12 | 13 | 6 | SAT | SAT | 26/32 (4, 2) |
| 10 | 41 | 13 | 10 | 2 | **unsat** | SAT | 29/29 (silent: no hypothesis model) |
| 11 | 42 | 13 | 10 | 5 | SAT | SAT | **32/32** |
| 12 | 42 | 13 | 10 | 4 | SAT | SAT | 26/27 (1, 0); Run 5 +1, so **27/27** |
| 13 | 42 | 13 | 10 | 4 | SAT | SAT | **32/32** |

Totals after Run 5: 428 cuts, 360 UNSAT, 0 SAT; the rest timed out or were not reached. Fully closed: #2, #4, #11, #12, #13.

### Report lines

Each line has the form: `candidate | corpus (exact | samples) | quantifier, SAT meaning | hypothesis models |
candidate failures | mutant failures -> verdict`.

```
EVF (P1, lead) | planted 8 7 11 8 3 maxn 40 (exact, Run 1) | exists candidate cut w, atom c of Z, high y <= w with
  envN(c,y) ^ w <= c and c NOT mu-fixed; SAT = EnvViolFix fails | EVv 5/5 | 0/5 | EVT (F^T, calibrated) 5/5,
  EVM (F, VFc) 5/5 -> holds with power. Room: |L| 28-36, H 8, width 8-10, <= 5 lines/atom.

EVF2 per cut (P1) | file hits hits2 s281 push (exact, Run 2 + Run 5) | per high w != top: exists c, y envN violator at
  w (w a candidate cut), >= 2 lines of Z over c, residual, c not mu-fixed; SAT = EnvViolFix fails at w
  | EVv 13/14 (#10 none) | 0 SAT anywhere; UNSAT on every cut of #2, #4, #11, #12, #13
  | EVT 14/14 -> holds with power on #2, #4, #11, #12, #13 (|L| 44/40/42/42/42, H 12/12/13/13/13, width
  11/10/10/10/10, <= 6/4/5/4/4 lines/atom); PARTIAL (no failure among the cuts solved) on #0 #1 #3 #5 #6 #7 #8 #9;
  silent on #10.

EVF2 per cut (P1) | planted 8 7 11 8 3 without maxn, #0 #5 #6 (exact, Run 3) | as above | EVv 3/3 | 0 SAT; #5 UNSAT
  20/20; #0 23/28 and #6 9/36 PARTIAL | EVT 3/3 -> holds with power on #5 (|L| 43, H 8, width 14, <= 6 lines/atom);
  PARTIAL on #0 (width 13), #6 (width 14).

EVR = LineDip, strong (P1 decisive step / P3) | planted 8 7 11 8 3 maxn 40 (exact, Run 1) | exists envN violator under
  lines of Z with no dipping non-line landing; SAT = LineDip fails | EVv 5/5 | 0/5 | no own mutant: EVT/EVM are
  mutants of EVF, which LineDip implies (Lean). Power is borrowed -> holds, weak power; a calibrated LineDip mutant
  (e.g. LineDip with F^T envelopes) is owed. Not run at H12.

MXC = MaxCut (P2) | planted 8 7 11 8 3 maxn 40 noCG (exact, Run 4) | exists RN4-world model (W0, non-base, a candidate
  cut; NoFix dropped) in which EVERY maximal candidate cut has an envN violator; SAT = MaxCut fails | world models
  witnessed on #1, #7 (by AMX SAT); not established on #2, #3, #4 in this run | 0/5 | AMX (AllMax, refuted relative)
  2/5 -> holds with power on #1, #7 (|L| 32/36, H 8, width 8/9); silent on #2, #3, #4.

LambdaCycle among lines of Z over one atom (P3 (b)) | pool_w0.json, 786 models (samples only) | exists atom c and a
  lambda-cycle of lines of Z above c | - | 0 cycles; chains of length <= 2 (359 of length 2) | none -> samples only,
  not evidence.
```

### Pushes owed (P1 is provisional)

- **Second encoding (worker).** EVF/EVF2 in the worker's ks_probe style, written from the Lean def `EnvViolFix`.
- **Close the PARTIAL H12 lattices.** In particular:
  - #1, which has the most lines per atom (7);
  - #3 and #7, the RN4-hypothesis lattices;
  - #5 (s281, |L| 59).

  The open cuts are always the highest ones (rank just below ⊤). A per-cut encoding (restricting the encoding to one
  w) should help.
- **Width 13–14 at H8.** Close #0 and #6 of `planted 8 7 11 8 3`.
- **Lines per atom ≥ 7 on a fully closed lattice.** The largest on a closed lattice is 6.
- **EVR (LineDip) at H12 with a calibrated mutant.** This also discharges LC1 there (frontier correction 9).
- **MXC on #2, #3, #4** with a world column (ks35 RTCn or RN4 SAT witnesses the world).

## 9. Already failed (do not repeat)

- **Naming the cut (§341):**
  - Λ = φ(⊤) ∨ ⋁λ(x) is not always a candidate cut (LJt SAT on H12 #2, #5, #6, #7).
  - PT ("else φ(⊤)") was refuted: `s341_phitop_notcut_h12`.
  - The least landing-closed element above φ(⊤) can be ⊤.
  - LC2 was refuted: `s341_noclosedcut_h12`.
- **Raising to the wrong map (§340):**
  - RDAc (cuts of F) was refuted at 4/14 H12 and at H8.
  - RTC (F^T): `s340_rtc_ft_planted_h8`.
  - RN5 (line-free atoms unenveloped): `s340_rn5_lineenv_h12_l3`, `_l5`.
- **"An F-violator is itself μ-fixed" (VFc, §339):** `s339_violator_notfixed_width_h8`. It is repaired only for envN.
- **New this run:**
  - LandMeet (the landing-only form of EVF2: "the meet of the landings of the ≥ 2 lines of Z above c with w lies below
    c ⟹ c is μ-fixed") is refuted. In the cex, c is not μ-fixed and is no envN violator: EnvViolFix needs the envelope
    at y, not the landings. See `BRIEF/cex/landmeet_refuted.json` (|L| 15, H 5, width 5, N 2, branch b; c 5, lines [8, 9],
    landings [9, 1], cuts [11, 13]).
  - AllMax is refuted: `BRIEF/cex/allmax_refuted.json`.
  - RN4 without non-base is refuted: `BRIEF/cex/rn4_nonbase_needed.json`.
  - EVT (F^T violator fixed) is refuted: `BRIEF/cex/evt_mutant_width_h8.json` (|L| 28, H 8, width 8, N 2, branch g;
    F^T violator (24, 3, 15) under 2 lines, not fixed; the only envN violators are by the fixed atom 1).
- **Samples (not evidence):**
  - φ(⊤) is clean fails 7/236 and some minimal cut is clean fails 7/236 in the RN4 world.
  - The clean cuts are not meet-closed (4 failures). They are join-closed on all 771 samples, unprobed.
  - In the W0-with-cut world one model (#165, N 1) has no clean cut. Its violators are fixed, as EnvViolFix predicts.

## 10. Hard constraints

- **Sharpness.** The same statement for F or F^T in place of envN is false. EVT is SAT on every lattice searched (5/5
  in Run 1, 14/14 in Run 2, 3/3 in Run 3), and EVM on 5/5 in Run 1. EnvViolFix must use `iter_le_envE`, i.e. that envNv lies above the landings of the relevant rows.
- RN4 without non-base is false (cex above). Any cut-existence statement must exclude base worlds; EnvViolFix does not
  need to.
- ZT is used in `dip_land`. Tb at Z rows (`land_not_le_row`) and NSL are used in the one-line and common cases.
- The testability trap applies: never test "some μ-fixed atom exists".
- Design rule on file: the IH of ReduceN is available but has never been used. Neither RN4 nor EnvViolFix uses it.

## 11. Formalization order

1. `BRIEF/EnvViolFix.lean` as is. It compiles, with clean axioms. Move it into `lean/Mordor/` next to EnvLand.lean.
2. RN4 ⟹ ReduceN without the IH (section 4.2): one theorem that dispatches the five base branches to the named base
   theorems.
3. LineDip (b): λ-cycle exclusion among lines of Z above one atom, via hinge / `noClosedCycle`.
4. LineDip (a): the staircase lemma, smallest case first (exactly two lines of Z above c).
5. `envViolFix2_of_lineDip` then closes CertAtom through `certAtom_of_envViolFix2`. No sorry, no new axioms.

## 12. Expected report (worker)

- One verdict per programme, in the skill's verdict taxonomy (proves / conditional lemma / normal form / new
  conjecture / provisional / collapses / restatement / refuted / untestable / vacuous).
- **P1:** re-run EVF/EVF2 in an independent encoding first. Use the worker's ks_probe style ideal encoding of envN,
  not evf36. Push the open dimensions in section 8 ("pushes owed"). Then the verdict: `conditional lemma` (the payoff
  is already in Lean), plus `provisional`, or `pushed` / `new conjecture` once two encodings agree with room, or
  `refuted` with a banked model.
- **P2:** `provisional` or `refuted`.
- **P3:** `needs direct proof`. Report the cycle column if run.
- Ladder updates:
  - `reduceN_of_envViolFix` and `lc1_of_lineDip0` as rungs.
  - RN4 ⟹ ReduceN with the IH removed.
  - "W0 + NSL" replaced by W0 everywhere.

## 13. Frontier corrections

1. **NSL is not a hypothesis on top of W0.** `w0_facts` (IntervalCut.lean) derives NSL from W0. "W0 + NSL" in the
   statements of RN4 and LC1 (frontier ladder §340/§341 entries, line 260) is W0. The `nsl` guard of ks35/evf36 is
   implied by `w0`.

2. **"Violators need not be μ-fixed" holds only for F and F^T.** §339's VFc (`s339_violator_notfixed_width_h8`) and the
   new `BRIEF/cex/evt_mutant_width_h8.json` refute it for F-violators and F^T-violators. For envN violators it is proved
   in every case except EnvViolFix2's residual (`BRIEF/EnvViolFix.lean`). No exact run found a counterexample, and every
   one of the 182 stored violator pairs is covered. Record it as a set-aside choice reopened by the raise.

3. **EnvLand anatomy, frontier lines 249–251.** The entry reads "line-free with λ(c) ≰ w, or under one line m with
   λ(m) ≰ w, or under ≥ 2 lines". That is true but misses the point. By `dip_land`, a line-free or one-line envN
   violator IS the μ-fixed atom (`envViol_fixed_lineFree`, `envViol_fixed_oneLine`). So is a violator under lines with
   one common landing (`envViol_fixed_commonLanding`), and so is any violator with a line whose landing dips and is not
   a line above c (`envViol_fixed_viaLine`).

4. **The open case of LC1 / EnvLand (lines 268–270)** is recorded as "landings share no lower bound outside c". The
   exact residual is EnvViolFix2's hypothesis: under lines of Z, every dipping landing is itself a line of Z above c.
   - LC1 ⟸ LineDip0 is in Lean (`lc1_of_lineDip0`). LC1 should be placed under LineDip0 on the ladder, not left as a
     free-standing "new conjecture".
   - The landing-meet formulation is refuted as a criterion (`BRIEF/cex/landmeet_refuted.json`).

5. **RN4's placement is missing.**
   - RN4 ⟹ ReduceN without the IH (paper; every base branch is closed by a named Lean theorem, section 4.2). The IH is
     idle in both RN4 and EnvViolFix.
   - RN4's non-base hypothesis is needed: without it RN4 is refuted by `BRIEF/cex/rn4_nonbase_needed.json` (|L| 10, H 4,
     N 1; the only violator is the fixed atom).
   - The ladder should also list `reduceN_of_envViolFix` (EnvViolFix ⟹ ReduceN, no IH, no non-base).

6. **Stale header.** The header (line 4) gives "Lean: lean/Mordor/LateParent.lean, section `Landing`" as the Lean
   location. Route C lives in `IntervalCut.lean`, `RaiseLift.lean` and `EnvLand.lean` (plus `LineCert.lean`,
   `ReflectW0N.lean`, `ReflectCases.lean`). Line 273 still says "now best attacked as RN4 / LJ", but LJ was abandoned
   in §341 (line 256).

7. **Parallelism contradiction.** The frontier's corpora section (line 781) says "run at most 2 jobs in parallel". The
   log's §340 audit (26-v3.7.md line 22839) says "up to 4 parallel jobs". This brief ran 4 at a time on 4 cores without
   memory trouble at |L| ≤ 59. Keep one statement.

8. **The room vector lacks two dimensions** that EnvViolFix's anatomy (and LC1's) depends on:
   - lines of Z over one atom (lattice bound: height-2 elements above one atom);
   - line-on-line landings above a shared atom (λ-chains among lines of Z above c).

   Reached values (lattice bound):
   - width corpus: 3–5 within maxn 40, 6–7 at |L| 43–59;
   - H12/H13 corpus: 2–7;
   - lpath 11 3 9 8 7: 3–6;
   - k5 planted 8 4 9 8 5: 2–5.

   λ-chains: length ≤ 2 and no cycle on the 786-model pool (samples).

9. **LC1 at H12 #3–#13 is still owed.** EVF2 does not imply LC1. Only LineDip0 (column EVR, not run at H12) would
   cover it.

10. **Width of the width corpus.** The room vector says "width corpus planted 8 7 11 8 3 maxn 40: 8–10". Without
    maxn, the same corpus has lattices #0, #5, #6 of width 13, 14, 14 (|L| 49, 43, 59). They are reachable by the
    per-cut driver (Run 3). That is the corpora's largest width at H8.
