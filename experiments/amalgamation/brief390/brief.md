# Brief run 54: RegionJoinTop(2): the atom triangle is where the gluing lives

## 1. Repository and pin

- **Repository.** `/home/user/mordor` (kaol/mordor), pinned at `e236a2c` ("§34.3z³⁸⁹ direct round: no run-position
  localization of RegionJoinTop's region HT"). The pin was confirmed with `git log --oneline -1`. No tracked file was
  edited.
- **What this brief wrote.** Everything is in `experiments/amalgamation/brief390/`:
  - `brief.md`;
  - `TwoAtom390.lean`;
  - `probes/`: `lat390.py`, `vrf392.py`, `replay390.py`, `anat390.py`, `atomflat390.py`, `bankcand390.py`,
    `junc390.py`, `tri390.py`, `absorb390.py`, `cc401.py`;
  - `cex/`: three refuting models;
  - `runs/`: logs.
- **Lean.** `TwoAtom390.lean` compiles against the built `Mordor` library with
  `cd lean && lake env lean ../experiments/amalgamation/brief390/TwoAtom390.lean`.
  - No sorry, no axiom, no native_decide or bv_decide.
  - `#print axioms` gives only `propext, Classical.choice, Quot.sound` for every theorem (log
    `runs/lean_TwoAtom390.txt`, exit 0).

## 2. Mission

Stop choosing which HT instances to consume and which bound to conclude about, and localize the configuration instead.
The configuration is the change-free atom triangle (three atoms, one run per atom, three junctions t_i ⊔ t_j ≤ u),
where every one-class localization of RegionJoinTop fails. Prove RegionJoinTop there from region HT alone, the
two-atom configurations being dispatched by proof (no change edge) and by exact search (with change edges).

## 3. Frontier

### 3.1 Definitions (k = 2)

- **Lattice and map.** A complete lattice with `NoChain α (H+1)` and rank h = `height H`. F is monotone in both
  arguments. A point B is **high** when h B ≥ 4.
- **Lines and rows.** λ_q is the first point of height ≤ 3 on (F q)^i ⊤. A **row** is a height-2 point q with q < λ_q.
- **Edges.** c → e iff e ≠ c, e ≤ λ_c and λ_e ≠ λ_c; then λ_c = c ⊔ e has height 3 (`line_eq_sup`, ExitUp.lean).
- **S and J.** S is a nonempty successor-closed set of rows. J = ⋁_{c∈S} λ_c = ⋁_{c∈S} c.
- **Hub.** u = F(⊥,⊤). **HU_0**: ¬F(⊥,B) ≤ ⊥ at every high B.
- **Trace atoms.** Atoms t ≤ u lying below a row of S. An edge (c,e,t) with t ≤ c ⊓ e is **trace-meet**; c ⊓ e ⊓ u = ⊥
  makes it a **change edge**. An edge carries at most one atom, since h(c ⊓ e) ≤ 1.
- **Regions.** U_ce(t) = `hingeTop F t λ_c λ_e` is the least F_t-prefixed T ≥ λ_c ⊔ λ_e. **Region HT at (c,e,t)**: no pin
  F(t,B) ≤ t at high B with λ_c ≤ B ≤ U_ce(t).
- **Runs.** (c,e,t) is **carried** if some S-edge p → c has t ≤ p, and is a **run head** otherwise.
- **Bounds.** T_joint is the least T ≥ J that is F_t-prefixed for every trace atom. T_u is the least T ≥ J with
  F(u,T) ≤ T. T_joint ≤ T_u, because t ≤ u.
- **Junction.** A row whose in-edge carries t and out-edge carries t' ≠ t. Such a row equals t ⊔ t' (`junction_eq_sup`).
- **Atom triangle.** A minimal successor-closed S (a chordless cycle) with no change edge whose edges carry exactly
  three atoms.

### 3.2 Established results used (checked at source)

- **HingeRegion.lean.**
  - `hingeTop`.
  - `hingeK_gen_U`, `hingeK_U`: for an edge p → c over s with region HT on [λ_p, hingeTop s λ_p λ_c], c ≤ F(s,T) ⊔ s at
    every F_s-prefixed T ≥ λ_p ⊔ λ_c. The region read is the one of the edge **into** c.
  - `noClosedCycleK_region`, `noCycleK_cover_region`.
  - `hubHinge_region`, `jointPrefixTop_of_joinTop`, `hubPrefixTop_of_jointPrefixTop`.
  - `edge_le_hubImage_region`.
  - `fullU_of_certified_region`: its `hPT` argument is HubPrefixTop for S.
- **TightPoly.lean.** `land_capture_row`: s ≤ x, c ≤ λ_x and A ≤ F(s,A) ⊔ c give A ≤ λ_x.
- **TraceClose.lean.** `changeLine_flat_land`, `hubPrefixTop_of_joinTop`, `fullU_of_certified`.
- **Hub.lean.** `pin_eq_botImage`, `prefixed_of_hub_le`, `hub_meet`.
- **HubSplit.lean.** `topBandA2_of_fullU_resLine`, `c1World_of_fullU_resLine`.
- **Height lemmas.** `eq_of_le_of_height_ge` (LateParent.lean), `height_strictMono` (GapPotential.lean).
- **New, proved here** (TwoAtom390.lean, namespace `Mordor.OrbitHeight`):
  - `junction_eq_sup`: a height-k point above two distinct points of height k−1 is their join.
  - `per_mul`, `per_mod`: periodicity helpers.
  - `noCycleK_twoAtom_region`: no cycle whose every edge meet contains s₁ or s₂, with region HT at s₁ and s₂ only, and
    no world.
  - `noCycleK_twoAtom_region_land`: its landing form.
  - `runCover_region`: the run-local identity P ≤ F(s,P) ⊔ c₀ ⊔ λ_{c_m}, where P is the least F_s-prefixed bound of a
    run's lines.
  - `certCover_region`: for any x, P_x ≤ F(x,P_x) ⊔ x ⊔ D, where P_x is the least F_x-prefixed bound of all lines. It
    needs every row to be below D or the target of a region-clean edge over an atom ≤ x.

### 3.3 Open targets (exact)

- **RegionJoinTop(2)** (JTMU): HU_0 ∧ region HT at every trace-meet edge of S ⟹ J = ⊤.
- **RegionHubPrefixTop(2)** (RHP): the same hypothesis ⟹ T_u = ⊤. This is what the chain reads:
  - JTMU ⟹ RHP by `hubPrefixTop_of_joinTop`;
  - RHP together with `hcert` (ChangeRowW) ⟹ TraceFullU by `fullU_of_certified_region`.

## 4. Failure signature (recomputed)

The worker's signature is right, but only half of it: every route consumes one class of HT instances that it names
in advance. The other half is that every route of §386–§389 also keeps one fixed conclusion, J = ⊤, and argues over
an arbitrary S. Three things the bank and this brief's runs add:

- **Most localization counterexamples refute only the J-form.** The replay is over minimal successor-closed sets
  (`runs/replay390_all.txt`, `runs/bankcand390.txt`; samples):

  | Model (minimal set) | refutes (J-form) | J | T_joint | T_u | ⊤ |
  |---|---|---|---|---|---|
  | s386_jt4 [11,15,23,20,21] | JT4, RGO | 61 | 61 | 62 | 62 |
  | s386_jte [11,14,15,17,13] | JTE, JTX, JTLJ, RGM, RGC, RGH | 57 | 62 | 62 | 62 |
  | s387_jtmb [11,14,15,17,13] | JTMb | 62 | 67 | 67 | 67 |
  | s389_rgs [14,15,16,24,22,19] | RGS | 66 | 66 | 67 | 67 |
  | s381_targetpin_cc [20,23,21] (one atom) | RGH, RGC, RGD, JTMb in hub form | 53 | 61 | 61 | 62 |
  | s378_edgejoinbridge (stored S) | RGN in hub form | 61 | 61 | 61 | 62 |
  | **b390_rgsh** [14,15,18,24,20,19] (new, R1) | RGS, RGSJ, **RGSH** (hub form) | 66 | 66 | 66 | 67 |

- **Moving the conclusion to T_u is not enough.** The natural hub-form survivor, carried-only region HT ⟹ T_u = ⊤
  (RGSH), is refuted by exact search on #14 (R1). The refuting model is a change-free atom triangle with pins exactly at
  the three run heads.
- **Every localization fails on the triangle.** Both carried-only counterexamples (s389_rgs, b390_rgsh) are
  change-free atom triangles with pins at the three heads. The HingeGlue counterexample (s388_hingeglue, width 23) is a
  change-free triangle [8,19,18,20,16,12] with atoms 3,4,6, HO everywhere, and pins at one head and one carried edge.
  So within one configuration both of the following fail:
  - dropping the head regions (T_u < ⊤);
  - keeping every hinge output but dropping a carried region instance (J = T_u < ⊤).

**Inversion.** Do not localize the hypothesis and do not move the conclusion. Localize the configuration. The
two-atom configurations need no gluing:
- change-free: proved by the label/junction argument;
- with change edges: TA2, exact on #14.

The smallest configuration that needs gluing is the triangle. There the junction structure is rigid: one run per atom,
three junctions, all ≤ u. A proof must consume region HT on all six-or-more edges of the triangle, heads and carried
alike, beyond their outputs.

## 5. Ladder audit

The chain, re-derived from source:
- C1(world) at k = 2 ⟸ FullU(2) ∧ ResLine(2) [`c1World_of_fullU_resLine`, `topBandA2_of_fullU_resLine`].
- FullU ⟸ TraceFullU under HU_1: `noCycleK_cover_hu` gives no cycle above an atom.
- TraceFullU ⟸ HubPrefixTop ∧ hcert [`fullU_of_certified`, region form `fullU_of_certified_region`].
- HubPrefixTop ⟸ JointPrefixTop ⟸ JoinTop [`hubPrefixTop_of_jointPrefixTop`, `jointPrefixTop_of_joinTop`,
  `hubPrefixTop_of_joinTop`].

- **A1. Missing rung RHP.** The rung below TraceFullU that is actually read is RegionHubPrefixTop(2).
  - Placement: JTMU ⟹ RHP [`hubPrefixTop_of_joinTop`]; RHP ∧ hcert ⟹ TraceFullU [`fullU_of_certified_region`].
  - Brief 388 already noted that J = ⊤ is stronger than needed. This audit adds three points:
    - The hub forms of JT4, JTE/JTX/JTLJ, RGO and RGM are not refuted by their banked models.
    - RGS-hub (RGSH) is refuted, by b390_rgsh.
    - The joint form under carried-only HT is refuted by s389_rgs (T_joint = 66 < 67).
- **A2. JTMU's #14 evidence does not separate it from HingeGlue.** R2: HGL (HU_0 ∧ HO ⟹ J = ⊤) is unsat on #14
  (5091 s), yet HGL is refuted at width 23 (s388_hingeglue).
  - Region HT implies HO (`hingeK_U`), so JTMU ⟹ HGL's hypothesis.
  - Hence every JTMU unsat run on #14 is implied by HGL's unsat run there. #14 has no room for HingeGlue's
    counterexample shape.
  - JTMU's mutants on file are:
    - JTMUe, SAT only on the fixed models s386_jte and s387_jtmb;
    - HU_0-dropped relatives, which are world-dropping mutants.
  - **New calibration.** RGSH and NCS (carried-only), refuted by search on #14, are the first search-calibrated mutants
    of JTMU there.
  - So on #14 JTMU holds with power against head-dropping, but not in the HO direction. HGL on #18 has not been run.
- **A3. New proved rungs.**
  - `noCycleK_twoAtom_region`: region HT alone excludes every change-free cycle with ≤ 2 edge atoms. With the WLOG step
    (JTMU's hypothesis passes to successor-closed subsets; J and T_u are monotone in S), a JTMU counterexample contains
    a minimal one with a change edge or ≥ 3 edge atoms.
  - `runCover_region` and `certCover_region`: the run-local and junction identities (Programme A).
- **A4. Pointless proved rungs** for this target (names checked at the pin):
  - `bTop_eq_top_of_joinTop` (BiFixed.lean), because DualAB is not needed;
  - `ejb_of_hubBridge2` (Hub.lean), because HubBridge is R;
  - `top_mem_two_of_botDescFull` (BiFixed.lean), because LimitWitness is R;
  - `noCycleK_world_of_meetCycle` (MeetCycle.lean), `noCycleK_world_of_mcc`, `noCycleK_world_of_lmcc`
    (MeetCycleMin.lean), `noCycleK_world_of_edge` (EdgeCycle.lean), because their hypotheses are R.
  - `jointPrefixTop_of_joinTop` remains a pass-through only. Under carried-only HT the JointPrefixTop level is refuted
    (s389_rgs), so no partial-hypothesis route can stop there.
- **A5. Disguised-target check.**
  - The lead (TriangleRegion, NC3) is not a restatement of JTMU.
    - It restricts the configuration to change-free sets with ≤ 3 atoms and drops HU_0.
    - It is incomparable with JTMU. It implies JTMU on such sets and proves nothing about other sets.
    - Its hypothesis has 9 stored minimal models (bank; all with J = ⊤).
  - TA2 has no J clause, so it is not JTMU restated.

## 6. Reuse

| Need | Lemma (file) |
|---|---|
| hinge output at a bound | `hingeK_U`, `hingeK_gen_U` (HingeRegion.lean) |
| one-atom contradiction | `noClosedCycleK_region`, `noCycleK_cover_region` (HingeRegion.lean) |
| capture | `land_capture_row` (TightPoly.lean) |
| hub to TraceFullU | `fullU_of_certified_region` (HingeRegion.lean), `fullU_of_certified` (TraceClose.lean) |
| hub hinge outputs | `hubHinge_region` (HingeRegion.lean), `hub_meet`, `pin_eq_botImage`, `prefixed_of_hub_le` (Hub.lean) |
| change lines flat | `changeLine_flat_land` (TraceClose.lean) |
| heights | `eq_of_le_of_height_ge` (LateParent.lean), `height_strictMono` (GapPotential.lean), `line_eq_sup` (ExitUp.lean) |
| junctions, two atoms, run and junction cover | `junction_eq_sup`, `noCycleK_twoAtom_region(_land)`, `runCover_region`, `certCover_region` (brief390/TwoAtom390.lean) |

## 7. Lead programme A: TriangleRegion(2)

### Candidate lemma (conjectural)

**TriangleRegion(2)** (NC3), with no world hypothesis. k = 2, any monotone F. Let S be a nonempty successor-closed
set of rows with no change edge whose trace-meet edges carry at most three atoms. Assume region HT at every edge
(c,e,t) of S. Then J = ⊤.

- By minimality and `noCycleK_twoAtom_region`, the only open case is the atom triangle: a chordless change-free cycle
  carrying exactly three atoms t₁, t₂, t₃ ≤ u.
- HU_0 is not assumed. R5 shows it is not needed on #14 (exact, one encoding).
- It is needed at four atoms: the 4-atom square of §10 refutes the same statement with "≤ 4 atoms".
- The weaker hub form, which suffices for the chain, has conclusion T_u = ⊤.

### Structure of the configuration (paper; the Lean pieces are in place)

- **Junction rows.** In a change-free cycle every edge carries an atom. Where the label changes from t to t', the row
  is t ⊔ t' (`junction_eq_sup`). Distinct junction rows therefore carry distinct unordered pairs: two junctions over
  the same pair are the same row, and the cycle is injective.
- **Runs form a closed trail.** The cyclic sequence of runs is a closed trail in the complete graph on the edge atoms,
  with no unordered pair used twice.
  - With ≤ 2 atoms such a trail is empty, so all labels are equal, and `noClosedCycleK_region` applies. This is
    `noCycleK_twoAtom_region`.
  - With exactly 3 atoms the only closed trail is the triangle. So there is exactly one run per atom: R_i from
    j_{i−1,i} to j_{i,i+1}, with j_{a,b} = t_a ⊔ t_b ≤ u.
  - The head of R_i is its first edge. Every later edge of R_i is carried.
- **Stored triangles.**
  - 9 hypothesis models, all with J = ⊤: s375_topband_mutant, s376_linebridge, s376_lineflat, s376_linefull,
    s377_dualab_bcn (#18 and #14), s380_bareisolation, s380_highfull, s380_talljoin (`runs/tri390.txt`).
  - The three localization counterexamples s389_rgs, b390_rgsh and s388_hingeglue are triangles too, with runs of length
    2 (6-cycles).

### Conditional payoff (proof)

- TriangleRegion and `noCycleK_twoAtom_region` together prove JTMU for every S having a change-free minimal subset with
  ≤ 3 edge atoms. Monotonicity: a counterexample S contains a minimal counterexample S', and the hypothesis passes to
  S'.
- This is a multi-atom special case of RegionJoinTop(2), the case the commission values most. In the hub form it gives
  RHP on those S, hence TraceFullU via `fullU_of_certified_region` with hcert.
- Together with TA2 (Programme B), the open remainder of JTMU is:
  - change-free cycles with ≥ 4 atoms;
  - cycles with change edges and ≥ 3 atoms.

### Placement

- NC3 implies JTMU restricted to change-free sets with ≤ 3 atoms. It has the same conclusion and a weaker hypothesis
  there, since HU_0 is dropped.
- It is not implied by JTMU, because the world is dropped.
- It implies RHP on those sets, which is what `fullU_of_certified_region` consumes.
- Its HU_0 form ("TriangleRegion with HU_0") is implied by JTMU, so it inherits JTMU's runs (report line A3).
- Nearest refuted relatives, all of them triangles:
  - carried-only HT with the hub conclusion: b390_rgsh, found by exact search on #14 (R1);
  - the same with the J conclusion: s389_rgs, found by exact search on #14 (ej392, §389);
  - all hinge outputs HO with HU_0 (HingeGlue): s388_hingeglue, width 23.

### Testability, world, anatomy, room

- **Testability:** finitely refutable.
- **World:** none. Atom triangles with region HT exist on #18 (s376_*, s377_dualab_bcn_k2_c7_18, s380_highfull) and on
  #14 (s377_dualab_bcn_k2_c718_14, s380_bareisolation, s380_talljoin); all of these also satisfy HU_0.
- **Counterexample anatomy.** One run per atom. Every edge region-clean, yet J < ⊤ (or T_u < ⊤ for the hub form).
  The known near misses:
  - pins at all three heads (b390_rgsh, s389_rgs, width 21);
  - one head plus one carried pin with HO intact (s388_hingeglue, width 23).
- **Room vector:**
  - width 21 (#14) is the smallest width at which a triangle near miss exists. RGSH is unsat on #18 (R3), so #18 has
    no room for it.
  - cycle length 6 (runs of length 2). Length 7 (one run of length 3) and length 9 (all runs of length 3) are owed.
  - h(u) = 3, with u = v = t₁ ⊔ t₂ ⊔ t₃ in every stored triangle.
  - width 23: JTMU's hypothesis has no model on closure 7 22 11 20 #18 (frontier §6). The world-free NC3 may have
    models there, and the HingeGlue near miss s388_hingeglue lives there. **NC3 on closure 7 22 11 20 #18 is the
    first push owed.**

### Evidence

- **On #14.** JTMU unsat (cc395 6441 s, ej391 7326 s, frontier §2b) implies TriangleRegion unsat on #14.
  - The calibrated mutant (carried-only, i.e. the head instances dropped) fails there by search: R1, and ej392 in §389.
  - The HO-direction relative HGL is also unsat on #14 (R2), so #14 has power against dropping heads but no room in the
    HO direction.
  - **R5 (NC3)** ran the no-world form: no change edge, ≤ 3 atoms, region HT, no HU_0 ⟹ J = ⊤. Result: **unsat,
    4063 s**.
    - Hypothesis models: the 3 stored triangles on #14 (9 over both corpora; bank), plus every change-free
      ≤ 3-atom JTMU model.
    - Calibrated mutant: carried-only (NCS3). Its counterexample b390_rgsh was found by exact search on #14 (R1, under
      the stronger RGSH hypothesis); FIX NCS is SAT on it.
    - The 4-atom relative NCR fails on the small corpus, where NC3 is unsat 8/8.
    - So the lead holds with power on #14 in its world-free form: provisional, one encoding.
- **On #18.** No calibrated triangle mutant fails on #18 (R3: RGSH unsat), so #18 is silent for this programme.

### Mode

Signature inversion: localize the configuration, not the hypothesis. The method is a case split by atom count with
the closed-trail structure.

### Limit

TriangleRegion settles nothing about:
- change-free cycles with ≥ 4 atoms (the closed trail is then not unique; the 4-atom square of §10 needs HU_0);
- cycles with change edges;
- ChangeRowW and TraceResLine.

### Decisive open step: triangle closure

Take the 6-cycle first: all runs of length 2, as in all three near misses.
- **Rows.** j₃₁ → a → j₁₂ over t₁, j₁₂ → b → j₂₃ over t₂, j₂₃ → c → j₃₁ over t₃.
- **Heads.** j₃₁ → a, j₁₂ → b and j₂₃ → c.
- **Lines.** j₃₁ ⊔ a, a ⊔ j₁₂, j₁₂ ⊔ b, b ⊔ j₂₃, j₂₃ ⊔ c, c ⊔ j₃₁.

Two proved identities:

- **Run cover** (`runCover_region`). With P_i the least F_{t_i}-prefixed bound of run i's lines, P_i ≤ F(t_i,P_i) ⊔ c₀ ⊔
  λ_{c_m}. For run 1 this reads P₁ ≤ F(t₁,P₁) ⊔ j₃₁ ⊔ j₁₂ ⊔ b. Capture at a row of run 1 fails by the foreign row b.
- **Junction cover** (`certCover_region` with x = j₁₂). Let P₁₂ be the least F_{j₁₂}-prefixed bound of all six lines.
  Since t₁, t₂ ≤ j₁₂, P₁₂ is F_{t₁}- and F_{t₂}-prefixed, so the hinge outputs of the four edges over t₁ and t₂ cover
  a, j₁₂, b and j₂₃. This gives P₁₂ ≤ F(j₁₂,P₁₂) ⊔ j₁₂ ⊔ c ⊔ j₃₁.
  - Moreover j₃₁ = t₁ ⊔ t₃ ≤ j₁₂ ⊔ j₂₃, and j₂₃ is covered. So P₁₂ ≤ F(j₁₂,P₁₂) ⊔ j₁₂ ⊔ c (paper step).
  - Since j₁₂ ≤ u, P₁₂ ≤ T_u.

**The decisive open step: opposite-row absorption, in contradiction mode.** Assume T_u < ⊤ (hub form). Show, for one
junction x = j_{ab} with opposite interior row d, that d ≤ F(x,P_x) ⊔ λ_x.

- **Why it closes.** `land_capture_row` at s = x (x is itself a row, s ≤ x) then gives P_x ≤ λ_x. But P_x ≥ λ of x's
  successor, which differs from λ_x at the same height 3. Contradiction.
- **Why only in contradiction mode.** Absorption is necessarily false wherever P_x = ⊤: it would give ⊤ ≤ λ_x. So it
  can only be proved by contradiction. On the nine stored triangles P_x = ⊤ and absorption fails, as it must
  (`runs/absorb390.txt`; this is not evidence either way).

**The two near misses constrain the step.**
- b390_rgsh: with the head regions dropped, a, b and c are uncovered and T_u = 66 < ⊤. Absorption must use the heads.
- s388_hingeglue: every hinge output holds, but the outputs F(t_i,T) are pairwise distinct (52, 56, 53 at T = 67), and
  J = T_u = 67 < 68. So the step must consume region HT at the carried edges for more than the output c ≤ F(t,T) ⊔ t.
  A candidate is the column w ∈ [λ_c, U] at which the proof of `hingeK_gen_U` applies HT, used at x's opposite run.

### Probe results

§11, report lines A1–A4.

## 8. Programme B: AtomTriangle(2): two atoms with change edges (Question 5)

### Candidate (conjectural): TA2

k = 2. HU_0, S nonempty successor-closed, region HT at every trace-meet edge of S ⟹ the trace-meet edges of S carry at
least three distinct atoms. There is no J clause.

### Proved part

`noCycleK_twoAtom_region` (Lean) is TA2 for change-free minimal S, with no world at all. TA2 adds the change edges and
uses HU_0.

### Conditional payoff

With TA2, the minimal configurations JTMU must handle are triangles (Programme A), change-free cycles with ≥ 4 atoms,
and cycles with change edges and ≥ 3 atoms. Every stored JTMU-hypothesis minimal set has exactly 3 atoms (bank).

### Placement

TA2 is independent of JTMU, since it also constrains sets with J = ⊤. It refines the case split of JTMU. Its negation
would be a two-atom configuration with change edges that JTMU must exclude by a J-argument.

### Testability

Finitely refutable. The world has models: TA3 SAT on #18 and #14 in fixed stored models.

### Anatomy

Two runs of different atoms can meet only at the single junction t₁ ⊔ t₂, so a two-atom cycle needs at least two
change edges. Two-atom cycles with two change edges exist on both corpora with one carried region pin: s386_jte (#18)
and s387_jtmb (#14). So the anatomy has room on #18 and #14.

### Calibrated mutant

TA3 (≥ 4 atoms) is SAT on the fixed models s382_hubbridge (#18) and s377_dualab_bcn_k2_c718_14 (#14), edge atoms
[1,6,7]. These are fixed-model calibrations, not search.

### Decisive open step

A change edge c → d out of a t₁-run under HU_0. Two facts are available:
- `changeLine_flat_land`: F(⊥,λ_c) ≤ c ⊓ d ⊓ u = ⊥;
- `hubHinge_region`: d ⊓ F(⊥,T) ≠ ⊥ at F_⊥-prefixed T ≥ λ_c ⊔ λ_d.

Together they must force a region pin at t₂ in the next run's head region.

### Mode and limit

- Mode: case split; the change-free half is a parity/junction argument on the cyclic label sequence.
- Limit: no statement about three atoms.

### Probe results

§11, line B1.

## 9. Programme C: RunGlueHub(2), refuted (lead of this brief until R1)

### Candidate

RGSH: HU_0 ∧ region HT at the carried trace-meet edges only ⟹ T_u = ⊤.

### Why it was proposed

- When all rows lie above s, every edge is carried, so `noCycleK_cover_region` uses only carried edges.
- T_u is what the chain reads.
- It survived the bank (30 hypothesis sets, 0 counterexamples), including s389_rgs, where T_u = ⊤.

### Refuted by R1 on #14

The model is b390_rgsh: S = [14,15,18,19,20,24], a change-free triangle.
- Labels: (14,15,1), (15,18,6), (18,24,6), (19,14,1), (20,19,7), (24,20,7).
- Junctions 15, 24, 19; u = v = 42 (h 3).
- J = T_joint = T_u = 66 < ⊤ = 67.
- Regions are single points (U = edge join): 53, 56, 57, 59, 63, 54.
- Pins only at the heads: (15,18,6) at B 56, (19,14,1) at 59, (24,20,7) at 54.
- HB holds at every edge, and the joint descents from T_joint are pin-free (JDu, JDR clean).
- F(t,66) = 42 for all three atoms and F(u,66) = 66.

Contrast with s389_rgs, the same shape: there F(u,66) = ⊤. Brute force `vrf392.py` agrees; banked as
`cex/b390_rgsh_hu0_k2_c718_14.json`.

### Also refuted by the same model (bank replay)

- JunctionTop: some row x ≤ u of S has T_x = ⊤ (`junc390.py`). It held on all 30 earlier hypothesis sets and
  explained s389_rgs through junction 15 (T_15 = ⊤).
- The RGS J-form and the RGSJ joint form.

### Room lesson

RGSH is unsat on #18 (R3, 3793 s) and SAT on #14. The triangle counterexample needs width 21.

## 10. Closed questions and audits (no further programme)

### Q3: does HU_0 enter only through the change edges? No

- **Candidates.**
  - NCR(2): no world; no change edge; region HT ⟹ J = ⊤.
  - Its hub form: T_u = ⊤.
  - HBC(2): JTMUB with HB only at change edges.
- **Refutation.** Exact search on closure 6 12 9 8 #2 (24 elements, height 5, width 7), replayed by `vrf392.py`.
  - S = [6,7,8,9] is a 4-atom square: atoms 1,2,3,4, every row a junction.
  - Region HT is clean (each U = 18) and there is no change edge.
  - J = u = 18 (h 4). HU_0 fails.
  - In the hub-form model T_u = T_joint = 18 < ⊤ = 23.
  - HB at change edges holds vacuously.
  - Banked: `cex/b390_ncr_none_k2_c6_2.json` and `cex/b390_ncrhub_none_k2_c6_2.json`.
- HU_0 is used with no change edge as soon as there are 4 atoms. With ≤ 2 atoms no world is needed (Lean). With
  ≤ 3 atoms no world is needed on #14 (R5, NC3 unsat 4063 s; small corpus 8/8 unsat). So HU_0 enters the
  change-free case exactly at the fourth atom, on the corpora.

### Room audit of JTMU on #14

HGL is unsat on #14 (R2, 5091 s). See A2.

## 11. Probes and report lines

### Corpora and room

- **#18** = closure 7 14 10 20 #18 (n 63, width 18).
- **#14** = closure 7 18 10 20 #14 (n 68, width 21).
- **Small** = closure 6 12 9 8 (8 lattices, n ≤ 29, width ≤ 7). It is vacuous for JTMU (§388) but not for its no-world
  relatives.

Room-to-fail dimensions:
- width 18 / 21 (23 not reached: the width-23 RGSH run was stopped as moot);
- cycle length 5–7 on #18 and #14, 3–6 small;
- edge atoms 2–3 on #18 and #14, up to 4 small;
- run length 1–2.

### Encodings (`probes/cc401.py`, copy of direct389/cc400.py, plus brief390 columns)

**Base (cc400).**
- One-hot f(x,y,w) for F; Sm(q) for S with successor-closure; LAND(q,z) for lines; E(a,b) edges.
- UTx(t) ⟺ t ≤ u; PNx(t,B) pins.
- ACT(t,λ_c,λ_e) activates the region clauses, with the least bound U given explicitly by leastness clauses.
- JZ(z): z ≠ ⊤ lies above all lines.
- The HU0 world clause.

**CONC (env).** `J`, as before. `hub`: the witness z is F_u-prefixed (¬JZ(z) ∨ ¬f(0,⊤,w) ∨ ¬f(w,z,w2) for w2 ≰ z).
`joint`: z is F_t-prefixed for every trace atom.

**Columns.**
- **RGSH**: the region guard ¬AI(t,c), where AI(t,c) ⟺ ∃ p (Sm(p) ∧ Sm(c) ∧ E(p,c) ∧ UTx(t)), t ≤ p, t ≤ c, exact.
  CONC hub is forced.
  - SAT = HU_0, S, carried-clean region HT, a T ≠ ⊤ above J with F(u,T) ≤ T.
- **HGL**: the JDJ block of cc396 without JDu: HO at every trace-meet edge, every F_t-prefixed T ≥ λ_c ⊔ λ_e.
  - SAT = HU_0, S, HO, J exact ≠ ⊤.
- **NCR / NCS**: RGU / RGS plus ¬CHE(a,b) for all a, b, where CHE(a,b) ⟺ Sm(a) ∧ Sm(b) ∧ E(a,b) ∧ no UTx atom ≤ a ⊓ b.
- **HBC**: RGU with HB forced only through CHE.
- **TA2 / TA3**: RGV (HU_0, S, full region HT, no JZ) plus AS(t), forced by any trace-meet S-edge over t, with ≤ 2
  (resp. ≤ 3) AS true.
  - SAT = a region-clean HU_0 set with ≤ 2 (≤ 3) edge atoms.
- **NC3**: NCR (full region HT, no change edge, J exact ≠ ⊤) plus ≤ 3 edge atoms, run with world none.

**Replay.** Every SAT model is replayed by the tester's own brute force on the solver's S: successor-closure, J,
T_u, T_joint, region pins with explicit U, no change edge, edge atoms. Dumps are JSON lists with `sets`, `F`, `S`.

**Independent check.** `probes/vrf392.py` runs on `probes/lat390.py`, lattice code written from the statement that
shares nothing with the testers. It recomputes, from bitmask sets and F:
- heights, HU_0, λ, edges;
- trace atoms, carried flags;
- region pins with U as the least F_t-prefixed bound;
- J, T_u, T_joint, HO, HB, the JDu and JDR descents;
- each candidate's verdict.

**Bank tools** (samples only):
- `replay390.py`: every minimal successor-closed set of every stored model;
- `bankcand390.py`: all candidates over the bank;
- `junc390.py`: rows ≤ u and T_x;
- `tri390.py`: change-free ≤ 3-atom sets;
- `atomflat390.py`: F(t,T_joint) against F(⊥,T_joint);
- `absorb390.py`: the junction cover and opposite-row absorption on stored triangles.

### Fixed-model calibrations (samples, not evidence; seconds each)

- **#14, FIX s389_rgs, world HU0.** RGS SAT (S = [8,14,15,16,19,22,24]); RGSH unsat; NCS SAT (S = [14,15,16,19,22,24]).
  World none: NCR unsat, NCS SAT.
- **#14, FIX b390_rgsh, world none.** NC3 unsat; NCS SAT.
- **c722, FIX s388_hingeglue, world HU0.** HGL SAT (S = [8,9,15,16,18,19,20,21], J = 67); JDJ unsat.
- **#18, FIX s382_hubbridge.** TA3 SAT (edge atoms [1,6,7]); TA2 unsat.
- **#14, FIX s377_dualab_bcn.** TA3 SAT ([1,6,7]); TA2 unsat.

### Small corpus (exact, 8 lattices)

- **World HU0.** RGU, NCR, HGL, JDJ unsat 8/8.
- **World none, J-form.** RGU SAT 6/8; NCR SAT 2/8; NCS SAT 2/8; HBC SAT 2/8; RGB unsat 8/8; HGL SAT 6/8; NC3 unsat 8/8.
- **World none, hub form.** RGU SAT 6/8; NCR SAT 2/8; RGS SAT 6/8; HBC SAT 2/8.
- **World none, joint form.** RGU SAT 6/8; NCR SAT 2/8.
- Logs: `runs/small/smoke_cc401.txt`, `smoke_hub_cc401.txt`, `smoke_nc3.txt`.

### Exact runs on the large lattices (budget 5; at most 4 concurrent)

| Run | Column, world, corpus | Result | Log |
|---|---|---|---|
| R1 (lead at the time) | RGSH, HU0, #14 | **SAT** 4963 s (b390_rgsh) | `runs/r1_cc401_RGSH_hu0_c718_14.txt` |
| R2 | HGL, HU0, #14 | unsat 5091 s | `runs/r2_cc401_HGL_hu0_c718_14.txt` |
| R3 (lead at the time) | RGSH, HU0, #18 | unsat 3793 s | `runs/r3_cc401_RGSH_hu0_c7_18.txt` |
| R4 | TA2, HU0, #14 | unsat 4885 s | `runs/r4_cc401_TA2_hu0_c718_14.txt` |
| (R5 first) | RGSH, HU0, closure 7 22 11 20 #18 | stopped at about 10 min as moot after R1, returned to budget | `runs/stopped_r5_cc401_RGSH_hu0_c722_18.txt` |
| R5 (lead) | NC3, none, #14 | unsat 4063 s | `runs/r5_cc401_NC3_none_c718_14.txt` |

Commands were run from `runs/rN` with
PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation, for example
`python3 ../../probes/cc401.py 2 RGSH HU0 closure 7 18 10 20 only 14`.

### Report lines

```
A1  RGSH (RunGlueHub) | #14 exact | forall S succ-closed, HU0, carried trace-meet edges region-clean: T_u = top;
                                    SAT = such S with some T != top, T >= J, F(u,T) <= T
    room: width 21, cycle 6, 3 atoms, runs of 2 | anatomy: >= 2 atoms, heads carry the pins
    branch HU0: hypothesis models >= 1 (s389_rgs, JTMU's #14 models) | candidate failures 1 (R1, b390_rgsh,
                vrf392 agrees) | mutant RGS (J-form) SAT by search (§389 ej392) -> REFUTED
A2  RGSH | #18 exact | same | room: width 18, cycles 5-7
    branch HU0: hypothesis models >= 1 (s382_hubbridge) | candidate failures 0 (R3 unsat 3793 s) |
                mutant RGH-hub SAT on stored s381_targetpin_cc (#18) -> silent for the triangle (no room:
                the refutation needs width 21); superseded by A1
A3  TriangleRegion with HU0 (JTMU on triangles) | #14 exact, inherited from JTMU's runs (cc395 6441 s, ej391 7326 s) | forall atom
                triangles S, HU0, region HT at every edge: J = top; SAT = a triangle counterexample
    room: width 21, cycle 6 | anatomy: 3 runs, near misses at width 21 (heads) and 23 (HO intact)
    branch HU0: hypothesis models 3 stored triangles on #14 (bank: s377_dualab_bcn, s380_bareisolation,
                s380_talljoin) | candidate failures 0 |
                mutant (carried-only: heads dropped) SAT by search R1 -> holds with power (provisional);
                HO-direction relative HGL also unsat on #14 (R2): no room in that direction
A4  NC3 = TriangleRegion, the lead (no world, <= 3 atoms, no change edge) | #14 exact | forall S succ-closed, no change
                edge, <= 3 edge atoms, region HT: J = top; SAT = counterexample
    room: width 21, cycle 6, 3 atoms | anatomy: atom triangle (one run per atom), near misses at width 21 / 23
    branch none: hypothesis models >= 3 stored triangles on #14 (9 over #18 and #14; all J = top) |
                candidate failures 0 (R5 unsat 4063 s) |
                mutant NCS3 (carried-only) has the search-found counterexample b390_rgsh on #14 (R1);
                4-atom relative NCR SAT 2/8 on the small corpus, where NC3 is unsat 8/8
                -> holds with power on #14 (provisional; owed: #18, width 23, cycle length 7/9, second encoding)
B1  TA2 (AtomTriangle) | #14 exact | forall S succ-closed, HU0, region HT: >= 3 edge atoms; SAT = <= 2 atoms
    room: width 21; two-atom/two-change shape present on #14 (s387_jtmb, one carried pin)
    branch HU0: hypothesis models >= 1 (TA3 SAT on fixed s377_dualab_bcn) | candidate failures 0 (R4 unsat
                4885 s) | mutant TA3 SAT on a fixed stored model only -> holds, power by fixed model
                (provisional; owed: #18 and a search-calibrated mutant)
D1  HGL (HingeGlue: HU0 and HO => J = top) | #14 exact | SAT = HU0, S, HO, J != top
    branch HU0: hypothesis models >= 1 (every JTMU model) | candidate failures 0 (R2 unsat 5091 s) |
                mutant: none needed, since HGL is itself refuted at width 23 (s388_hingeglue)
                -> #14 cannot host HingeGlue's counterexample (room finding, not support)
C1  NCR / NCR-hub / HBC | small corpus exact | SAT = no-change (resp. HB-at-change) region-clean S, J (T_u) != top
    branch none: hypothesis models 8/8 lattices have S | candidate failures 2/8 (4-atom squares) -> REFUTED
                (cex b390_ncr*, vrf392 agrees)
```

## 12. Answers to the commission's questions

1. **Per-run version.** `runCover_region` (Lean) is the run-local statement: P ≤ F(t,P) ⊔ c₀ ⊔ λ_{c_m}. It needs region
   HT at the head as well as the carried edges, since the head's hinge covers c₁.
   - A run-local capture of the next row is false under carried-only HT: b390_rgsh, where the interior rows are
     uncovered.
   - In a triangle the run-local capture misses exactly one row of the next run. The gluing is the open step (§7).
2. **T_joint.** Both orders occur in stored counterexamples to weakenings:
   - J = T_joint: s389_rgs, b390_rgsh, s386_jt4, s378, s388_hingeglue;
   - J < T_joint = ⊤: s386_jte, s387_jtmb;
   - J < T_joint < ⊤: the one-atom s381_targetpin_cc and s388_jdb (53 < 61).

   "J < ⊤ ⟹ T_joint < ⊤ under region HT" is untestable on #18 and #14, where no region-clean S has J < ⊤. Under
   weakened HT it fails (s386_jte). Capture at T_joint by atoms is refuted under carried-only HT (s389_rgs:
   T_joint = 66 < ⊤ with AtomFlat holding at 66).
3. **Change edges.** HB only at change edges is refuted (HBC), and HU_0 is used without any change edge once there are
   4 atoms (§10). With ≤ 3 atoms and no change edge it is not needed on #14 (R5). Region HT at trace-meet edges only
   is what JTMU has; nothing new there.
4. **Abstraction.** Not run: the budget went to exact runs. The lead names the abstraction's carrier for the triangle:
   - ⊥, t₁..t₃, the three junctions, the interior rows, the six lines, the six U_ce(t), J, T_joint, T_u.

   Any abstraction must close F on that carrier, which is the decisive soundness issue. Recommended to the worker only
   with an extraction lemma.
5. **Two-atom case.**
   - **No change edge:** proved impossible under region HT with no world (`noCycleK_twoAtom_region`).
   - **With change edges:** TA2 unsat on #14 (R4), one encoding; not proved.
   - The smallest multi-atom configuration consistent with region HT is therefore the atom triangle (lead), or ≥ 3
     atoms with change edges.

## 13. Pushes owed

- **Lead NC3 (TriangleRegion), provisional on #14.**
  - Second encoding on #14 (e.g. an ej-style order encoding).
  - #18: room in width is absent, but the hypothesis has models there.
  - **Width 23** (closure 7 22 11 20 #18): first vacuity (the hypothesis alone), then the candidate. This is where the
    HingeGlue triangle near miss lives.
  - Cycle length 7 and 9 (runs of length 3), e.g. by a column forcing a run of length ≥ 3.
  - Mutant calibration by a search whose target is NCS3 itself (here it is inherited from R1's stronger search).
- **TA2, provisional on #14.**
  - #18.
  - A search-calibrated mutant (TA3 by search, not FIX).
  - A second encoding.
- **Room audit.** HGL on #18 (does #18 separate JTMU from HingeGlue?).

## 14. Already failed (do not repeat)

- **Localizations of region HT, J-form:**
  - by run position: RGH, RGS, RGC, RGN, RGD, RGO, RGM (§389);
  - by column: JT4, JTE/JTX, JTLJ, JTMb, TraceFullU↓W;
  - by per-edge output: HingeGlue, HOW, LandPin (s388_hingeglue, width 23).
- **Hub forms:**
  - RGH, RGC, RGD, JTMb: refuted by s381_targetpin_cc (T_u = 61; for JTMb, no pin above any edge join);
  - RGN: refuted by s378;
  - **RGSH: refuted by b390_rgsh (this brief).**
- **Joint form:** carried-only ⟹ T_joint = ⊤ (RGSJ), refuted by s389_rgs and b390_rgsh.
- **JunctionTop:** some row ≤ u has T_x = ⊤; refuted by b390_rgsh.
- **No-world forms:** NCR (J and hub) and HBC, refuted on closure 6 12 9 8 #2.
- **Earlier:**
  - HU_0 dropped (s387_jtl, s387_jtlu, s388_jtmu_none);
  - HU_0 only above J (s388_jtmh_*);
  - JDO with HO weakened (s388_jdb).

## 15. Hard constraints and design rules

- **Sharpness.**
  - JTMU without HU_0 is false (s387_jtl, s387_jtlu, s388_jtmu_none).
  - Region HT without HU_0 is false for a change-free 4-atom square (§10). With ≤ 3 atoms and no change edge it
    holds on #14 without HU_0 (R5) and is proved for ≤ 2 atoms (Lean). The atom cap 3 is the sharpness boundary of the
    lead on the corpora.
  - Carried-only region HT gives neither J, T_joint nor T_u = ⊤ (b390_rgsh).
- **Design rules for the lead.**
  - Use region HT at the heads (b390_rgsh) and at the carried edges beyond their outputs (s388_hingeglue).
  - The joint bound is not F_u-prefixed in general. Capture can run at a junction (s = x = j ≤ u), not at an atom.
  - The two-atom change-free case needs nothing (Lean). The three-atom case must not use HU_0 if R5 is right, so the
    hub u enters only through the junctions j_{ab} ≤ u. That is why capture runs at s = x = j.
- **Evidence rule.** Two encodings and a calibrated mutant are needed. FIX runs and bank replays are samples.

## 16. Formalization order

1. **Done** (TwoAtom390.lean): `junction_eq_sup`, `noCycleK_twoAtom_region`, `noCycleK_twoAtom_region_land`,
   `runCover_region`, `certCover_region`. The worker should move them into the library and re-check.
2. **Closed-trail lemma.** In a change-free chordless cycle, two junctions over the same unordered atom pair coincide.
   Hence with exactly three edge atoms there is one run per atom. This is a direct extension of the proof of
   `noCycleK_twoAtom_region`.
3. **WLOG-minimal.** JTMU's hypothesis passes to successor-closed subsets, and J and T_u are monotone. Corollary at
   k = 2: no region-clean change-free minimal S with ≤ 2 edge atoms.
4. **RHP as a named rung** (`fullU_of_certified_region` with `hPT` := RHP(S)).
5. **Triangle closure** for the 6-cycle: three `runCover_region` identities, the junction capture at s = x = j, and a
   gluing step. That step is the decisive open one.

No sorry, no new axioms, no native_decide or bv_decide.

## 17. Expected report (one verdict per programme)

- **A (TriangleRegion, NC3).** Possible verdicts: `proves` (the change-free ≤ 3-atom case of RegionJoinTop, without
  HU_0) | `conditional lemma` (closure under named opposite-row absorption) | `provisional` (as now: #14, one encoding)
  | `new conjecture` (after #18, width 23 and cycle lengths 7 and 9) | `refuted` (bank it; the HU_0 form then remains).
- **B (TA2).** The no-change half is `proves` (Lean). The rest is `provisional` (one encoding, fixed-model mutant) |
  `refuted`.
- **C (RGSH).** `refuted` (b390_rgsh, two checkers: cc401 replay and vrf392).
- **Q3 (NCR/HBC).** `refuted` (b390_ncr*).
- **D1.** A room finding about JTMU's #14 evidence.

## 18. Frontier corrections

Each item below was checked against source and stored models at the pin.

- **F1. Ladder §3 (lines 455–475): add RegionHubPrefixTop(2) as the rung that is read.**
  - Placement: JTMU ⟹ RHP by `hubPrefixTop_of_joinTop`; RHP ∧ hcert ⟹ TraceFullU by `fullU_of_certified_region`.
  - JTMU's conclusion J = ⊤ is stronger than any downstream lemma consumes.
- **F2. Refuted list §2c and ladder: the hub form of each refuted J-form.**
  - Refuted in hub form:
    - RGH, RGC, RGD by s381_targetpin_cc (T_u = 61 < 62);
    - JTMb by s381_targetpin_cc (no pin above any edge join; T_u = 61);
    - RGN by s378 (T_u = 61);
    - RGS by b390_rgsh (new).
  - Not refuted in hub form by their banked models (T_u = ⊤): JT4 (s386_jt4), JTE/JTX/JTLJ and RGM (s386_jte), RGO
    (s386_jt4).
  - The rows should say which form is refuted.
- **F3. RegionJoinTop's evidence row (§2b, ladder line 465: "2 enc with power").**
  - On #14, HingeGlue (HU_0 ∧ HO ⟹ J = ⊤) is unsat (brief R2, cc401 HGL, 5091 s), although it is refuted at width 23.
    Since JTMU's hypothesis implies HGL's (`hingeK_U`), #14 cannot separate JTMU from a refuted statement in the HO
    direction.
  - The mutants on file are JTMUe on fixed models and HU_0-dropped relatives. The first search-calibrated mutant on #14
    is carried-only HT (RGS by ej392 in §389; RGSH by R1).
  - Suggested label: "holds with power against head-dropping on #14; no room in the HO direction on #14; HO direction
    not run on #18".
- **F4. JDO (§2b).** Its JDu-dropped mutant is HingeGlue, refuted only at width 23. By R2 it is unsat on #14. So JDO's
  #14 run (one encoding) is not power-calibrated in that direction. Same correction as F3.
- **F5. Vacuity map (§6).**
  - closure 6 12 9 8 is not vacuous for region-HT statements without a world. NCR (no change edge) has models and
    counterexamples there (2/8, 4-atom squares).
  - NC3 (≤ 3 atoms) is unsat 8/8 there.
  - JTMU itself remains vacuous there (RGU in world HU0 unsat 8/8 again here).
- **F6. Room vector (§7).** Triangle near misses need width 21: RGSH is unsat on #18 (width 18, R3) and SAT on #14
  (width 21, R1). #18 is silent for triangle-shaped counterexamples. Add "edge-atom count" (2–4) and "run length" (1–2)
  to the room vector.
- **F7. New proved rungs** (brief390/TwoAtom390.lean, axioms standard):
  - `junction_eq_sup`;
  - `noCycleK_twoAtom_region`: region HT alone excludes change-free cycles with ≤ 2 edge atoms;
  - `noCycleK_twoAtom_region_land`;
  - `runCover_region`;
  - `certCover_region`.
  
  Placement: two atoms with no change edge is a proved case of RegionJoinTop(2), stronger than the one-atom case
  `noCycleK_cover_region`.
- **F8. Commission wording "JoinTop is about the plain join J, which need not be F_t-prefixed for any t".** True as a
  possibility. But in the multi-atom near misses s389_rgs, b390_rgsh, s386_jt4 and s388_hingeglue, J = T_joint: J is
  F_t-prefixed for every trace atom. The gap that matters is T_joint against T_u, then T_u against ⊤.
- **F9. §389 summary "RGH by stored models with pins at carried edges".** This is correct. Add that one of them,
  s381_targetpin_cc, is a one-atom 3-cycle in which every edge is carried, so RGH's guard is empty there.
- **F10. NEXT item 0.** "JTMUB and JDO on #14 in a second encoding" stays open. Add: HingeGlue on #18 (room audit of
  the #18 evidence), and the triangle runs of lengths 7 and 9 (room in cycle length for the lead).
