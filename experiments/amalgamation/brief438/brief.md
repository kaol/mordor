# Brief run 73 (brief438): two lines, not the hub

## Repository and pin

kaol/mordor at `/home/user/mordor`, commit `c0c5593` ("§34.3z⁴³⁷ direct round on HubStage_HO: the witness for u cannot
be named from the hinge output"), read-only. Everything written is under `experiments/amalgamation/brief438/`:
`brief.md`, `Brief438.lean`, `probes/` (enc438.py, lib438.py, check438.py, replay438.py and copies of the verdict436
testers), `runs/` (runs.txt, outputs, models), `cex/` (two refuting models).

## Mission

Name neither the target nor the witness. Ask only for what the payoff lemma consumes: two consecutive σ-lines below
the gfp of some point of R_2. Assume only one local hypothesis, HT at the edge atoms.

## Frontier

**Definitions (k = 2).** h = height. λ_q = first element of height ≤ 3 on ⊤, F(q,⊤), F(q,F(q,⊤)), … Rows: h(q) = 2,
q < λ_q. Edge b0 → b1: b1 ≠ b0, b1 ≤ λ_b0, λ_b1 ≠ λ_b0. σ = simple cycle c_0 → … → c_{n−1} → c_0, J_C = ⋁ λ_{c_i},
m_i = c_i ⊓ c_{i+1}. a(x) = gfp F(x,·), b(y) = lfp F(·,y). R_0 = ↓⊥, R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j)). HT at s:
F(s,B) ≰ s for every B ≥ s with h(B) ≥ 4 (a failure is a pin). HU_j = HT at every s with h(s) ≤ j. XE = HT at σ's
edge atoms. u = F(⊥,⊤), d = F(⊥,u), U = {y : ⊤ ≤ F(y,⊤)}. C1 (world) = HU_1 ∧ R_3 tight ⟹ no cycle.

**Established results used (checked at source).**
- `c1World_of_cycleGfpStage` (CycleAtom.lean): if under HU_1 every cycle has two distinct height-3 points x, y and some
  s ∈ R_2 with x ⊔ y ≤ a(s), there is no cycle when R_3 is tight. It consumes only two lines.
- `phi_top_of_xe`, `top_le_of_atoms_le` (HubUF.lean): on ⨆ c_i = ⊤, XE alone gives ⊤ ≤ ⨆_i F(m_i,⊤). This is a union
  cover by points of R_1 (`edgeAtom_mem_one`, CycleAtom.lean, no world).
- `topCore_iff_cover_hub` (HubUF.lean): under HU_0, y ∈ U iff c_{i+1} ≤ m_i ⊔ F(y,⊤) at every hub edge atom m_i ≤ u.
  `hingeK_U` (HingeRegion.lean) is the hinge at an edge atom.
- `uf_of_cycle`, `uf_of_cycle_hu`, `uf_of_cycle_hubXE` (UF). `c1World_of_uStage2top` (UStage2⊤ ⟹ C1 on the branch).
  `c1World_of_hubStageHO`, `hingeOut_cycle`, `pin_of_noOut_row` (HingeOut.lean). `c1World_of_hubAtomStage`,
  `top_le_of_hubAtoms_le` (HubAtom.lean). `hub_mem_two_of_pin`, `botImage_hub_mem_one` (HubUF.lean).
  `mem_succ_of_a`, `mem_succ_of_le_b` (SideEntry.lean). `b_le`, `le_a` (Derived.lean). `hingeTop_le_a_iff` (CycleAtom.lean).
- CGS⊤_e (§34.3z⁴³¹ P2, `new conjecture`): HU_0 ∧ XE ⟹ some y ∈ R_2 with F(y,⊤) = ⊤. Evidence: the worker's bk431x
  UNSAT at 72 (19 s), 96 (395 s) and cube B′ (613 s); the brief's E1 UNSAT at 72, 96 and all five cubes. CGS⊤ under XE
  alone is refuted (s431_cgstop_xe_k2_U7R8, 96). HubStage_e (target u, same world) is refuted on four cubes.

**Exact open targets.** HubStage_HO (HU_0 ∧ XE ∧ HO2 ⟹ u ∈ R_2), the rungs above it, UStage2⊤ and CGS⊤ under HU_1. Each
closes C1 (world) on J_C = ⊤ by a proved lemma. New here: EGS⊤_XE (the lead).

## Failure signature (recomputed)

The worker's reading is that every route names the witness z. That is right, but it misses half. Every rung on
J_C = ⊤ since §34.3z⁴³¹ names the **target** as well: y = u, and column ⊤. It then tunes the world (HT at d: XDA,
XDR, XD2, XH2, HO2) until that one target becomes reachable, and only then names a witness for it. Three facts on file
show that the fixed target, not the witness, is the obstruction:
1. CGS⊤_e has a free target (any y ∈ R_2 ∩ U). It holds in HU_0 ∧ XE. HubStage_e has the fixed target u and fails in
   that same world on 2⁷ (`s431_hubstage_hu0xe_*`).
2. Every ⊤-rung asks for ⊤ ≤ a(y). The payoff lemma uses two lines (the "payoff gap", §34.3z⁴³³).
3. In the stored J_C = ⊤, HU_0 ∧ XE models, 173 of the 205 hinge columns U_c at rows through an atom d are
   incomparable with u (samples; scratch scan13). Nothing monotone carries a hinge output at column U_c to column u.
   §34.3z⁴³⁷ searched for exactly this transfer (HubUc, HubFd).

**Inversion.** Fix no target and no witness. Ask for two consecutive σ-lines below a(y) for some y ∈ R_2. Drop the hub
world to one local hypothesis.

## Ladder audit

Each placement below is re-derived from the lemmas it cites.

1. **On J_C = ⊤, CGS⊤ is the weakest rung with a proved payoff, and every ⊤-rung on file implies it.**
   - CGS⊤ ⟹ C1 (world): `c1World_of_cycleGfpStage` with x, y two distinct lines and ⊤ ≤ F(y,⊤) ⟹ lines ≤ a(y) by `le_a`.
     Named here as `c1World_of_cgsTop` (Brief438.lean, proved).
   - UStage2⊤ ⟹ CGS⊤: `uf_of_cycle_hu` gives u ∈ U.
   - TopCore (flat z with F(a z,⊤) = ⊤) ⟹ CGS⊤: a(z) ∈ R_2 by `mem_succ_of_a`.
   - HAS ⟹ CGS⊤: `top_le_of_hubAtoms_le`.
   - HubStage_HO ⟹ CGS⊤: `hingeOut_cycle` / UF.

   The frontier's J_C = ⊤ block puts UStage2⊤ directly under C1. CGS⊤ belongs between them.
2. **The HubStage chain (§34.3z⁴³²–⁴³⁷) is dominated as a target.** HubStage_HO ⟹ CGS⊤_{HO-world} ⟸ CGS⊤_e, and CGS⊤_e
   needs no HT at d. Localizing HT at d (XDR → XD2 → XH2 → HO2) was needed only because the target was u. The rungs stay
   true statements, but none of them is needed for the branch: proving CGS⊤_e closes the branch with a weaker
   hypothesis.
3. **HAS_HO is a free rung.** Statement: HU_0 ∧ XE ∧ HO2 ⟹ s_u ∈ R_2, with s_u = ⋁{m_i ≤ u}. HubStage_HO implies it
   (y = u), and it implies C1 (`c1World_of_hubAtomStage`). So it sits between them without a probe, and it is easier
   to reach than u ∈ R_2. On stored models s_u ∈ R_2 on all 17 HO2-world cycles; the single HAS_e refutation
   (s433_hubatomstage_A9) violates HO2.
4. **The payoff gap is now filled in Lean.** `c1World_of_edgeGfpStage` needs one cycle edge i and s ∈ R_2 with
   λ_i ⊔ λ_{i+1} ≤ a(s): no ⊤, no hub. `c1World_of_edgeGfpStageXE` and `c1World_of_edgeGfpStageHU0` take the tested
   statement as hypothesis, with HU_1 supplying the world.
5. **Hub-miss normal form** (proved: `hubMiss_of_not_top`, `cgsTop_iff_hubCover`). Under HU_0 ∧ XE on ⨆ c_i = ⊤,
   y ∉ U iff y misses a hub edge atom (m_i ≤ u, m_i ≰ y) where c_{i+1} ≰ m_i ⊔ F(y,⊤). Hub atoms below y are covered
   automatically by the hinge (`cover_of_atom_le`). So CGS⊤ fails iff every point of R_2 misses one of the ≤ 5 hub
   atoms.
6. **Pointless (on file, confirmed):**
   - StageTight(2) is C1 (world) restated (`c1World_iff_stageTight_two`, FlatGfp.lean).
   - HubStage_HOW collapses onto HubStage_HO.
   - A HubStage rung with h(u) ≥ 4 can only ever be used in contradiction mode: u ∈ R_2 contradicts "R_2 of height
     ≤ 3" (`tight_succ_iff`, TopEntry.lean), which every world that finally applies contains.

## Reuse

- Cycle data: `cover_prop`, `cover_of_hub_miss`, `topCore_iff_cover(_hub)`, `phi_top_of_xe`, `top_le_of_atoms_le`,
  `uf_of_cycle(_hu)` (HubUF.lean); `top_le_of_hubAtoms_le`, `c1World_of_hubAtomStage` (HubAtom.lean).
- Hinge: `hingeK_U`, `hingeK_gen_U`, `noClosedCycleK_region` (HingeRegion.lean); `hingeTop_spec` (QDom.lean);
  `hingeTop_le_a_iff`, `cycleAtom_gfp_dom`, `line_eq_succ_sup`, `edgeAtom_mem_one` (CycleAtom.lean); `landing_closed`
  (HingeCover.lean).
- Payoffs: `c1World_of_cycleGfpStage` (CycleAtom.lean), `c1World_of_topCore` (JointDom.lean), `c1World_of_uStage2top`
  (HubUF.lean), `c1World_of_hubStageHO` (HingeOut.lean).
- Stages: `mem_succ_of_a`, `mem_succ_of_le_b` (SideEntry.lean); `b_le`, `le_a` (Derived.lean); `Rk_down`.
- New (Brief438.lean, all compiled, axioms propext / Classical.choice / Quot.sound only):
  - `mem_two_of_flat_pin`, `hub_not_mem_two`, `cover_of_atom_le`, `hubMiss_of_not_top`, `cgsTop_iff_hubCover`;
  - `c1World_of_cgsTop`, `c1World_of_edgeGfpStage`, `c1World_of_edgeGfpStageXE`, `c1World_of_edgeGfpStageHU0`.

## Lead programme: EdgeGfpStage⊤ under edge-atom HT (EGS⊤_XE)

**Candidate lemma (conjectural).** Let L be a finite distributive lattice, F : L →o L →o L, and let σ be a simple
cycle of rows with J_C = ⊤. Suppose HT holds at every edge atom m_i = c_i ⊓ c_{i+1} of σ (XE: F(m_i,B) ≰ m_i for
every B ≥ m_i with h(B) ≥ 4). Then there are a σ-edge c_i → c_{i+1} and a point y ∈ R_2 with λ_{c_i} ⊔ λ_{c_{i+1}} ≤ a(y).

A parallel form, EGS⊤_HU0, replaces XE by HU_0.

**Conditional payoff (proved).** `c1World_of_edgeGfpStageXE` (Brief438.lean). Assume that under HU_1 every cycle
yields the abstract cycle data of `uf_of_cycle` with ⨆ c_i = ⊤, and that EGS⊤_XE holds for that data (hypothesis
`hEGS`, with XE in exactly the probed form: every height-≥4 column above the atom). Then there is no cycle when R_3 is
tight. Proof: HU_1 gives XE (`hu` at the atom); `hEGS` gives i and s ∈ R_2 with λ_i ⊔ λ_{i+1} ≤ a(s); the two lines
are distinct of height 3; `c1World_of_cycleGfpStage`. The data hypothesis `hcyc` is the same one
`c1World_of_hubAtomStage` uses (the world supplies `hcl` by `landing_closed`).

**Placement.**
- Below it: EGS⊤_XE ⟹ C1 (world) on J_C = ⊤ [P, `c1World_of_edgeGfpStageXE`].
- Above it:
  - CGS⊤_XE ⟹ EGS⊤_XE, but CGS⊤_XE is refuted (s431_cgstop_xe_k2_U7R8).
  - EG-flat_XE (y ∈ R_1) ⟹ EGS⊤_XE, but EG-flat_XE is refuted (cex/egf_xe_A9.json; stored direct429/t_SC+XE+JSU_72).
  - No proved statement implies it.
- It is incomparable with CGS⊤_e: weaker world (no HU_0), weaker conclusion (two lines, not ⊤).
- Its hypothesis is strictly weaker than HubStage_HO's: no HU_0, no HO2.
- It is the first rung in the payoff gap.

**Testability class.** Finitely refutable.

**Hypothesis world.** XE ∧ J_C = ⊤. Models exist at 72 (direct429/t_SC+XE+JSU_72), 96 (s431_cgstop_xe_k2_U7R8), cube A9
(r6), and at 36 and 48 (vacuity runs). The world is not vacuous, so no relaxation is needed. The world-free form is
refuted (cex/egs_nowrld_72.json), so any proof must use XE.

**Counterexample anatomy.** A simple J_C = ⊤ cycle with XE on which every σ-edge join λ_i ⊔ λ_{i+1} (height 4 in
these lattices) lies above no a(y), y ∈ R_2. On the world-free counterexample (72) the gap between R_1 and R_2 is small
(|R_1| = 39, |R_2| = 43). In XE-world models R_2 is large (|R_2| = 97 on egf_xe_A9). Room coordinates reached: height
7 (2⁷, 96, 72), width up to 35 (2⁷), cycle length up to 9 (stored 96 models); every cube of 2⁷.

**Mode.** Signature inversion (target-free and witness-free). Set-aside reversal: it reuses the J_C ≠ ⊤ payoff
(`c1World_of_cycleGfpStage`) on the ⊤ branch.

**Limit.** It gives no witness and no formula for y. It says nothing on J_C ≠ ⊤ (that is P3). Its proof cannot come from
the full-cycle cover `cycleAtom_gfp_dom` restricted to two lines. The hinge that puts c_{i+2} into F(s,T) needs λ_{i+2}
≤ T, and the propagation (`cover_prop`) needs a start and a full turn of the cycle. A two-line window has neither.

**Decisive open step (named).** *Union-to-single at one edge.* XE gives the union cover ⊤ ≤ ⨆_i F(m_i,⊤) by points of
R_1 (`phi_top_of_xe`, proved). EGS⊤_XE asks for one point of R_2 whose gfp holds two consecutive lines. In
contradiction mode, with the normal form `hingeTop_le_a_iff`: for every edge i and every y ∈ R_2, the least
F(y,·)-prefixed T ≥ λ_i ⊔ λ_{i+1} is not fixed. The open step is to derive a contradiction from this for the points of
R_2 that XE makes available. Stored models locate them (samples, not evidence): in 128 of 129 stored XE-world J_C = ⊤
cycles a witness has the form y = a(z) with z ∈ R_1, m_i ≤ z. a(m_j) never works (0/129), and rows' gfps rarely do
(20/129). So the R_1 → R_2 step through a(·) is where the second line enters. Do not freeze this into a named-witness
rung: it already fails on one stored HU_0 ∧ XE cycle.

**Probe report lines (exact, enc438; replays lib438 + check438).**
```
EGS⊤ world-free | 72 gl_U7_R3_s4 (exact) | ∃ edge ∃ y ∈ R_2; SAT = fails
  J_C = ⊤: models yes | candidate FAILS (r2, SAT 42.3 s, cex/egs_nowrld_72.json) | -> refuted (world-free)
EGS⊤_HU0 | 72 (exact) | SAT = fails
  J_C = ⊤: models yes (stored m_URN_HU0_72) | failures 0 (r3 UNSAT 134.7 s) | mutants: CGS⊤_HU0 fails (stored m_URN_HU0_72),
  EG-flat fails (stored direct429/t_SC+HU0+XE+JSU_72) -> provisional at 72; 2⁷ and 96 owed
EGS⊤_XE (LEAD) | 72 (exact) | SAT = fails
  J_C = ⊤: models yes (stored t_SC+XE+JSU_72) | failures 0 (r4 UNSAT 31.6 s) | mutant EG-flat_XE fails (stored t_SC+XE+JSU_72) -> holds with power
EGS⊤_XE (LEAD) | 2⁷ gl_U7_R5_s5, cube A9 (exact) | SAT = fails
  J_C = ⊤: models yes (r6) | failures 0 (r5 UNSAT 633.5 s) | mutant EG-flat_XE FAILS (r6 SAT 50.0 s, cex/egf_xe_A9.json) -> holds with power
EGS⊤_XE | 2⁷ cubes A5 / A20 / A24 / B′ (exact, declared extra runs) | SAT = fails
  J_C = ⊤: failures 0 (A5 UNSAT 294.5 s, A20 UNSAT 497.9 s, A24 UNSAT 849.2 s, B′ UNSAT 1494.5 s) -> holds on every cube (power from A9's mutant; the split is statement-independent)
EGS⊤_XE | 96 gl_U7_R8_s8 (exact, declared extra run) | SAT = fails
  J_C = ⊤: models yes (stored s431_cgstop_xe) | failures 0 (x5 UNSAT 1042.5 s) | mutant CGS⊤_XE fails (stored s431_cgstop_xe) -> holds with power
```
Status: **provisional, one encoding**. It holds with power at 72, 96 and on 2⁷ (all five cubes), the whole J_C = ⊤ corpus. A second, independent encoding is owed (the worker's bk-style element encoding, with
exact stages or with the escape used only one-directionally).

## Other programmes

### P2. CGS⊤_e in contradiction mode, through the hub-miss normal form

**Candidate (on file, O).** CGS⊤_e: HU_0 ∧ XE on J_C = ⊤ ⟹ ∃ y ∈ R_2, F(y,⊤) = ⊤.
- **Proved here:**
  - the payoff `c1World_of_cgsTop`;
  - the normal form `cgsTop_iff_hubCover`: CGS⊤ ⟺ ∃ y ∈ R_2 such that every hub edge atom m_i ≤ u with m_i ≰ y has
    c_{i+1} ≤ m_i ⊔ F(y,⊤);
  - its contradiction form `hubMiss_of_not_top`: if CGS⊤ fails, every y ∈ R_2 misses a hub atom with a failed cover.
- **Placement.** See the ladder audit, item 1. It dominates the HubStage chain as a target.
- **Testability.** Finitely refutable. World HU_0 ∧ XE, non-vacuous at 72, 96 and on all cubes.
- **Mode.** Ladder audit.
- **Limit.** It still names column ⊤.
- **Decisive open step.** One y ∈ R_2 that covers all hub atoms above it. R_2 contains every pin column of an R_1
  point (`mem_two_of_flat_pin`), and a hub atom below y is covered for free (`cover_of_atom_le`). So the step is a
  *finite covering* of at most |{m_i ≤ u}| atoms (3 on every stored HU_0 ∧ XE cycle).
- **Probes.** None new (budget). Bank replay: CGS⊤ holds on all 30 stored HU_0 ∧ XE J_C = ⊤ cycles and on all 86 HU_1
  ones. Owed: the second encoding on cubes A5, A9, A20, A24 (`enc438.py gl_U7_R5_s5.json SC+JTOP+HU0+XE+CGS` with SYMW
  per cube; SAT = CGS⊤ fails). Its mutant, CGS⊤_XE, fails at 96 (s431_cgstop_xe).

### P3. EdgeGfpStage on both branches (answers question 3)

**Candidate (conjectural).** XE ∧ a simple cycle σ (any J_C) ⟹ ∃ σ-edge, ∃ y ∈ R_2 with λ_c ⊔ λ_e ≤ a(y).
- **Payoff.** `c1World_of_edgeGfpStage` does not use J_C = ⊤. Under HU_1 it would close C1 (world) at k = 2 on both
  branches with one statement: the J_C ≠ ⊤ branch would no longer need HDX.
- **Placement.** Implied by CGS under HU_1 (CGS is decided on the corpus, so the HU_1 form holds there). Under XE alone
  it is new.
- **Stored evidence only (not evidence):** J_C ≠ ⊤ cycles hold EGS in the HU_0 world (198/198), HU_1 (162/162) and XE
  (5/5). It fails on 4 no-world cycles (brief415 g_cal48 ×2, brief417 m_AH2_lat_gen28, brief428 g28_noHU_AUA), so the
  world is needed there too.
- **Probes owed.** `enc438.py LAT SC+XE+EGN` (no JTOP) on 72, 84, 92, 96, gl_U8_R6_s7 and the five cubes; mutant
  `SC+XE+EGF`. Lattice files: verdict420/gl_U8_R3_s2.json, gl_U8_R5_s6.json, gl_U8_R6_s7.json.
- **Mode.** Set-aside reversal: the ⊤ branch and the J_C ≠ ⊤ branch were split at §34.3z⁴¹⁵ because the J-column
  rungs died. Two lines carry no J, so the old reason does not apply.
- **Limit.** The J_C ≠ ⊤ branch has no UF, and its proofs use T* (jointBound), not ⊤.

### P4. Contradiction mode at the hub (question 1): the failing step, named

`hub_not_mem_two` (proved): u ∉ R_2 ⟹ no x ∈ R_1 pins column u and u ≰ a(z) for every z ∈ R_1. The hinge outputs
(`hingeOut_row`) and the pins of `pin_of_noOut_row` live at the columns U_c = hingeTop(d, λ_c, λ_p).
- **Failing step:** transfer from column U_c to column u. No inequality links them: in the stored J_C = ⊤, HU_0 ∧ XE
  models, U_c ≤ u at 3 of 205 rows, u ≤ U_c at 29 and neither at 173 (samples).
- No candidate is proposed: this is the §34.3z⁴³⁷ verdict restated as the failed step of contradiction mode.
- Question 2 (z fixed by u and d alone): the stored HU_1 J_C = ⊤ cycles show F(d,u) ≤ d in 19/86, u ≤ a(d) in 4/86,
  u ≤ a(F(d,u)) in 5/86 (samples). Under HT at d with h(u) ≥ 4, F(d,u) ≤ d is excluded (frontier). No canonical point
  survives; the refuted list (HubInt, HubBelow, HubUc, HubFd) already covers the intervals [d, u] and ↓U_c.

## Probe scripts

- `probes/enc438.py` = verdict436/enc436w.py + columns, written into a copy:
  - **Core encoding.** JI bits f[x][y][p] encode F. Stages r[j] are exact in both directions. Cycle: flag SC (one
    simple cycle via SCv successor variables). JTOP: J_C = ⊤.
  - **EGN.** G2[j] ∨ ¬r2[y] ∨ ¬ga[y][j] forces G2[j] true whenever some y ∈ R_2 has j ≤ a(y). Each σ-edge with line
    selectors λ_c = y0, λ_e = y1 then forbids G2[y0 ⊔ y1]. G2 is used only negatively and is forced, so UNSAT is sound.
    SAT = EGS fails on σ.
  - **EGF.** The same with R_1 (the flat relative, the calibrated mutant).
  - **EGA.** Some σ-edge has no witness (the every-edge form; not run).
  - **Replay.** Every SAT model is checked by vrf405/vrf416 (inherited) and by lib438 with σ read from SCv.
  - **Column audit.** On the fixed stored model t_SC+HU0+XE+JSU_72: EGF SAT, EGN UNSAT, CGS UNSAT, matching lib438.
- `probes/lib438.py`: brute force written from the statements (stages, lines, rows, edges, pins, HT, hingeTop, U_c,
  HO2, `analyse`, `simple_cycles`, `EG`).
- `probes/check438.py`: a second, self-contained brute-force checker (no shared code) for every saved counterexample.
  It agrees with lib438 on the two cex files and on four stored models.
- `probes/replay438.py`: replay over all stored models (every simple cycle inside the stored S), per world and branch.
- Runs and every SAT/UNSAT: `runs/runs.txt`. Budget: 5 counted runs (r2–r6), one stopped run (r1, no result, not
  counted) and 5 declared extra runs (x1–x5: the lead on cubes A5, A20, A24, B′ and at 96).

## Pushes owed

- EGS⊤_XE: a second encoding on 72, 96 and the five cubes, and the every-edge form EGA (stored: every edge has a witness
  on all 159 stored J_C = ⊤ cycles).
- EGS⊤_HU0: cubes A9 first, then the other cubes and 96.
- P3 on J_C ≠ ⊤: 72, 84, 92, 96, gl_U8_R6_s7 and the cubes.
- Room: cycle length and width beyond 2⁷ are not reachable on this corpus. No generic lattice with a J_C = ⊤ XE model
  above 128 elements is on file.

## Already failed (do not repeat)

- **Named-witness shapes.**
  - On J_C = ⊤: HubUc, HubFd, z above an output, z ≥ d ⊔ x, z = ⋁ outputs ⊔ d (§34.3z⁴³⁷, s437_hubuc_hu1_k2_U7R3,
    s423_ajd_hu1_k2_U7R3).
  - Outputs: HOT, HOS, HOE, HP2, HTU, SEPB, CLP (brief436/cex/refutations436.json).
  - Hub intervals: HubInt, HubBelow, either route alone inside [d, u] (§34.3z⁴³²–⁴³³).
  - Canonical atoms EA/TA/HA/BHA (§34.3z⁴³¹); h(u) = 4 (s430_u4); AU (s423_hc2, s425_hj2a).
- **Fixed targets and worlds.**
  - TopJoin(2) (⊤ ∈ R_2) and TopCore from HU_0 + XE (s429_topcore_hu0xe).
  - HubStage_e, TopCore_d, HubOrCore, TopCore_XD (s431_*); HAS_e (s433_hubatomstage_A9).
  - HubStage_E/O/T (s434_*, s433_*); CGS⊤ under XE alone (s431_cgstop_xe).
- **New here:**
  - EGS world-free (cex/egs_nowrld_72.json);
  - EG-flat under XE (cex/egf_xe_A9.json, plus stored direct429/t_SC+XE+JSU_72);
  - EG-flat under HU_0 ∧ XE (stored direct429/t_SC+HU0+XE+JSU_72).
- **Do not look for** the closure of λ_p under F(d,·): it is not a world property (5/34).

## Hard constraints

- Sharpness:
  - EGS needs a world: it fails world-free at 72.
  - Its flat relative fails in the lead's world (72, A9).
  - CGS⊤ fails under XE alone (96): a proof of the lead cannot go through ⊤.
- Design rules on file:
  - a C1 proof must use an entry clause of `tight_succ_iff` (R_k low or a(R_k) low);
  - no rung may name the witness relative to one structure (§4);
  - UF holds off the hub only at ⊤.
- The encoder's stage literals are exact (enc43x). The bk-style stage literals are only upward-forced: never use them
  as an escape.

## Formalization order

1. Already done (Brief438.lean):
   - `mem_two_of_flat_pin` and `hub_not_mem_two`;
   - `cover_of_atom_le` → `hubMiss_of_not_top` → `cgsTop_iff_hubCover`;
   - `c1World_of_cgsTop` and `c1World_of_edgeGfpStage` → `c1World_of_edgeGfpStageXE` / `c1World_of_edgeGfpStageHU0`.
2. For the worker: move these into `lean/Mordor/` (a file after HubAtom.lean). The only imports they need are in
   `Mordor`.
3. The lead's open step, smallest piece first: prove EGS⊤_XE on a cycle of length 3 in 2⁷ (the triangle cube A5
   shape), then in general.
4. No sorry, no new axioms, no native_decide.

## Expected report

One verdict per programme, in this taxonomy: proves / conditional lemma / normal form / new conjecture / collapses
onto X / restatement / refuted / untestable here / vacuous here.
- **Lead EGS⊤_XE:** `conditional lemma` (`c1World_of_edgeGfpStageXE`, proved) plus `provisional` or `new conjecture`
  after the second encoding (the brief's encoding is exact and UNSAT at 72, 96 and all five cubes). World-free form
  `refuted`.
- **P2:** `normal form` (`cgsTop_iff_hubCover`, `hubMiss_of_not_top`, proved) plus `conditional lemma`
  (`c1World_of_cgsTop`). CGS⊤_e stays `new conjecture` until the cube encodings are owed no longer.
- **P3:** untested here (stored evidence only).
- **P4:** `restatement` of §34.3z⁴³⁷ as the failed step of contradiction mode.

Ladder update: C1 (world) ⟸ EGS⊤_XE [P] and ⟸ EGS⊤_HU0 [P] on J_C = ⊤; C1 ⟸ CGS⊤ [P] ⟸ UStage2⊤, TopCore, HAS;
HAS_HO sits between HubStage_HO and C1.

## Frontier corrections

1. **§3 (J_C = ⊤ block) omits CGS⊤ as a rung.**
   - CGS⊤ (J_C ≤ a(y) on J_C = ⊤) lies between C1 (world) and UStage2⊤, with payoff `c1World_of_cycleGfpStage`
     (named `c1World_of_cgsTop` here).
   - UStage2⊤, TopCore, HAS and HubStage_* all imply it.
   - CGS⊤_e appears only as a side entry (line 677). It should be the branch's weakest-world open rung, above the
     HubStage chain.
2. **The "payoff gap … no rung in the gap yet (§⁴³³)" entry is stale.** EGS⊤_XE / EGS⊤_HU0 fill it (provisional), with
   payoffs `c1World_of_edgeGfpStageXE` / `c1World_of_edgeGfpStageHU0` (Brief438.lean).
3. **Stale text kept in place.**
   - §2b UStage2⊤ (line 282) keeps "Stale (§34.3z⁴⁰⁵): NO ROOM ON ANY CORPUS …" next to its replacement.
   - §7 (line 1117) keeps "no corpus gives UStage2⊤ room (stale …)".
   - Both break the snapshot rule: delete them.
4. **"The J_C = ⊤ branch exists only on 72, 96, 2⁷" is world-dependent.** Simple J_C = ⊤ cycles with XE, and with HU_0,
   exist on gl_U8_R4_s3_downJ (36) and gl_U8_R2_s1_down48 (48) (runs.txt, vacuity runs). There the EG/CGS mutants do
   not fail, so those lattices are silent, not empty.
5. **Stored refutations are missing from the bank.**
   - direct429/t_SC+HU0+XE+JSU_72.json and direct429/t_SC+XE+JSU_72.json refute EG-flat (flat y with two consecutive
     lines below a(y)) in the HU_0 ∧ XE and XE worlds.
   - Bank them with brief438/cex/egs_nowrld_72.json (EGS world-free) and brief438/cex/egf_xe_A9.json (EG-flat_XE on
     cube A9).
6. **§8 NEXT should name the fixed target as half of the signature,** not the witness alone (see Failure signature).
   Its decisive step ("from the hinge outputs, produce a flat z with u ≤ a(z) or F(z,u) ≤ z") is a step of a dominated
   rung (ladder audit, item 2).
7. **§2b HubStage_HO entry:** "power on 2⁷ only" is correct as stated. Add that HO2 is needed only for the target u:
   CGS⊤_e, whose conclusion suffices for the branch, holds without it (two encodings at 72, 96, B′; one on the other
   cubes).
