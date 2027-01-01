# Brief run 72 (brief436): consume the hinge's OUTPUT, not its input

## Repository and pin

/home/user/mordor at commit 69622b5 ("§34.3z⁴³⁵ direct round: HubStage_H2 ..."), read-only. Everything written by this
brief is under experiments/amalgamation/brief436/:
- Hinge436.lean (Lean, compiles with `import Mordor`)
- brief.md (this file)
- probes/
- runs/ (runs.txt is the complete log)
- cex/refutations436.json

## Mission

Stop localizing the HT hypothesis at d until it matches hingeK_U's input. Instead, prove the part of the hinge that
needs neither the second line's closure nor a height-2 point, and state the hub target in terms of that hinge's
OUTPUT.

## Frontier (checked at source)

**Setting, k = 2.**
- h is height.
- λ_q is the first element of height ≤ 3 on (F q)^i ⊤.
- Rows are height-2 q < λ_q.
- Row edge b0 → b1: b1 ≠ b0, b1 ≤ λ_b0, λ_b1 ≠ λ_b0.
- σ is a simple cycle of rows. J_C = ⋁ λ_c. Edge atoms are m_i = c_i ⊓ c_{i+1}.

**Maps and stages.**
- a(x) = gfp F(x,·); b(y) = lfp F(·,y).
- R_0 = ↓⊥; R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j)).

**HT conditions.**
- HT at s: F(s,B) ≰ s for every B ≥ s with h(B) ≥ 4. A pin is a failure of HT.
- HU_j = HT at every s with h(s) ≤ j (`HU`, StageNB.lean:103, with k = 2 giving `k + 1 < height B`).
- XE = HT at σ's edge atoms.

**Hub.** u = F(⊥,⊤) and d = F(⊥,u).

**Hinge top.** hingeTop F s L₀ L₁ = sInf{T : L₀ ≤ T, L₁ ≤ T, F s T ≤ T}. See `hingeTop_spec` and `hingeTop_le` in
QDom.lean.

**Established results used** (all read at source):
- `c1World_of_uStage2top` (HubUF.lean:285): abstract cycle data plus `F ⊥ ⊤ ∈ Rk F 2` under `HU F H 2 1` ⟹ no cycle
  when R_3 is tight. UF is discharged inside it by `uf_of_cycle_hu`.
- `hingeK_gen_U` / `hingeK_U` (HingeRegion.lean:39–92).
- `landing_closed` (HingeCover.lean:173): s ≤ x ⟹ (F x)^[i] ⊤ is closed for F s.
- `eq_of_le_of_height_ge` (LateParent.lean:4095) and `height_strictMono` (GapPotential.lean:47).

**Open target (frontier §3, lines 657–666).** On J_C = ⊤:

C1 (world) ⟸ UStage2⊤ [P] ⟸ HubStage_d ⟸ HubStage_R ⟸ HubStage_2 ⟸ HubStage_H2 [O].

HubStage_H2 reads: simple σ, J_C = ⊤, HU_0, XE, and XH2 ⟹ u ∈ R_2. XH2 says: if d is an atom lying in two σ-rows,
then for every σ-row c ∋ d with σ-predecessor p, there is no pin of d at any B with h(B) ≥ 4 and
λ_c ≤ B ≤ U_c := hingeTop(d, λ_c, λ_p).

## What hingeK_gen_U's proof actually uses (answer to question 1)

I read the proof line by line.
- **hc₁** (closure of L₁ under F s) is used once, in `step1`, to show ¬ L₀ ≤ F s U ⊔ L₁.
- **The height of b** is used once, to identify ψ = F s w ⊔ s with b.
- **L₁ itself** enters only through U: it makes U a high column strictly above L₀.

The core of the proof is a **hinge point**: w is a minimal-height column in [L₀, U] with F s w ⊔ L₀ ≤ w and h(w) ≥ 4.
That core needs only:
- hc₀ (L₀ closed);
- h(L₀) = 3;
- s ≤ L₀;
- U F_s-prefixed with U > L₀;
- HT at s on the high columns of [L₀, U].

Its conclusion is: some ψ with s < ψ ≤ L₀ has ψ ≤ F s U ⊔ s.

This is proved in Lean below as `hingePoint`. It applies at s = d, L₀ = λ_c, U = U_c in **both** obstructed cases,
because λ_c is closed by `landing_closed` (d ≤ c) and U_c > λ_c (λ_p ≰ λ_c):
- In case (i) (L₁ = λ_p with d ≰ p), nothing about λ_p's closure is needed.
- In case (ii) (L₁ = λ_{c′}), nothing about a height-2 b is needed; the conclusion is a point ψ of height ≥ 2 in (d, λ_c].

The weaker closure is not a world property, so it is not the route. In the b-form, hc₁ can be weakened to the
separation ¬ L₀ ≤ F s U ⊔ b (`hingeK_sepb`; hc₁ gives it: `sepb_of_closed`). But on the stored HU_1 models where d is an
atom in two σ-rows (34 models; samples only), the closure CLP of λ_p holds on 5 and the separation SEPB also on 5. As
hypotheses both are refuted by the bank (CLP 5, SEPB 6 counterexamples, table below).

**What case (ii)'s conclusion is, and whether it suffices.** The output at the pair top, s < λ_c ⊓ (F(d,
hingeTop(d,λ_c,λ_{c′})) ⊔ d), is true under HT. It does **not** suffice: HubStage_HP2 is refuted by 4 banked models.

## Ladder audit

Each arrow on the J_C = ⊤ chain below UStage2⊤ is a hypothesis weakening: XDA ⟹ XDR ⟹ XD2 ⟹ XH2. Each is placed
correctly, because HU_1 ⟹ HU_0 ∧ XE ∧ XDA (d, the edge atoms and the relevant points have height ≤ 1).

**New, proved.** XH2 ⟹ HO2 (`hingeOut_row`, `hingeOut_cycle`). So a new rung sits BELOW HubStage_H2:
- **HubStage_HO**: simple σ, J_C = ⊤, HU_0, XE, HO2 ⟹ u ∈ R_2.
- HO2: if d is an atom in two σ-rows, then for every σ-row c ∋ d with predecessor p, d < λ_c ⊓ (F(d, U_c) ⊔ d).
- In a distributive lattice the HO2 condition is λ_c ⊓ F(d, U_c) ≰ d, i.e. some join-irreducible x ≤ λ_c with x ≠ d
  has x ≤ F(d, U_c).
- **Placement:** HubStage_HO ⟹ HubStage_H2 ⟹ … ⟹ C1 (world). The whole chain HubStage_HO ⟹ C1 (world) is one Lean
  theorem, `c1World_of_hubStageHO`, with the HT at d consumed inside.

**Strictness (corrections to the frontier).**
- (a) HO2 is strictly weaker than XH2 as a hypothesis: runs/m_s72_HO2XHN.json (72, HU_0, XE, u ∈ R_2) has HO2 true and
  XH2 false. The worker's vrf435 agrees: XH2 False, XDH False, XD2 False, XHP True. The same holds at 96:
  runs/m_s96_HO2XHN.json (SAT 281.6 s) has HO2 true and XH2, XHP, XD2 all false (lib436 and vrf435 agree). So
  HubStage_HO is strictly stronger than HubStage_H2.
- (b) The strictness of H2 over HubStage_2 **is** established by a stored model. brief433/runs/m_S72a.json has XD2
  false and XH2 true, with HU_0, XE, u ∈ R_2 (lib436 and vrf435 agree). The frontier's "not established" (line 665;
  direct435/runs.txt line 25) missed brief433's run directory.
- (c) XH2 and XHP are incomparable: m_S72a has XH2 and not XHP; m_s72_HO2XHN has XHP and not XH2.

**Pointless rungs: none found, but one redundancy.** HubStage_d, _R and _2 are now implied by a single proved-payoff
statement (HubStage_HO). A worker need not test them further; they remain placed.

**Gap rung (frontier §3, line 675).** c1World_of_cycleGfpStage needs only two distinct height-3 points below a(y) for
some y ∈ R_2. On every stored J_C = ⊤ model (121, including the 12 with HU_0, XE and u ∉ R_2), some y ∈ R_2, and on all
but one even some flat y, has two distinct height-3 points below a(y) (samples only). This is FlatGfp(2) / GfpStage(2)
restricted to J_C = ⊤. FlatGfp(2) is decided at 72–96 (frontier line 269) but **not on 128**, the only corpus beyond
96 with J_C = ⊤ cubes. It is not pursued here; it is listed as Programme 3's alternative.

## Reuse (real names)

- HingeRegion.lean: `hingeK_gen_U` (the proof pattern), `hingeK_U`, `hingeTop`.
- QDom.lean: `hingeTop_spec`, `hingeTop_le`.
- HingeCover.lean: `landing_closed`.
- HubUF.lean: `c1World_of_uStage2top`, `uf_of_cycle_hu`, `cover_prop`, `cover_of_hub_miss`, `hub_mem_two_of_pin`,
  `botImage_hub_mem_one`.
- HubAtom.lean: `c1World_of_hubAtomStage`.
- CycleAtom.lean: `c1World_of_cycleGfpStage`, `edgeAtom_mem_one` (edge atoms are in R_1). By a similar argument (my
  remark, not a lemma on file) a hub atom d is in R_1: F(⊥,d) ≤ F(⊥,u) = d, so F(⊥,d) ∈ {⊥, d}.
- SideEntry.lean: `mem_succ_of_a`, `mem_succ_of_le_b`.
- Height lemmas: `eq_of_le_of_height_ge`, `height_strictMono`.
- **New (Hinge436.lean):**
  - `hingeColumn`, `hingePoint`, `hingePoint_iff`, `pin_of_noHingePoint`
  - `hingeK_sepb`, `sepb_of_closed`, `hingeK_U'`
  - `hingeOut_row`, `pin_of_noOut_row`, `hingeOut_cycle`, `c1World_of_hubStageHO`

## Lean results (Hinge436.lean)

All declarations compile with `cd lean && lake env lean …/brief436/Hinge436.lean`: no sorry, no axiom, no
native_decide. `#print axioms` gives [propext, Classical.choice, Quot.sound] for all, except `hingePoint_iff` and
`sepb_of_closed`, which give [propext, Quot.sound].

- `hingeColumn`: L₀ closed for F s, h(L₀) = k+1, L₀ < U, F s U ≤ U ⟹ ∃ w ∈ [L₀, U] with h(w) > k+1 and F s w ≤ L₀.
  No HT is needed.
- `hingePoint`: adds HT at s on the high columns of [L₀, U] and s ≤ L₀ ⟹ ∃ψ, s < ψ ≤ L₀, ψ ≤ F s U ⊔ s.
- `hingePoint_iff`: (∃ψ, s < ψ ∧ ψ ≤ L ∧ ψ ≤ X ⊔ s) ↔ s < L ⊓ (X ⊔ s).
- `pin_of_noHingePoint`: L₀ ⊓ (F s U ⊔ s) ≤ s ⟹ a pin F s w ≤ s at a high w ∈ [L₀, U]. This is contradiction mode, with
  no HT.
- `hingeK_sepb`: b of height k, s ≤ b ≤ L₀, and ¬ L₀ ≤ F s U ⊔ b ⟹ b ≤ F s U ⊔ s.
- `sepb_of_closed`: hc₁, b ≤ L₁ and ¬ L₀ ≤ L₁ ⟹ ¬ L₀ ≤ F s (hingeTop F s L₀ L₁) ⊔ b.
- `hingeK_U'`: hingeK_U re-derived from the two above. This audits the reading.
- `hingeOut_row`: s ≤ x, L₀ = (F x)^[i] ⊤ of height k+1, x ≤ L₀, **any** L₁ ≰ L₀, and HT on the region
  ⟹ s < L₀ ⊓ (F s (hingeTop F s L₀ L₁) ⊔ s). This covers cases (i) and (ii).
- `pin_of_noOut_row`: the same setting without HT; failed output ⟹ a pin in the region.
- `hingeOut_cycle`: the above for the abstract cycle data, at row c(i+1) with predecessor c(i).
- `c1World_of_hubStageHO`: the conditional payoff. Suppose that under `HU F H 2 1` every cycle yields the data of
  `c1World_of_uStage2top`, and that the output at every row through d (when h(d) ≤ 1) implies `F ⊥ ⊤ ∈ Rk F 2`. Then
  there is no cycle when R_3 is tight.

## Lead programme: HubStage_HO

**Candidate lemma (conjectural).**
- **Setting:** let L be a finite distributive lattice, k = 2, F monotone in both arguments, σ a simple cycle of rows
  with J_C = ⊤, u = F(⊥,⊤) and d = F(⊥,u).
- **Hypotheses:** HU_0, and HT at every edge atom of σ.
- **Condition HO2:** if d is an atom lying in two distinct σ-rows, then for every σ-row c ≥ d with σ-predecessor p,
  λ_c ⊓ F(d, hingeTop(d, λ_c, λ_p)) ≰ d.
- **Conclusion:** u ∈ R_2.

**Conditional payoff (proved: `c1World_of_hubStageHO`).**
1. Under HU_1, d ≤ c(i+1) and h(d) ≤ 1 give HT at d at every high B ≥ d. In particular it holds on the region
   [λ_{c(i+1)}, U].
2. Closure of λ_{c(i+1)} for F d comes from the cycle data (`hcl`, which is `landing_closed`).
3. λ_{c(i)} ≰ λ_{c(i+1)}: the two lines are distinct and both have height 3.
4. `hingeOut_cycle` gives the output, so the hypothesis yields u ∈ R_2.
5. `c1World_of_uStage2top` then gives C1 (world).

So HubStage_HO ⟹ C1 (world) on J_C = ⊤. The bare HO2 form (guard "two rows") is stronger than the Lean hypothesis's
form (guard h(d) ≤ 1 only), so the Lean theorem accepts any proof of HubStage_HO.

**Placement.** HubStage_HO ⟹ HubStage_H2 is proved (XH2 ⟹ HO2, `hingeOut_row`), and is strict (m_s72_HO2XHN).

**Testability.** Finitely refutable.

**Hypothesis world.** HU_0 ∧ XE ∧ HO2 has models: 72 SAT in 5.5 s (m_v72_HO2.json, an HU_1 model), and 69 stored
models. The J_C = ⊤ branch exists on 72, 96 and the 2⁷ cubes.

**Counterexample anatomy (from the 12 banked u ∉ R_2 models):**
- d is an atom and not an edge atom, lying in 2–3 pairwise non-adjacent σ-rows.
- At each failing row the output is empty: λ_c ⊓ F(d,U_c) ≤ d. Mostly F(d,U_c) = d = F(⊥,U_c), so the pin sits at
  U_c itself, which is often λ_c ⊔ λ_p of height 4. Sometimes U_c has height 5 (>E in anat436).
- A counterexample to HubStage_HO needs a σ-row through d whose output is non-empty at U_c and yet u ∉ R_2. On 2⁷ this
  needs length ≥ 7 with d in two rows; every cube has such cycles.

**Probe (exact, enc436; SAT = counterexample).**

```
HubStage_HO | gl_U7_R3_s4 72, gl_U7_R8_s8 96, gl_U7_R5_s5 2^7 cubes A5 A9 A20 A24 B' (exact) | forall sigma, SAT = HU_0, XE, HO2, u notin R_2
  2^7 (localization branch): hypothesis models yes (69 stored incl. 2^7) | candidate failures 0 (UNSAT in all 5 cubes:
        A9 159.9 s, A5 332.4 s, A20 198.6 s, A24 214.9 s, B' 456.0 s)
        | mutants (nearest refuted relatives, banked, on cube A9 and the other cubes):
          HOT = output at T = top (12 banked failures, incl. s431_hubstage_hu0xe_k2_U7R5_A9, s433_hubstage_xdt_*_A9);
          HOS = output at the successor hinge hingeTop(d, lam_c, lam_e) (12); HOE = output at SOME row (6);
          HP2 = output at the pair hinge (4); HTU = HT at d only at U_c itself (2: s433_hubatomstage_*_A9, s434_hubstage_xde_*_A9)
        -> holds with power (provisional: one encoding; worker's independent encoding owed)
  72: UNSAT 24.9 s; 96: UNSAT 370.4 s | mutants fail only on 2^7 (HubStage_e holds at 72, 96) -> silent on the localization
```

Bank replay: HO2 has 69 models in the HU_0 + XE world with 0 failures. Flag audits: on fixed models HO2 behaves as
computed (runs.txt §C).

**Mode.** Signature inversion. The hypothesis is the hinge's output, not its input; every previous rung localized the
input.

**Limit.**
- HO2 still fixes U_c = hingeTop(d, λ_c, λ_p). The successor hinge (HOS) and the top (HOT) are refuted.
- The proof of HubStage_HO must use the output's position below the prefixed U_c, i.e. F(d, U_c) ≤ U_c. Transport by
  monotonicity to ⊤ gives only HOT, and HubStage_T is refuted.

**Decisive open step (named).**

From x ≤ λ_c ⊓ F(d, U_c), with x a JI, x ≠ d, derive a flat z with u ≤ a(z) or F(z,u) ≤ z.

In samples (route436, 41 models of HU_0 + XE + HO2 with d in two rows and u ∈ R_2):
- some flat z ≥ d routes u in 41 of 41;
- the ψ of a row through d routes u in only 14;
- a(d) = ⊥ in all;
- the b-route at d (F(d,u) ≤ d, i.e. a pin of d at u) is blocked under HU_1 whenever h(u) ≥ 4.

The step is therefore: the output point ψ_c = d ⊔ x (height 2, a row-like point through d in λ_c) together with
UF (F(u,⊤) = ⊤) must give a flat z whose gfp covers u. It is **not** at a named object: the samples show no single
named witness (ψ routes in 14 of 41). A proof should produce z by the cover argument of `uf_of_cycle` applied with ψ_c
in place of the rows.

## Other programmes

### P2: HubStage_HOW, the output into the in-edge column

**Candidate.** As HubStage_HO, but with HOW in place of HO2. HOW: (λ_c ⊔ λ_p) ⊓ F(d, U_c) ≰ d at every σ-row c ∋ d.

**Placement.** HO2 ⟹ HOW trivially (λ_c ≤ λ_c ⊔ λ_p), so HubStage_HOW ⟹ HubStage_HO ⟹ … ⟹ C1 (world). The Lean
payoff follows by composing with `c1World_of_hubStageHO` (one-line hypothesis weakening; not written).

**Why it is worth a programme.** The output may lie in λ_p rather than λ_c. This is the form that talks only about
the in-edge column E_c = λ_c ⊔ λ_p, where the cover argument of `uf_of_cycle` (`cover_prop`, `cover_of_hub_miss`)
lives. HOL (output in λ_c or λ_p) sits between the two.

**Probe.**

```
HubStage_HOW | gl_U7_R5_s5 cube A9 (exact) | forall sigma, SAT = HU_0, XE, HOW, u notin R_2
  2^7: hypothesis models yes (69 stored) | candidate failures 0 (UNSAT 146.5 s) | mutants HOT/HOS/HOE/HP2 banked failures on A9
  -> holds with power on A9 (provisional; other cubes, 72, 96 and a second encoding owed)
```

Separation: HOW ∧ ¬HO2 has no model at 72 (UNSAT 114.4 s) or on cube A9 (UNSAT 1136.8 s). On these corpora HOW = HO2
in the HU_0 + XE world, so P2 currently **collapses onto the lead**: the extra freedom (output in λ_p) never occurs
without output in λ_c. Keep it only if a proof finds HOW the more natural form.

**Decisive step.** The same as the lead's, with x ≤ E_c.

**Mode.** Signature inversion (relaxing the output's line).

### P3: contradiction mode, u ∉ R_2 ⟹ a pin at the top of some hinge region

**Candidate (to test).** In the world HU_0 ∧ XE ∧ u ∉ R_2 on J_C = ⊤, with d an atom in two σ-rows, some σ-row c ∋ d
has a pin of d at a high column of [λ_c, U_c].

This is exactly ¬HO2 ⟹ pin (`pin_of_noOut_row`, proved, no HT), composed with the lead. The content to find is where
the pin sits.
- In the banked failures (anat436), the failing rows mostly have F(d,U_c) = d. That is a pin at U_c itself, often
  λ_c ⊔ λ_p of height 4.
- It is not always there: HTU, "HT at U_c only", is refuted by 2 banked models, where the pin lies strictly inside the
  region and U_c has height 5.

So the contradiction-mode normal form is "the region [λ_c, U_c] holds a pin", and no single column works.

**Status.** Needs direct proof. Its pay-off route is the lead's.

**Alternative (gap rung).** FlatGfp(2) restricted to J_C = ⊤ on 128. It is not decided on 128 (frontier line 269). It
would close the branch via `c1World_two_of_flatGfp` and needs no hub statement. Not probed here.

### Question 3 (the UF + cover payoff)

With the outputs ψ_c ≤ F(d,U_c) ⊔ d at the rows through d, and UF F(u,⊤) = ⊤, the intended chain is:
- cover_prop: J_C = ⊤ is covered by hinge pieces;
- cover_of_hub_miss: if u misses, some piece is uncovered;
- then contradiction.

The step that fails is turning ψ_c ≤ F(d,U_c) ⊔ d into a statement about F(z,·) for a **flat z above d**:
- F(d,·) ≤ F(z,·) for z ≥ d, but z must be in R_1.
- The only flat points known above d in the banked failures do not route u (HubInt and HubBelow are refuted).
- The output gives ψ_c ≤ F(d, U_c) ⊔ d ≤ F(z, U_c) ⊔ z, which places ψ_c below a **prefixed column of z**, not below
  a(z).
- Converting it to ψ_c ≤ a(z) needs U_c ≤ a(z), i.e. λ_c ⊔ λ_p ≤ a(z) (`hingeTop_le_a_iff`). That is an ARoute-type
  anchored statement, and ARoute-for-every-edge is refuted (s417_arouteall_*).

**Named failing step:** Out ⟹ U_c ≤ a(z) for some flat z ≥ d.

## Probe scripts (probes/)

- **lib436.py**: independent brute force from the statements. It computes:
  - heights, a by iteration from ⊤, b from ⊥;
  - the stages R_j;
  - λ, rows, the edges of σ, HT and pins, hingeTop;
  - analyse(model): σ simple with real edges, J_C, u, d, HU_0/HU_1, XE, u ∈ R_2, the rows through d.
- **bank436.py**: scans the bank and the run directories of rounds 423–435, brief433 and brief436. It keeps models with
  ≥ 72 elements and one J_C = ⊤ cycle of real edges, then evaluates these hypotheses per model:
  - XDR, XH2, XHP, HO2, HOL, HOW, HOT, HP2, HTU, HOS, HOE, HOx, HOy, SEPB, CLP;
  - the table is over the HU_0 + XE world.
- **enc436.py** = direct435/enc435.py (JI-bit encoding, exact stages) plus these flags:
  - **HO2**: for each atom t, row c ≥ t, σ-edge p → c, y0 = λ_c, y1 = λ_p, and each T ≥ y0, y1, add the clause
    [d = t ∧ t in a second σ-row ∧ λ_c = y0 ∧ λ_p = y1 ∧ F(t,T) ≤ T ∧ (every T′ ≥ y0, y1 with T ≰ T′ is not
    prefixed)] ⟹ ∃ JI x ≤ y0, x ≠ t, x ≤ F(t,T).
    - This clause fixes T = U_c exactly.
    - The literals PQ6 (prefixed), isd6 (d = t) and two6 are forced true whenever their property holds.
    - WQ6 is a one-directional escape.
  - **HOT**: the same output at T = ⊤.
  - **HOW**: the output JI below y0 ⊔ y1.
  - **HON / XHN**: existential separation witnesses. HON = HO2 fails at some row; XHN = a pin in a hinge region.
  - The replay calls lib436 and bank436 on the returned model.
- **anat436.py, route436.py**: anatomy, samples only.
- The worker's vrf435.py is copied unchanged and was used as a second replay.

All report lines are above; runs.txt holds the complete log.

## Already failed (do not repeat)

**Refuted before this brief:**
- TopJoin(2), TopCore_d, HubOrCore, either route at u alone.
- HubInt, HubBelow, HAS_e.
- HubStage_e, _T, _E, _O.
- EA/TA/HA/BHA witnesses, h(u) = 4, UR1.
- JointDom, JBridge-A, AU/AUR, ARoute for every edge.

**Added by this brief** (all refuted by existing banked models; listed in cex/refutations436.json):
- HubStage_HOT (12)
- HubStage_HOS (12)
- HubStage_HOE (6)
- HubStage_HP2 (4), which is case (ii)'s output at the pair hinge
- HubStage_HTU (2)
- HubStage_SEPB (6)
- HubStage_CLP (5)

## Hard constraints

- **Sharpness.** HubStage_e (no HT at d) is false on 2⁷ (A9). Any proof must use the hinge region's HT, or the
  output, at the rows through d. Output at ⊤ (HOT) and output at the successor hinge (HOS) do not suffice.
- **Design rules.**
  - Any proof of the lead must use F(d, U_c) ≤ U_c.
  - Witnesses named in advance (a row, ψ_c, a point in [d, u]) are refuted.
- Localization probes need 2⁷ cubes; 72 and 96 are silent on the localization.

## Formalization order

1. Done (Hinge436.lean): hingeColumn → hingePoint → hingePoint_iff → pin_of_noHingePoint → hingeK_sepb →
   sepb_of_closed → hingeK_U′ → hingeOut_row → pin_of_noOut_row → hingeOut_cycle → c1World_of_hubStageHO.
   Suggest moving them into lean/Mordor/HingeRegion.lean unchanged.
2. Next: the one-line weakening c1World_of_hubStageHOW.
3. Then the decisive step as a standalone lemma. For a flat z ≥ d with U_c ≤ a(z), u ≤ a(z) is false in general. Start
   instead from `cover_of_hub_miss` with ψ_c substituted for c.

## Expected report (one verdict each)

The taxonomy is proves / conditional lemma / normal form / new conjecture / collapses onto X / restatement /
refuted / untestable here / vacuous here.

- **Lead, HubStage_HO:** expect `conditional lemma` (c1World_of_hubStageHO is proved; its hypothesis is open) plus
  `new conjecture` once pushed. Pushes owed: a second encoding (bk-style, the worker's) on 72, 96 and all five cubes;
  more height or width when a J_C = ⊤ corpus beyond 2⁷ exists.
- **P2, HubStage_HOW:** `collapses onto` the lead on 72 and A9 (HOW ∧ ¬HO2 has no model there). If it is kept,
  owed: the other cubes, 96 and a second encoding.
- **P3:** `normal form` (pin_of_noOut_row) or `collapses onto` the lead.
- **Audit:** `normal form`. The rung HubStage_HO sits strictly below HubStage_H2 and is proved to imply C1 (world).

## Frontier corrections

1. §3 line 665 and §8: "hingeK_U at s = d blocked" is overstated.
   - hingeK_U's hc₁ and its height-2 b serve only to convert the hinge point into b ≤ F s U ⊔ s.
   - The hinge point itself holds with neither: `hingePoint`, and at a landing line `hingeOut_row`.
   - Obstruction (i) and (ii) block only the b-form, not the hinge.
2. §3 line 665: "strictness over HubStage_2 not established" is wrong. brief433/runs/m_S72a.json has XD2 false and
   XH2 true (HU_0, XE, u ∈ R_2; vrf435 agrees). direct435/runs.txt line 25 has the same error.
3. XH2 and XHP are incomparable (m_S72a versus runs/m_s72_HO2XHN.json).
4. New rung under HubStage_H2: HubStage_HO (strictly stronger as a statement; payoff proved
   `c1World_of_hubStageHO`).
5. New refuted entries: HOT, HOS, HOE, HP2, HTU, SEPB, CLP, each with its bank models (cex/refutations436.json).
6. The closure of λ_p for F(d,·) (and the separation SEPB) fails on 29 of 34 stored HU_1 models with d in two rows.
   The frontier should not suggest deriving it "by another route" as a world fact.
7. The enc436 and enc435 line "SAT means: a cycle set exists…" is inherited from enc417 and does not describe the
   flags (tester rule); the flag semantics are in the headers.
