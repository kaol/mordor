# Brief run 57 — work from above: the per-atom ladder below TriangleRegion is false in general; SomeNextOutQ survives

## Repository and pin

- Repository `/home/user/mordor`, read at `afe3677` ("§34.3z³⁹⁶ direct round: the exit-junction window is its hinge
  outputs (WinOutQ)"). Nothing was checked out, committed or edited outside this directory.
- Everything this run wrote is in `experiments/amalgamation/brief397/` (file list at the end).
- Lean: `ExitCapture397.lean` (imports `Mordor.HeadGap`), compiled with
  `cd /home/user/mordor/lean && lake env lean /home/user/mordor/experiments/amalgamation/brief397/ExitCapture397.lean`.
  No sorry, no new axioms, no native_decide/bv_decide. `#print axioms` gives only propext, Classical.choice and
  Quot.sound for all seven theorems (`runs/lean_ExitCapture397_v3.txt`).

## Mission (one sentence)

Prove SomeNextOutQ(2) on the 6-cycle triangle by searching all small lattices for counterexamples first, then proving
the lemma in Lean. The statement: with region HT at the three carried edges and J ≠ ⊤, some edge atom t has
Q_t = ⊤ or the next atom's carried output at Q_t. The payoff `jointPrefixTop_of_nextOutQ` is already proved here and
gives JointPrefixTop in TriangleRegion's world.

## Frontier

### Definitions (restated; checked against frontier §1 and the commission)

- k = 2. λ_q = the first point of height ≤ 3 on the descent (F q)^i ⊤. A row is a height-2 point q < λ_q. In S, an
  edge c → e means e ≠ c, e ≤ λ_c and λ_e ≠ λ_c, so λ_c = c ⊔ e has height 3. J = ⋁ λ_q over S, and u = F(⊥,⊤).
- A trace-meet edge (c,e,t) has an atom t ≤ c ⊓ e ⊓ u. It is *carried* if some S-edge p → c has t ≤ p, and a *run
  head* otherwise. A change edge has c ⊓ e ⊓ u = ⊥.
- J_t = ⋁ of the lines of the S-rows above t. Q_t = the least F_t-prefixed point above J_t (the meet of all such
  points; `sInf` form in Lean). hingeTop t L₀ L₁ = the least F_t-prefixed point above L₀, L₁.
- **Region HT** at (c,e,t): no pin F(t,B) ≤ t at any B with h B ≥ 4 and λ_c ≤ B ≤ hingeTop t λ_c λ_e. This is the
  `hne` hypothesis of `hingeK_U`.
- **Output at T** at a carried edge (c,e,s) means e ≤ F(s,T) ⊔ s. `hingeK_U` turns region HT at (c,e,s), together with
  the line captures (`land_capture_row`), into outputs at every F_s-prefixed T ≥ λ_c, λ_e.
- **PlaneCap frame:** no world clause, S min1, change-free, ≤ 3 edge atoms, J ≠ ⊤.
- **W_PC:** the frame plus region HT at every carried trace-meet edge. This is the hypothesis world of PlaneCapE,
  PlaneCapQ, QJ and FJ.
- **TriangleRegion's world:** W_PC plus region HT at the run heads.
- **6-cycle triangle:** rows j₃₁ → a → j₁₂ → b → j₂₃ → c → j₃₁, with atoms t₁ ≤ j₃₁, a, j₁₂; t₂ ≤ j₁₂, b, j₂₃;
  t₃ ≤ j₂₃, c, j₃₁.
  - t₁'s run is j₃₁ → a → j₁₂: head j₃₁ → a, carried a → j₁₂.
  - The next atom t₂ has run j₁₂ → b → j₂₃, and its carried edge is b → j₂₃.
  - The junctions are joins of atoms (`junction_eq_sup`).
- **HeadGapQ(t):** Q_t ≠ ⊤ ⟹ a ≰ F(t,Q_t) ⊔ t, at t's head target a.
- **NextOutQ(t)** (new): Q_t ≠ ⊤ ⟹ the next atom's carried output holds at Q_t. For t₁ this reads
  j₂₃ ≤ F(t₂,Q_{t₁}) ⊔ t₂.
- **High / low** (new): t is *high* if Q_t ∈ {J, ⊤}, and *low* otherwise.
- **QJP(t)** (new): Q_t = ⊤, or Q_t = J and F(t′,J) ≤ J for t's next atom t′.

### Established results used (all checked at source)

| result | file | what it gives here |
|---|---|---|
| `hingeTop`, `hingeK_gen_U`, `hingeK_U` | lean/Mordor/HingeRegion.lean | region HT at (c,e,s) ⟹ e ≤ F(s,T) ⊔ s for every F_s-prefixed T ≥ λ_c, λ_e (needs the captures hc₀, hc₁) |
| `land_capture_row` | lean/Mordor/TightPoly.lean | A ≤ F(s,A) ⊔ c, s ≤ x, c ≤ (F x)^i ⊤ ⟹ A ≤ (F x)^i ⊤ (the line captures) |
| `junction_eq_sup`, `noCycleK_twoAtom_region` | lean/Mordor/TwoAtom.lean | junctions are joins of atoms; RegionJoinTop for ≤ 2 edge atoms (so the triangle is the open case) |
| `junction_capture`, `Q_top_of_headGapQ`, `headGapQ_of_headGap`, `jointPrefixTop_of_headGap`, `headGap_of_cap`, `sup_prefixed_of_prefixed`, `triangle6_jointPrefixTop_of_FJ` | lean/Mordor/HeadGap.lean | HeadGapQ(t) + head region HT ⟹ Q_t = ⊤; junction capture at a two-atom junction |
| `two_rows_line_eq`, `interior_row_not_le_plane`, `planeCap_head_false(_land)`, `triangle6_head_false`, `jointPrefixTop_of_Q_top`, `triangle6_jointPrefixTop`, `planeCapQ_of_split` | lean/Mordor/PlaneCap.lean | PlaneCap at t₁ + head HT ⟹ False; Q_t = ⊤ ⟹ JointPrefixTop |
| `jointPrefixTop_of_joinTop`, `hubPrefixTop_of_jointPrefixTop` | lean/Mordor/HingeRegion.lean | JointPrefixTop ⟹ HubPrefixTop for atoms below u (RHP) |

New in this run (`ExitCapture397.lean`, compiled, axioms clean):

- **`headGap_of_nextOut`** (abstract exit-junction capture).
  - Hypotheses: Q ≤ F t₁ Q ⊔ (L₃₁ ⊔ L_a ⊔ λ₁₂), L₃₁ ≤ j₃₁ ⊔ a, j₃₁ ≤ t₃ ⊔ t₁, L_a ≤ a ⊔ j₁₂, L_a ≤ Q,
    t₁, t₂ ≤ j₁₂ ≤ λ₁₂, t₃ ≤ j₂₃, j₂₃ ≤ F t₂ Q ⊔ t₂ (the next atom's output at Q), and L_a ≰ λ₁₂.
  - Conclusion: ¬ a ≤ F t₁ Q ⊔ t₁.
  - The proof is one `junction_capture` at j₁₂ and uses no input at t₁.
- **`line_eq_join`**: a height-(k+1) point above two distinct height-k points is their join.
- **`headGapQ_of_nextOutQ`**: **HeadGapQ(t₁) ⟸ NextOutQ(t₁)**, with Q_{t₁} in its `sInf` form.
- **`headGapQ_of_QJ_nextOutJ`**: QJ at t₁, F t₂ J ≤ J and t₂'s output at J ⟹ HeadGapQ(t₁).
- **`jointPrefixTop_of_nextOutQ`**: head region HT at t₁ + NextOutQ(t₁) ⟹ JointPrefixTop. **This is the lead's
  payoff.**
- **`jointPrefixTop_of_QJ_region`**: head HT at t₁, region HT at t₂'s carried edge (with the captures), QJ at t₁,
  λ_b, λ_{j₂₃} ≤ J and F t₂ J ≤ J ⟹ JointPrefixTop. The next atom's output comes from `hingeK_U`.
- **`someQJP_of_pairHigh`** (bookkeeping): if of each two consecutive atoms one has Q ∈ {J, ⊤}, then some atom has
  QJP. The premise is now known to be false in general (see below), so this is kept only as a record.

### Exact open targets (after this run)

| target | status here |
|---|---|
| **TriangleRegion(2)** (no world, change-free, ≤ 3 edge atoms, region HT at every edge ⟹ J = ⊤) | open. #14 two encodings (§³⁹⁰). Abstract: the hypothesis has no model at N ≤ 22; runs at N = 24, 26 (H ≤ 6), 27 were stopped and N = 28 timed out (6000 s). cc402 NC3 unsat on all 39 brief397 small lattices (exact per lattice; silent, the six-HT hypothesis may have no model there) |
| **SomeNextOutQ(2)** (lead, new) | W_PC on the triangle ⟹ some edge atom has NextOutQ. #14: holds, silent. 39 small lattices (21 of them host W_PC, n = 25–34): unsat on all; the mutant fails on 10 W_PC lattices. Abstract: N = 23, 24, 25 UNSAT (via SomeQJP), N = 26 UNSAT 6397 s, holds with power at 25 and 26; N = 27 timed out |
| **SomeHeadGapQ(2)** (relaxation, new) | W_PC ⟹ some edge atom has HeadGapQ. Implied by SomeNextOutQ (`headGapQ_of_nextOutQ`). It is exactly what `Q_top_of_headGapQ` needs in TriangleRegion's world |

**False in general (new; counterexamples in cex/). All are checked by the independent brute force cexcheck397.py; the frontier rows are also checked by the workers' testers in FIX mode:**

- WinOutQ;
- HeadGapQNxt, FJnxt;
- QJ, QJloc, PlaneCapQ, FJ, FJoutAll, HeadGap, HeadGapQ (every atom), RunJoinEq;
- OneHead;
- **PlaneCapE**;
- FJhi;
- SomeQJP and AtMostOneLow;
- PairHigh (localized).

Each held exactly on #14, or on every small lattice up to some size. The first failures are at 21–27 elements; PlaneCapE also fails at 29 and 33.

## Ladder audit

Re-derived from the cited lemmas (k = 2, 6-cycle triangle):

1. **RHP ⟸ JointPrefixTop** (`hubPrefixTop_of_jointPrefixTop`, A below u): correct.
2. **JointPrefixTop ⟸ Q_t = ⊤ for one t ∈ A** (`jointPrefixTop_of_Q_top`): correct, one atom suffices.
3. **Q_t = ⊤ ⟸ HeadGapQ(t) + head region HT at t** (`Q_top_of_headGapQ`): correct.
4. **HeadGapQ(t) ⟸ NextOutQ(t)** (new, `headGapQ_of_nextOutQ`). One exit-junction capture with no input at t.
   - WinOutQ's input at t ("t's outputs at every prefixed T") is not what the proof reads.
   - On #14 that input stood in for QJ at t: every W_PC model on #14 has Q_t = J at every atom (QJ(2) unsat, §³⁹⁴).
   - In the 21-element counterexample, t's outputs hold and HeadGapQ(t) fails, because Q_t < J.
5. **TriangleRegion's triangle ⟸ PlaneCapE + head HT** (`triangle6_head_false`): the implication is correct, but
   **PlaneCapE is false** (`cex/b397_planecape_wpc_abs27.json`: W_PC, J ≠ ⊤, no atom capped). The rung is dead.
6. **JointPrefixTop ⟸ PlaneCapQ(t₁) + head HT** (`triangle6_jointPrefixTop`); ⟸ QJ ∧ FJ (`planeCapQ_of_split`);
   ⟸ HeadGap / FJnxt / WinOutQ (§³⁹⁵–³⁹⁶). The lemmas are correct. Every rung that is quantified over every atom (or a
   fixed atom) is false, and each fails at a *low* atom.
7. **TriangleRegion ⟸ OneHead** (§³⁹¹): OneHead is false (`cex/b397_onehead_abs26.json`). Dead.
8. **RunJoinEq**: on no chain, and false. Pointless.

**Pointless rungs** (false in general, so unprovable): PlaneCapE, PlaneCapQ, QJ, QJloc, FJ, FJnxt, FJoutAll, HeadGap,
HeadGapQ (every atom), WinOutQ, HeadGapQNxt, OneHead and RunJoinEq.

**What survives below TriangleRegion on the triangle:** only existential statements over atoms whose payoff needs the
head HT of the witnessing atom.

- SomeNextOutQ ⟹ SomeHeadGapQ (`headGapQ_of_nextOutQ`).
- SomeHeadGapQ + TriangleRegion's head HT ⟹ Q_t = ⊤ ⟹ JointPrefixTop ⟹ RHP.

PlaneCapE was the existential rung the frontier had, and it is false.

## Reuse (real names, files)

- lean/Mordor/HingeRegion.lean: `hingeTop`, `hingeK_gen_U`, `hingeK_U`, `noClosedCycleK_region`,
  `noCycleK_cover_region`, `hubHinge_region`, `jointPrefixTop_of_joinTop`, `hubPrefixTop_of_jointPrefixTop`.
- lean/Mordor/HeadGap.lean: `sup_prefixed_of_prefixed`, `headGap_of_cap`, `Q_top_of_headGap`, `Q_top_of_headGapQ`,
  `headGapQ_of_headGap`, `jointPrefixTop_of_headGap`, `triangle6_jointPrefixTop_of_FJ`, `junction_capture`.
- lean/Mordor/PlaneCap.lean: `two_rows_line_eq`, `interior_row_not_le_plane`, `planeCap_head_false`,
  `planeCap_head_false_land`, `triangle6_head_false`, `jointPrefixTop_of_Q_top`, `triangle6_jointPrefixTop`,
  `planeCapQ_of_split`.
- lean/Mordor/TwoAtom.lean: `junction_eq_sup`, `noCycleK_twoAtom_region`.
- lean/Mordor/TightPoly.lean: `land_capture_row`.
- brief397/ExitCapture397.lean: `headGap_of_nextOut`, `line_eq_join`, `headGapQ_of_nextOutQ`,
  `headGapQ_of_QJ_nextOutJ`, `jointPrefixTop_of_nextOutQ`, `jointPrefixTop_of_QJ_region`, `someQJP_of_pairHigh`.
- Testers:
  - brief397/probes/abs397.py: abstract search. Modes:
    - hgq, hg, hyp, qj, noq, j2p, hgq_any;
    - hgq_every (SomeHeadGapQ fails), snq (SomeNextOutQ fails), snq1, sqjp, low2;
    - low12/low23/low31/low_1/low_2/low_3 (PairHigh);
    - pce (PlaneCapE fails).
  - brief397/probes/ej412.py: the direct396 ej411 plus columns NCSNQ, NCSNQe, NCSNQt and NCFJPhi.
  - direct391/cc402.py (NC3, OH1), direct396/ej411.py, cc412.py, cc413.py, direct394/cc408.py, verdict393/cc407.py.
- Checkers: brief397/probes/cexcheck397.py (independent brute force), vrf_abs397.py (via lat395),
  brief395/probes/vrf397.py.

## Lead programme — SomeNextOutQ(2)

**Candidate lemma (fully quantified).** For every finite lattice α (CompleteLattice, NoChain (H+1)), every
F : α →o α →o α, with k = 2 and:

- **Triangle:** six rows j₃₁, a, j₁₂, b, j₂₃, c of height 2 forming the 6-cycle j₃₁ → a → j₁₂ → b → j₂₃ → c → j₃₁,
  each line λ_q of height 3, and no other S-edges among the six rows (min1, S = the six rows).
- **Atoms:** t₁, t₂, t₃ of height 1, all below u = F(⊥,⊤), with t₁ ≤ j₃₁, a, j₁₂; t₂ ≤ j₁₂, b, j₂₃; t₃ ≤ j₂₃, c, j₃₁.
- J ≠ ⊤.
- **Region HT** at the three carried edges (a,j₁₂,t₁), (b,j₂₃,t₂), (c,j₃₁,t₃): for each (x,y,t) and every B with
  h B ≥ 4 and λ_x ≤ B ≤ hingeTop t λ_x λ_y, ¬ F(t,B) ≤ t.

Conclusion: some i has Q_{t_i} = ⊤, or y_{i+1} ≤ F(t_{i+1}, Q_{t_i}) ⊔ t_{i+1}. Here y_{i+1} is the target of
t_{i+1}'s carried edge: j₂₃ for i = 1, j₃₁ for i = 2, j₁₂ for i = 3.

**Conditional payoff (proved).** In TriangleRegion's world on the triangle every head has region HT. Take the atom t_i
given by SomeNextOutQ.

- If Q_{t_i} = ⊤, then `jointPrefixTop_of_Q_top` gives JointPrefixTop.
- Otherwise `jointPrefixTop_of_nextOutQ` applies at t_i (with the labels rotated) and gives JointPrefixTop.

Then `hubPrefixTop_of_jointPrefixTop` gives RHP for the triangle. That is the rung the chain reads in place of
TriangleRegion's J = ⊤.

**Placement.** RHP ⟸ JointPrefixTop ⟸ (TriangleRegion's head HT) ∧ SomeNextOutQ(2). It replaces the dead routes
through PlaneCapE and through the per-atom chain HeadGapQ(t₁) ⟸ WinOutQ / QJ ∧ FJ.

**Testability class.**

- **Abstract (exact over all N-element lattices, heights ≤ 7):** W_PC has models from N = 25, and none at N ≤ 22.
- **Small lattices (exact per lattice, all F):** the method that found the PlaneCapE counterexample.
- **Corpus #14:** silent. QJ(2) unsat there makes every atom high, so NextOutQ holds at every atom, and the mutant
  "some atom fails NextOutQ" is unsat (ej412 NCSNQe, 1956 s).

**Hypothesis world.** W_PC restricted to the triangle (abs397 groups land, min1, Jne, u, mono1, rht_car1–3; ej412
NCH0 + min1). abs397 does not encode "≤ 3 edge atoms", so its UNSAT results also cover extra edge atoms.

**Relaxation if refuted.** SomeHeadGapQ(2) has the same payoff through `Q_top_of_headGapQ`. abs397 mode hgq_every
encodes its failure; the encoding was checked against cexcheck397 on a frame model.

**Relaxations that are refuted:**

- frame only: `cex/b397_snq_frame_abs19.json`;
- t₁'s carried HT only: `cex/b397_snq_car1_abs20.json`;
- t₁'s and t₂'s carried HT: `cex/b397_snq_car12_abs23.json`.

All three carried HT are needed.

**Mode.** Proof, with counterexample search first.

1. Push the abstract search (`abs397.py N 7 snq land,min1,Jne,u,mono1,rht_car1,rht_car2,rht_car3`) beyond N = 26.
   Here N = 26 took 6397 s and N = 27 timed out at 7000 s; cube-and-conquer or extra symmetry breaking is needed.
2. In parallel, extend the lattice factory (`runs/factory/factory.sh`). It generates W_PC lattices with
   `abs397.py N H hyp ...` and runs ej412 NCSNQ / NCSNQe / NCPE and cc402 NC3 exactly on each lattice, which takes
   seconds per lattice and covers every F. This run covered 14 factory lattices (n = 25–34). Add blocking clauses to
   get many lattices per N; this method found the PlaneCapE counterexamples.
3. If nothing fails, prove the lemma in Lean along the core.

**Limit.**

- abs397 fixes the exact element count N and heights ≤ 7.
- In this run, PairHigh was UNSAT at N = 22–24 and SAT at N = 25, and SomeQJP was UNSAT at N = 23–25 and SAT at
  N = 27. An abstract UNSAT a few elements above the hypothesis's first model is weak evidence.

**Decisive open step.** Show that the three carried region HT exclude "every atom fails NextOutQ". Facts for the proof:

- **Q_{t₁} ≥ J ⟺ c ≤ Q_{t₁}** (the opposite interior row). Symmetrically Q_{t₂} ≥ J ⟺ a ≤ Q_{t₂} and
  Q_{t₃} ≥ J ⟺ b ≤ Q_{t₃}.
  - J_{t₁} ≥ j₃₁, a, j₁₂, b.
  - The other lines are joins (`line_eq_join`): λ_b = b ⊔ j₂₃, λ_{j₂₃} = j₂₃ ⊔ c, λ_c = c ⊔ j₃₁.
  - j₂₃ = t₂ ⊔ t₃ ≤ Q_{t₁}.
- If t is high with Q_t = J, then NextOutQ(t) holds as soon as J is F_{t′}-prefixed (`hingeK_U` at J). In the
  27-element SomeQJP counterexample, J is not F_{t₁}-prefixed, and t₁'s output at J = Q_{t₃} holds anyway. So the proof
  cannot go through J's prefixedness.
- Observed (samples, not evidence): in the W_PC models in cex/, at least one atom is high, and NextOutQ holds at a
  high atom. Two atoms can be low (`cex/b397_someqjp_wpc_abs27.json`). A natural split to test is
  "SomeHigh ∧ (high ⟹ NextOutQ)". Neither half was tested here.
- The exit-capture lemma gives the converse direction for free: NextOutQ(t) ⟹ HeadGapQ(t). So SomeNextOutQ is at
  least as strong as SomeHeadGapQ. If SomeNextOutQ falls, test SomeHeadGapQ.

## Other programmes

### B. SomeHeadGapQ(2) directly. Status: survives every model of this run; not separately searched at N ≥ 26.

**Candidate.** W_PC on the triangle ⟹ some edge atom t has Q_t = ⊤ or a_t ≰ F(t,Q_t) ⊔ t, where a_t is t's head
target.

**Payoff.** In TriangleRegion's world, `Q_top_of_headGapQ` gives Q_t = ⊤, then `jointPrefixTop_of_Q_top` gives
JointPrefixTop.

**Tests.**

- Implied by SomeNextOutQ wherever that holds.
- In the W_PC models in cex/ (abs25, abs26, abs27 ×3, abs29), cexcheck shows HeadGapQ holding at some atom. These
  are samples.
- Search: `abs397.py N 7 hgq_every land,min1,Jne,u,mono1,rht_car1,rht_car2,rht_car3` (SAT = refutation).
- #14: silent (QJ(2) gives HeadGapQ at every atom through `headGapQ_of_QJ_nextOutJ`).

**Decisive step.** A proof that reads the head HT only at the end (`Q_top_of_headGapQ`). The open part is a W_PC
statement.

### C. TriangleRegion(2) abstractly. Status: open; the decisive test of the whole level.

**Candidate.** As in frontier §2b.

**Tests.** abs397 hyp with all six rht groups and Jne.

- UNSAT at N = 19–22 (vacuous).
- N = 24, 26 (H ≤ 6) and 27 stopped without a result.
- N = 28 timed out at 6000 s without a result.
- cc402 NC3 unsat on all 39 small lattices (exact per lattice, silent).

A model at any N refutes TriangleRegion in general. That would make every programme here, and the frontier's
triangle case, conditional on extra structure that only the corpus has.

**Decisive step.** Decide the hypothesis at N = 23–30. If it is unsatisfiable up to there, look at the TriangleRegion
UNSAT core: do the heads' HT clash with the carried HT through the hinge outputs alone?

## Probe scripts

**Corpus budget.** 2 of 5 exact corpus runs were used, both on the lead (#14). The other 3 were not spent: every
candidate of this brief is implied on #14 by QJ(2) unsat (§³⁹⁴). #14 has no low atom in W_PC, so no mutant can fail
there. Abstract searches and exact per-lattice searches on small non-corpus lattices do not count.

- **abs397.py** (abstract). Variables:
  - the order on N elements, with one-hot joins;
  - unary longest-chain heights ≤ HMAX;
  - F one-hot on the first arguments X = {⊥, t₁, t₂, t₃, six rows}, extended monotonely to all first arguments (the
    extension changes nothing read);
  - true landings by descent ('land') or abstract lines with the closure axiom ('clos');
  - pointers for J, Q_t and hingeTop;
  - region HT as clauses over B;
  - symmetry breaking on the free elements.

  The negated conclusion depends on the mode. Groups are assumption literals; the solver's core is printed (deletion
  minimization with the `core` argument). SAT = a counterexample, dumped as JSON, converted by conv397.py and replayed
  by cexcheck397.py and vrf_abs397.py.
- **ej412.py** (copy of direct396/ej411.py, columns added). The world is NCH0 + min1 = W_PC + Jne (NCPRh =
  hypothesis column). Columns:
  - **NCSNQ:** every exact edge atom t has Q_t ≠ ⊤ and some carried edge of a next atom t′ (an atom of an S-edge out
    of t's carried target) fails its output at Q_t.
  - **NCSNQe** (mutant, at-least-one selector): *some* atom fails.
  - **NCSNQt:** J ≠ ⊤ dropped.
  - **NCFJPhi:** FJ fails at a high atom.

  Replay asserts check every SAT model.
- **cexcheck397.py:** independent brute force written from the statements. It computes the subset order on the masks,
  checks the lattice and the monotonicity of F, and computes heights, landings, edges, frame, J_t, Q_t, hingeTop,
  region HT, outputs and next atoms. It evaluates WinOutQ, HGQnxt, HeadGapQ, QJ, RunJoinEq, PlaneCapQ, FJ,
  SomeNextOutQ, SomeQJP, PlaneCapE and the OneHead hypothesis. No import of lat395 or tight_probe.

Report lines:

```
SomeNextOutQ(2) [lead, corpus] | #14 exact (closure 7 18 10 20 #14, w 21, 6-cycle) | ej412 NCSNQ; SAT = W_PC model, every atom fails NextOutQ
  NCH0+min1: hypothesis models >=2 (NCPRh FIX SAT on s390_rgsh, s393_planecap_all) | unsat 703 s | mutant NCSNQe unsat 1956 s -> silent
SomeNextOutQ(2) [lead] | brief397 small lattices, exact per lattice over all F | SAT = counterexample
  round 0 (25 abstract-dump lattices, n=19..28): W_PC hypothesis (NCPRh) SAT on 7 | NCSNQ unsat 25/25 | mutant NCSNQe SAT 6/7
  factory (14 lattices from abs397 hyp W_PC, n=25..34, H 6/7; runs/factory/factory*.log): NCPRh SAT 14/14 | NCSNQ unsat 14/14 | NCSNQe SAT 4/14
  total: 21 W_PC lattices, 0 candidate failures, mutant fails on 10 -> holds with power (on these lattices)
SomeNextOutQ(2) [lead] | abstract, all N-element lattices, H<=7 | SAT = W_PC model, every atom fails NextOutQ
  N<=22: hypothesis models 0 -> vacuous
  N=23,24,25: UNSAT, implied by SomeQJP UNSAT at 23 (91 s), 24 (362 s), 25 (1814 s) via hingeK_U + land_capture_row;
     hypothesis models >=1 at 25 (b3_wpc_hyp_N25) | mutant "NextOutQ at t1" fails at 25 (abs25) -> holds with power at 25
  N=26: hypothesis models >=1 (factory hyp N26 H7) | UNSAT 6397 s | mutant NCSNQe SAT on that N=26 lattice -> holds with power at 26
  N=27: timeout 7000 s without result; N=28: stopped after ~55 min without result -> untestable here beyond 26
  relaxations: frame only SAT N=19 | t1 carried HT only SAT N=20 | t1,t2 carried HT UNSAT N=22, SAT N=23 -> refuted
SomeQJP(2) [first lead of this run] | abstract, H<=7 | SAT = W_PC model, every atom fails QJP
  N=23 UNSAT 91 s; N=24 UNSAT 362 s; N=25 UNSAT 1814 s (hypothesis models >=1, mutant SAT); N=27 SAT 445 s -> refuted
  (cex/b397_someqjp_wpc_abs27.json: Q = (22,23,24), J = 24, t3 high but J not F_t1-prefixed; cexcheck SomeQJP=False)
  frame only: UNSAT N=19-21, SAT N=22 (cex/b397_sqjp_frame_abs22.json)
AtMostOneLow(2) | abstract, H<=7 | SAT = two low atoms
  frame only SAT N=22 | W_PC N=25 UNSAT 2090 s (hypothesis models >=1, mutant "some atom low" SAT) | W_PC N=27: two low atoms in cex/b397_someqjp_wpc_abs27.json -> refuted
PairHigh(2), localized | abstract, H<=7 | SAT = t1 and its next atom t2 both low
  frame only: UNSAT N=20, SAT N=21 (cex/b397_pairhigh_frame_abs21.json) -> refuted
  t2's carried HT only: SAT N=22, 23 (cex/b397_pairhigh_nextHT_abs22.json); t3's only: SAT N=22, 23 -> refuted
  t1's carried HT only: hypothesis models >=1 (N=20-22) | UNSAT N=22, 23 | mutants "t1 low", "t2 low" SAT N=22 | SAT N=24, 25, 26 (cex/b397_pairhigh_car1_abs24.json) -> refuted
  t1's and t2's carried HT: hypothesis models >=1 (N=22, 23) | UNSAT N=22, 23, 24 | mutant "t1 low" SAT (abs22) | SAT N=25 (cex/b397_pairhigh_car12_abs25.json) -> refuted
PlaneCapE(2) | brief397 small lattices, exact per lattice | SAT = W_PC model with no capped atom
  NCPE unsat on the 6 lattices of N=25..28 found first (mutant NCPR SAT 5/6) | NCPE SAT on the b25 27-element lattice,
  and on factory lattices N29 H7 and N33 H7 (3 of 21 W_PC lattices) -> refuted
  (second cex: cex/b397_planecape_wpc_abs29.json)
  (cex/b397_planecape_wpc_abs27.json; cexcheck PlaneCapE=False, W_PC=True, J=24 != top=26; worker FIX: cc407 PCE SAT, ej411 NCPE SAT, NCPRh SAT)
FJhi(2) | same | SAT = high atom with FJ failing
  NCFJPhi unsat on 6 lattices (mutant NCFJP SAT 5/6) | SAT on the 27-element lattice -> refuted (cex/b397_fjhi_wpc_abs27.json, atom 3 high, FJ fails)
TriangleRegion(2) | abstract, H<=7 (H<=6 where noted) | SAT = TriangleRegion counterexample
  N=19..22: UNSAT (vacuous); N=24,26 (H<=6), N=27: stopped, no result; N=28: timeout 6000 s, no result -> untestable here
  W_PC hypothesis alone: N=24 with H<=6 UNSAT 534 s (factory); SAT at N=25..34
  cc402 NC3 unsat on all 39 small lattices (silent: six-HT hypothesis not known to have models there); OH1 SAT on 6 of the first 25
```

Refutations of frontier rows (each in cex/, checked by cexcheck397.py and by the workers' testers in FIX mode):

```
WinOutQ(2) | abstract N=21 (cex/b397_winoutq_abs21.json) | SAT = counterexample
  frame + t1 outputs at every prefixed T + t2 output at J: holds | HeadGapQ(t1), HeadGap(t1) fail -> refuted
  (abs397 hgq UNSAT N=19,20, SAT N=21-24; ej411 FIX NCHQxoyj, NCHGxoyj, NCHQxy SAT; cc413 HQJ FIX SAT; cexcheck WinOutQ fails at 1)
HeadGapQNxt / HeadGapNxt / FJnxt | abstract N=22 (cex/b397_hgqnxt_abs22.json) | region HT at t1's and t2's carried edges
  -> refuted (ej411 FIX NCHQn, NCHGn, NCFJPn SAT; cexcheck HGQnxt fails at 1)
QJ, QJloc, PlaneCapQ, FJ, FJoutAll, HeadGap, HeadGapQ, RunJoinEq | abstract N=25 (cex/b397_wpc_hgq_abs25.json), W_PC
  -> refuted (ej411 FIX NCQJE, NCQJEl, NCPQ, NCFJP, NCFJPa, NCHG, NCHQ SAT; cc408 QJE, FJP, cc407 PCQ, cc412 HQW,
     cc413 HQJ FIX SAT; cexcheck: QJ, PlaneCapQ, FJ, RunJoinEq, HeadGapQ fail at atom 1)
OneHead(2) | abstract N=26 (cex/b397_onehead_abs26.json): W_PC + head j31->a clean, J = 24 != top = 25
  -> refuted (ej395 NCH1 search on the lattice SAT; cc402 OH1 FIX SAT; cc402 NC3 FIX unsat; cexcheck OneHead hypothesis model)
PlaneCapE(2) | exact search on a 27-element lattice (cex/b397_planecape_wpc_abs27.json) -> refuted (see above)
```

## Already failed (do not retry)

- Everything in frontier §4 and §2c.
- New in this run:
  - **Every per-atom rung below TriangleRegion:** WinOutQ, HeadGapQNxt, QJ, QJloc, PlaneCapQ, FJ, FJnxt, FJoutAll,
    HeadGap(Q) at every atom, RunJoinEq, OneHead.
  - **The existential PlaneCapE**, and FJhi.
  - **The high-atom normal forms:** SomeQJP, AtMostOneLow, PairHigh with one or two HT.
  - SomeNextOutQ with fewer than three carried HT.
  - **Two methods:**
    - exact search on #14 alone for a statement implied by QJ(2): it cannot fail there;
    - trusting an abstract UNSAT a few elements above the hypothesis's first model.

## Hard constraints

- Never invent file paths, theorem names or results. FIX replays of stored models are calibration, not evidence. No
  time estimates.
- **#14 is silent for this family:** it has no low atom in W_PC. Power comes from abstract searches with N ≥ 25 and
  from exact per-lattice searches on lattices that host W_PC with a low atom.
- **Beware the §34.3z³⁷⁶, ³⁹² and ³⁹⁴ traps:**
  - ej412 NCSNQ quantifies over EXACT edge atoms;
  - the next atom is any atom of an S-edge out of the carried target;
  - the mutant NCSNQe uses an at-least-one selector.
- abs397's next atom is fixed by the triangle labelling (t₁ → t₂ → t₃ → t₁).
- **abs397 caveats:**
  - Abstract UNSAT is per exact N with heights ≤ 7.
  - Π in mode pce is the join of the three named atoms. A SAT there is still a genuine refutation, because extra edge
    atoms only enlarge Π; an UNSAT is not a proof for lattices with extra edge atoms.
- Write Lean against `Mordor.OrbitHeight` (F : α →o α →o α, `height H`, `NoChain`). `junction_capture` and `hingeK_U`
  are the order-theoretic engines.

## Formalization order

1. **Done:** `headGap_of_nextOut`, `line_eq_join`, `headGapQ_of_nextOutQ`, `headGapQ_of_QJ_nextOutJ`,
   `jointPrefixTop_of_nextOutQ`, `jointPrefixTop_of_QJ_region`, `someQJP_of_pairHigh` (ExitCapture397.lean).
2. **Next (bookkeeping):** `triangle6_jointPrefixTop_of_someNextOutQ`, a case split over the three rotations of
   `jointPrefixTop_of_nextOutQ` plus `jointPrefixTop_of_Q_top`.
3. **Open:** SomeNextOutQ (or SomeHeadGapQ) from the three carried region HT. State it abstractly first: free points
   for lines and junctions, satisfying only the abs397 frame groups land (or clos), min1, Jne, u, mono1 and
   rht_car1–3.

## Expected report

For each programme the worker returns one verdict:

- **proves** (Lean, axioms clean);
- **conditional lemma** (name the tested extra hypothesis);
- **normal form**;
- **new conjecture**;
- **collapses onto X**;
- **restatement**;
- **refuted** (cex JSON + cexcheck397 output + one worker tester in FIX mode);
- **untestable here**;
- **vacuous here**.

For the lead, also give:

- the largest N reached;
- whether the hypothesis had models at that N;
- the mutant's result at that N;
- how many W_PC small lattices were searched exactly.

## Frontier corrections

1. **WinOutQ(2) is false in general** (§³⁹⁶ row; "O, 2 enc #14"). Counterexample: 21 elements, H = 7,
   `cex/b397_winoutq_abs21.json`.
   - t₁'s outputs hold at every prefixed T and t₂'s output holds at J.
   - Q_{t₁} = J_{t₁} = u = 18 < J = 19 < ⊤ = 20, F(t₁,18) = 13 = λ_a, so a ≤ F(t₁,Q_{t₁}) ⊔ t₁.
2. **PlaneCapE(2) is false in general** (§³⁹³ row; "O, 2 enc #14"). Counterexample: 27 elements,
   `cex/b397_planecape_wpc_abs27.json`. W_PC, J = 24 ≠ ⊤ = 26, and no edge atom is capped. Confirmed by cc407 PCE
   and ej411 NCPE in FIX mode (`runs/fix/cc_fix_pce27.txt`). The ladder rung "TriangleRegion ⟸ PlaneCapE"
   (`triangle6_head_false`) can no longer be used.
3. **QJ(2), QJloc(2), PlaneCapQ(2), FJ(2), FJoutAll(2), HeadGap/HeadGapQ in W_PC and RunJoinEq(2) are false in
   general.** Counterexample: 25 elements, `cex/b397_wpc_hgq_abs25.json`.
4. **FJnxt(2) and HeadGapQNxt are false in general:** `cex/b397_hgqnxt_abs22.json`.
5. **OneHead(2) is false in general:** `cex/b397_onehead_abs26.json`. The rung "TriangleRegion ⟸ OneHead" (§³⁹¹) is
   dead. TriangleRegion itself is unrefuted.
6. **The exit-junction window is not t's input.** HeadGapQ(t) follows from the next atom's output at Q_t alone
   (`headGapQ_of_nextOutQ`). The frontier's "the window enters only through hinge outputs (t: every prefixed T; t′: J
   only)" should read "t′: at Q_t". The t-input of WinOutQ helped on #14 only because QJ holds there at every atom.
7. **§6/§7:** #14 remains the only *corpus* lattice with frame models. Small non-corpus lattices host the frame from
   19 elements and W_PC from 25 elements. Every "O, 2 enc #14" row in the PlaneCap family (§³⁹³–³⁹⁶) was decided on
   one lattice that has no low atom, and every one of them that was tested here is false in general.
8. Minor: brief run 56 cites `brief395/HeadGap395.lean`; its lemmas are also in `lean/Mordor/HeadGap.lean` at the pin
   (the frontier cites the latter). No mismatch in content.

## Files written (all under experiments/amalgamation/brief397/)

- `brief.md` (this file); `ExitCapture397.lean`.
- probes:
  - `abs397.py`, `vrf_abs397.py`, `conv397.py`, `cexcheck397.py`;
  - `ej412.py`;
  - `ej411.py`, `cc413.py` (unmodified copies of direct396).
- cex (all checked by `probes/cexcheck397.py`):
  - frontier refutations: `b397_winoutq_abs21.json`, `b397_hgqnxt_abs22.json`, `b397_wpc_hgq_abs25.json`,
    `b397_onehead_abs26.json`, `b397_planecape_wpc_abs27.json`, `b397_planecape_wpc_abs29.json`;
  - refutations of this run's own candidates: `b397_fjhi_wpc_abs27.json`, `b397_someqjp_wpc_abs27.json`,
    `b397_sqjp_frame_abs22.json`, `b397_snq_frame_abs19.json`, `b397_snq_car1_abs20.json`,
    `b397_snq_car12_abs23.json`, `b397_pairhigh_frame_abs21.json`, `b397_pairhigh_nextHT_abs22.json`,
    `b397_pairhigh_car1_abs24.json`, `b397_pairhigh_car12_abs25.json`.
- runs:
  - `abs/`: abstract logs b3–b28, batch1/2, dumps.
  - `factory/`: factory*.sh, factory*.log, 14 W_PC lattices `lat_N*_H*.json`, tester dumps.
  - `smallcorpus/`: 25 lattices; runsc.log, runsc_mutant.log, runsc_pce.log, runsc_fjhi.log, runsc_abs27.log; tester
    dumps.
  - `fix/`: FIX replays, including ej412_calib_c718_14.txt and cc_fix_pce27.txt.
  - `c1/`: the two #14 corpus runs, r_ej412_NCSNQ_c718_14.txt and r_ej412_NCSNQe_c718_14.txt.
  - Lean outputs `lean_ExitCapture397.txt`, `lean_ExitCapture397_v2.txt`, `lean_ExitCapture397_v3.txt`; earlier
    versions `ExitCapture397_v1.lean`, `ExitCapture397_v2.lean`; earlier draft `brief_draft_someqjp.md`.
