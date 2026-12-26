# Brief run 57 — SomeQJP: some atom of the triangle is high

## Repository and pin

- Repository `/home/user/mordor`, read at `afe3677` ("§34.3z³⁹⁶ direct round: the exit-junction window is its hinge
  outputs (WinOutQ)"). Nothing was checked out, committed or edited outside this directory.
- Everything this run wrote is in `experiments/amalgamation/brief397/` (file list at the end).
- Lean: `ExitCapture397.lean` (imports `Mordor.HeadGap`), compiled with
  `cd /home/user/mordor/lean && lake env lean /home/user/mordor/experiments/amalgamation/brief397/ExitCapture397.lean`.
  No sorry, no new axioms, no native_decide/bv_decide. `#print axioms` gives only propext, Classical.choice and
  Quot.sound for all seven theorems (`runs/lean_ExitCapture397_v3.txt`; earlier subsets in `runs/lean_ExitCapture397.txt`,
  `runs/lean_ExitCapture397_v2.txt`).

## Mission (one sentence)

Prove, as a statement about every finite lattice with a monotone binary F, that on the 6-cycle triangle with region HT
at the three carried edges and J ≠ ⊤ **some** edge atom is high (Q_t = ⊤, or Q_t = J with J prefixed for its next atom).
This is SomeQJP(2). With `jointPrefixTop_of_QJ_region` (proved here) it gives JointPrefixTop, the rung the chain reads, in
TriangleRegion's world. The proof should come from the abstract encoding (`abs397.py sqjp`) and its cores, and then
from a Lean statement over `F : α →o α →o α`.

## Frontier

### Definitions (restated; checked against frontier §1 and the commission)

- k = 2. λ_q = the first point of height ≤ 3 on the descent (F q)^i ⊤. A row is a height-2 point q < λ_q. In S, an
  edge c → e means e ≠ c, e ≤ λ_c and λ_e ≠ λ_c, so λ_c = c ⊔ e has height 3. J = ⋁ λ_q over S, and u = F(⊥,⊤).
- A trace-meet edge (c,e,t) has an atom t ≤ c ⊓ e ⊓ u. It is *carried* if some S-edge p → c has t ≤ p, and a *run
  head* otherwise. A change edge has c ⊓ e ⊓ u = ⊥.
- J_t = ⋁ of the lines of the S-rows above t. Q_t = the least F_t-prefixed point above J_t (the meet of all such
  points). hingeTop t L₀ L₁ = the least F_t-prefixed point above L₀ ⊔ L₁.
- **Region HT** at (c,e,t): no pin F(t,B) ≤ t at any B with h B ≥ 4 and λ_c ≤ B ≤ hingeTop t λ_c λ_e. This is the
  `hne` hypothesis of `hingeK_U`.
- **Output at T** at a carried edge (c,e,s) means e ≤ F(s,T) ⊔ s. `hingeK_U` turns region HT at (c,e,s), together with
  the line captures (`land_capture_row`), into outputs at every F_s-prefixed T ≥ λ_c ⊔ λ_e.
- **PlaneCap frame:** no world clause, S min1, change-free, ≤ 3 edge atoms, J ≠ ⊤.
- **W_PC:** the frame plus region HT at every carried trace-meet edge. This is the hypothesis world of PlaneCapE,
  PlaneCapQ, QJ and FJ, and the carried part of TriangleRegion and OneHead.
- **6-cycle triangle:** rows j₃₁ → a → j₁₂ → b → j₂₃ → c → j₃₁, with atoms t₁ ≤ j₃₁, a, j₁₂; t₂ ≤ j₁₂, b, j₂₃;
  t₃ ≤ j₂₃, c, j₃₁.
  - t₁'s run is j₃₁ → a → j₁₂: head j₃₁ → a, carried a → j₁₂.
  - The next atom t₂ has run j₁₂ → b → j₂₃, and its carried edge is b → j₂₃.
  - The junctions are joins of atoms (`junction_eq_sup`): j₁₂ = t₁ ⊔ t₂.
- **HeadGapQ(t):** Q_t ≠ ⊤ ⟹ a ≰ F(t,Q_t) ⊔ t, at t's head target a.
- **NextOutQ(t)** (new): Q_t ≠ ⊤ ⟹ the next atom's carried output holds at Q_t. For t₁ this reads
  j₂₃ ≤ F(t₂,Q_{t₁}) ⊔ t₂.
- **High / low** (new): t is *high* if Q_t ∈ {J, ⊤}, and *low* otherwise.
- **QJP(t)** (new): Q_t = ⊤, or Q_t = J and F(t′,J) ≤ J for t's next atom t′.

### Established results used (all checked at source)

| result | file | what it gives here |
|---|---|---|
| `hingeTop`, `hingeK_gen_U`, `hingeK_U` | lean/Mordor/HingeRegion.lean | region HT at (c,e,s) ⟹ e ≤ F(s,T) ⊔ s for every F_s-prefixed T ≥ λ_c, λ_e (needs line captures hc₀, hc₁) |
| `land_capture_row` | lean/Mordor/TightPoly.lean | A ≤ F(s,A) ⊔ c, s ≤ x, c ≤ (F x)^i ⊤ ⟹ A ≤ (F x)^i ⊤ (the line captures) |
| `junction_eq_sup` | lean/Mordor/TwoAtom.lean | a height-k point above two distinct height-(k−1) points is their join |
| `junction_capture`, `Q_top_of_headGapQ`, `headGapQ_of_headGap`, `jointPrefixTop_of_headGap`, `headGap_of_cap`, `sup_prefixed_of_prefixed`, `triangle6_jointPrefixTop_of_FJ` | lean/Mordor/HeadGap.lean | HeadGapQ(t) + head region HT ⟹ Q_t = ⊤; junction capture at a two-atom junction |
| `two_rows_line_eq`, `interior_row_not_le_plane`, `triangle6_head_false`, `jointPrefixTop_of_Q_top`, `triangle6_jointPrefixTop`, `planeCapQ_of_split` | lean/Mordor/PlaneCap.lean | PlaneCap at t₁ + head HT ⟹ False; Q_t = ⊤ ⟹ JointPrefixTop |
| `hubPrefixTop_of_jointPrefixTop`, `jointPrefixTop_of_joinTop` | lean/Mordor/HingeRegion.lean | JointPrefixTop ⟹ HubPrefixTop for atoms below u (RHP) |
| `noCycleK_twoAtom_region` | lean/Mordor/TwoAtom.lean | RegionJoinTop for ≤ 2 edge atoms (so the triangle is the open case) |

New in this run (ExitCapture397.lean, compiled, axioms clean):

- `headGap_of_nextOut` (abstract exit-junction capture). Hypotheses: Q ≤ F t₁ Q ⊔ (L₃₁ ⊔ L_a ⊔ λ₁₂), the next atom's
  output at Q (j₂₃ ≤ F t₂ Q ⊔ t₂) and L_a ≰ λ₁₂. Conclusion: ¬ a ≤ F t₁ Q ⊔ t₁. The proof is one `junction_capture`
  at j₁₂ and uses no input at t₁.
- `line_eq_join`: a height-(k+1) point above two distinct height-k points is their join.
- `headGapQ_of_nextOutQ`: **HeadGapQ(t₁) ⟸ NextOutQ(t₁)**, with Q_{t₁} in its `sInf` form.
- `headGapQ_of_QJ_nextOutJ`: QJ at t₁, F t₂ J ≤ J and t₂'s output at J ⟹ HeadGapQ(t₁).
- `jointPrefixTop_of_nextOutQ`: head region HT at t₁ + NextOutQ(t₁) ⟹ JointPrefixTop.
- `jointPrefixTop_of_QJ_region` (**the lead's payoff**). Hypotheses: head region HT at t₁, region HT at t₂'s carried edge
  b → j₂₃ (with the captures hc₀, hc₁), QJ at t₁ (Q_{t₁} ≠ ⊤ → Q_{t₁} = J), λ_b, λ_{j₂₃} ≤ J and F t₂ J ≤ J.
  Conclusion: JointPrefixTop. The next atom's output at J comes from `hingeK_U`.
- `someQJP_of_pairHigh` (bookkeeping): if of each two consecutive atoms one has Q ∈ {J, ⊤}, and each Q_i is
  F_{t_i}-prefixed, then SomeQJP holds. Pairwise AtMostOneLow ⟹ SomeQJP.

### Exact open targets (after this run)

| target | status |
|---|---|
| **TriangleRegion(2)** (frontier §2b: no world, change-free, ≤ 3 edge atoms, region HT at every edge ⟹ J = ⊤) | open. #14 two encodings (§³⁹⁰). Here, abstract: the hypothesis has no model for N ≤ 22 (vacuous); N = 24–27 undecided in the time given. cc402 NC3 unsat on all 24 small brief397 lattices (exact per lattice; silent, since the six-HT hypothesis may have no model there) |
| **PlaneCapE(2)** (W_PC ⟹ some edge atom capped) | open. #14 two encodings (§³⁹³). Survives every brief397 W_PC lattice (ej412 NCPE unsat on 6/6, mutant NCPR SAT on 5/6) |
| **SomeQJP(2)** (lead, new) | W_PC on the triangle ⟹ some edge atom t has QJP(t). Abstract: UNSAT at N = 23, 25 (and N = 24, 26: see Probe scripts), holds with power at N = 25 |
| **SomeNextOutQ(2)** (new, implied by SomeQJP under W_PC) | #14 exact: holds, silent. Abstract: needs all three carried HT |
| **FJhi(2)** (new): W_PC, t high (Q_t = J) ⟹ FJ at t | survives 6/6 W_PC small lattices, mutant FJ (every atom) SAT 5/6 |
| **AtMostOneLow(2)** (new normal form): W_PC ⟹ at most one low edge atom | see Programme C |

The per-atom statements WinOutQ, HeadGapQ, HeadGap, QJ, QJloc, PlaneCapQ, FJ, FJnxt, FJoutAll and RunJoinEq, and
OneHead, are **false in general**. Each is refuted by a 21–26-element lattice (see Frontier corrections). Their #14
results stand, but they are facts about #14.

## Ladder audit

Re-derived from the cited lemmas (k = 2, 6-cycle triangle):

1. **RHP ⟸ JointPrefixTop** (`hubPrefixTop_of_jointPrefixTop`, atoms of A below u): correct, used as is.
2. **JointPrefixTop ⟸ Q_{t} = ⊤ for one t ∈ A** (`jointPrefixTop_of_Q_top`): correct, one atom suffices.
3. **Q_{t} = ⊤ ⟸ HeadGapQ(t) + head region HT at t** (`Q_top_of_headGapQ`, via `hingeK_U` at the head): correct.
4. **HeadGapQ(t) ⟸ NextOutQ(t)** (new, `headGapQ_of_nextOutQ`). One exit-junction capture; it uses **no** input at t
   itself.
   - WinOutQ's input at t ("t's outputs at every prefixed T") is therefore not what the proof reads.
   - On #14 it stood in for QJ at t: there every W_PC model has Q_t = J at every atom (QJ(2) unsat, §³⁹⁴). In the
     21-element counterexample t's outputs hold and HeadGapQ(t) fails, because Q_t < J.
5. **NextOutQ(t) ⟸ QJP(t) + region HT at t′'s carried edge** (`hingeK_U` at T = J). Proved inside
   `jointPrefixTop_of_QJ_region`.
6. **TriangleRegion's triangle ⟸ PlaneCapE + head HT** (`triangle6_head_false`): correct. In TriangleRegion's world
   every head has region HT, so the capped atom's head is clean.
7. **JointPrefixTop ⟸ PlaneCapQ at t₁ + head HT at t₁** (`triangle6_jointPrefixTop`). Correct as a lemma, but
   PlaneCapQ as a universally quantified rung ("every atom with Q_t ≠ ⊤ is capped") is false
   (`cex/b397_wpc_hgq_abs25.json`, atom 1). The same holds for QJ ∧ FJ (`planeCapQ_of_split`), HeadGap, HeadGapQ,
   FJnxt, FJoutAll and WinOutQ.
8. **TriangleRegion ⟸ OneHead**: correct implication, but OneHead is false (`cex/b397_onehead_abs26.json`). The rung is
   dead.
9. **RunJoinEq**: on no implication chain (frontier says so) and false (`abs25`, J_{t₁} = 22 ≠ J = 23). Pointless.

**Pointless rungs** (cannot be proved, because they are false in general): PlaneCapQ, QJ, QJloc, FJ, FJnxt, FJoutAll,
HeadGap, HeadGapQ (every atom), WinOutQ, HeadGapQNxt, OneHead and RunJoinEq. All of them fix one atom (or quantify over
every atom) and fail at the *low* atom. The atom-level chain survives only with an existential over atoms. In TriangleRegion's
world every head is clean, so "some atom" is all the chain needs.

**Surviving rungs below TriangleRegion on the triangle** (both existential over atoms):

- PlaneCapE (old)
- SomeQJP (new), with SomeNextOutQ implied by it under W_PC.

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
  `headGapQ_of_QJ_nextOutJ`, `jointPrefixTop_of_nextOutQ`, `jointPrefixTop_of_QJ_region`.
- Testers:
  - brief397/probes/abs397.py: abstract search (modes hgq, hg, hyp, snq, snq1, sqjp, low2, ...).
  - brief397/probes/ej412.py: the direct396 ej411 plus columns NCSNQ, NCSNQe, NCSNQt and NCFJPhi.
  - direct391/cc402.py (NC3, OH1), direct396/ej411.py, cc412.py, cc413.py, direct394/cc408.py, verdict393/cc407.py.
- Checkers: brief397/probes/cexcheck397.py (independent brute force), vrf_abs397.py, brief395/probes/vrf397.py.

## Lead programme — SomeQJP(2)

**Candidate lemma (fully quantified).** For every finite lattice α (CompleteLattice, NoChain (H+1)), every
F : α →o α →o α, with k = 2 and:

- **Triangle:** six rows j₃₁, a, j₁₂, b, j₂₃, c of height 2 forming the 6-cycle j₃₁ → a → j₁₂ → b → j₂₃ → c → j₃₁,
  each with λ_q of height 3. The cycle edges are the only S-edges (min1, with S = the six rows).
- **Atoms:** t₁, t₂, t₃ of height 1, all below u = F(⊥,⊤), with t₁ ≤ j₃₁, a, j₁₂; t₂ ≤ j₁₂, b, j₂₃; t₃ ≤ j₂₃, c, j₃₁.
- J = ⋁_S λ_q ≠ ⊤.
- **Region HT** at the three carried edges (a,j₁₂,t₁), (b,j₂₃,t₂) and (c,j₃₁,t₃): for each such (x,y,t) and every B
  with h B ≥ 4 and λ_x ≤ B ≤ hingeTop t λ_x λ_y, ¬ F(t,B) ≤ t.

Conclusion: there is i ∈ {1,2,3} with Q_{t_i} = ⊤, or with Q_{t_i} = J and F(t_{i+1},J) ≤ J (indices mod 3).

**Conditional payoff (proved).** Assume TriangleRegion's world on the triangle (region HT at all six edges) and
SomeQJP. Let t be the atom it gives.

- If Q_t = ⊤, then `jointPrefixTop_of_Q_top` gives JointPrefixTop.
- Otherwise `jointPrefixTop_of_QJ_region` applies at t. Its inputs are:
  - head HT at t;
  - region HT at the next atom's carried edge, with the line captures from `land_capture_row`;
  - QJ at t and J F_{t′}-prefixed, both supplied by QJP(t).

  It gives JointPrefixTop.

Either way JointPrefixTop holds for A ∋ t. Then `hubPrefixTop_of_jointPrefixTop` gives RHP, the rung the chain reads,
for the triangle.

Without head HT, SomeQJP still gives HeadGapQ at the atom t through `headGapQ_of_QJ_nextOutJ` and `hingeK_U`.

**Placement.** RHP ⟸ JointPrefixTop ⟸ (TriangleRegion's head HT) ∧ SomeQJP(2). This is parallel to PlaneCapE, and it
replaces the dead per-atom chain JointPrefixTop ⟸ HeadGapQ(t₁) ⟸ WinOutQ / QJ ∧ FJ.

**Testability class.**

- **Abstract (exact over all lattices of a given size):** the W_PC hypothesis has models at N = 25 and none at
  N ≤ 22, so the abstract search has power from N = 25.
- **Corpus #14:** silent. QJ(2) unsat on #14 (§³⁹⁴) already makes every atom high there, and the "some atom fails"
  mutant cannot fail (ej412 NCSNQe unsat, 1956 s).

**Hypothesis world.** W_PC restricted to the triangle (abs397 groups land, min1, Jne, u, mono1, rht_car1–3). abs397
does not encode "≤ 3 edge atoms", so its UNSAT results also cover extra edge atoms.

**Relaxation if vacuous.** Not vacuous at N = 25. The relaxations are refuted:

- frame only: SAT at N = 22, `cex/b397_sqjp_frame_abs22.json`;
- SomeNextOutQ with only t₁'s carried HT: SAT at N = 20, `cex/b397_snq_car1_abs20.json`;
- SomeNextOutQ with t₁'s and t₂'s carried HT: SAT at N = 23, `cex/b397_snq_car12_abs23.json`.

So all three carried region HT are needed for the NextOutQ form, and HT is needed for the QJP form.

**Mode.** Proof. The abstract search gives the size bound and the core, and the Lean proof follows the core. The
solver's assumption core at N = 25 is all of {land, min1, Jne, u, mono1, rht_car1, rht_car2, rht_car3}. It was not
deletion-minimized, because each deletion is a ~30-minute solve. The relaxation counterexamples above show that HT
cannot be dropped.
`b17_sqjp_wpc_clos_N25` tests whether the true landings ('land') can be replaced by the bare closure axiom
A ≤ F(q,A) ⊔ λ_q ⟹ A ≤ λ_q ('clos'), the only property of lines the Lean lemmas read (see Probe scripts for its result).

**Limit.** abs397 fixes heights ≤ 7 and the exact element count N. An UNSAT at N does not cover smaller or larger
lattices. The statement is about all finite lattices, so the abstract runs are evidence of a bounded kind only.

**Warning from this run.** PairHigh (two HT) was UNSAT at N = 22, 23, 24 and SAT at N = 25. PairHigh (one HT) was UNSAT
at N = 22, 23 and SAT at N = 24. An abstract UNSAT a few elements above the hypothesis's first model is weak evidence.
SomeQJP's hypothesis first has models at N = 25, so N = 26, 27 and beyond are where its power lies (see the report
lines).

**Decisive open step.** Show that in W_PC on the triangle not all three atoms fail QJP. Concretely, Q_{t_i} < J for
all i (or J not prefixed for the relevant next atoms) contradicts the three carried region HT. Useful facts for the
proof:

- **Q_{t₁} ≥ J ⟺ c ≤ Q_{t₁}** (the opposite interior row), and symmetrically Q_{t₂} ≥ J ⟺ a ≤ Q_{t₂} and
  Q_{t₃} ≥ J ⟺ b ≤ Q_{t₃}.
  - J_{t₁} = λ_{j₃₁} ⊔ λ_a ⊔ λ_{j₁₂} ≥ j₃₁, a, j₁₂, b.
  - The missing lines are joins (`line_eq_join`): λ_b = b ⊔ j₂₃, λ_{j₂₃} = j₂₃ ⊔ c, λ_c = c ⊔ j₃₁.
  - j₂₃ = t₂ ⊔ t₃ (`junction_eq_sup`), with t₂ ≤ j₁₂ ≤ Q_{t₁} and t₃ ≤ j₃₁ ≤ Q_{t₁}.
  - So low(t) means: the opposite interior row is not below Q_t, or Q_t > J with Q_t ≠ ⊤.
- Every carried HT gives outputs at every prefixed T (`hingeK_U`). In particular j₁₂ ≤ F(t₁,Q_{t₁}) ⊔ t₁,
  j₂₃ ≤ F(t₂,Q_{t₂}) ⊔ t₂ and j₃₁ ≤ F(t₃,Q_{t₃}) ⊔ t₃.
- Every W_PC model inspected has at most one low atom. These are the abstract models at N = 25, 26, 27, 28 and the
  small-lattice searches (ej412 NCSNQe replays: Q_t = (22,23,23) with J = 23, (24,25,25) with J = 25,
  (23,24,24), (24,26,26)). AtMostOneLow (Programme C) is UNSAT at N = 25.
- **Localized versions are false.** PairHigh with region HT only at t's carried edge (`cex/b397_pairhigh_car1_abs24.json`,
  N = 24) or only at t's and t′'s carried edges (`cex/b397_pairhigh_car12_abs25.json`, N = 25) has t and t′ both
  low. The two-HT form was UNSAT at N = 22, 23, 24 and fails first at N = 25. The third carried HT, the one at the atom
  that is neither t nor t′, is essential. A proof must use all three carried HT at once; the failure signature recurs
  inside the triangle.

## Other programmes

### B. PlaneCapE through the high atoms (FJhi). Status: survives, small lattices.

**Candidate.**

- **FJhi(2):** W_PC, t an edge atom with Q_t = J, J F_t-prefixed ⟹ F(t,J) ⊔ t ⊔ Π lies below a point of height ≤ 3.
- **Payoff:** SomeQJ (some high atom, implied by SomeQJP) ∧ FJhi ⟹ PlaneCapQ at a high atom (`planeCapQ_of_split`)
  ⟹ PlaneCapE ⟹ TriangleRegion on the triangle (`triangle6_head_false`). Note that FJ itself (every atom) is false.

**Tests.** ej412 NCFJPhi (new flag `hi`) is unsat on all 6 brief397 W_PC lattices (exact per lattice, all F). The
mutant NCFJP is SAT on 5/6. #14 is silent, since FJ(2) unsat there implies FJhi.

**Decisive step.** A Lean proof of FJhi from QJ at t, using `headGap_of_cap` / `interior_row_not_le_plane`: at a high
atom, the cap must come from the three lines of the *other* runs being below Q_t = J.

### C. AtMostOneLow(2) — a normal form. Status: holds with power at N = 25 (abstract); implies the lead.

**Candidate.** W_PC on the triangle ⟹ at most one edge atom is low (Q_t ∉ {J, ⊤}).

**Payoff.** **AtMostOneLow ⟹ SomeQJP.** With 3 atoms, at least two are high. In a triangle any two atoms form a
consecutive pair (t, t′), with t′ the next atom of t.

- If Q_t = ⊤ or Q_{t′} = ⊤, that atom satisfies QJP.
- Otherwise Q_t = Q_{t′} = J, so J is F_{t′}-prefixed and QJP(t) holds.

AtMostOneLow is equivalent to the pairwise disjunction "of each two consecutive atoms one is high". The step to
SomeQJP is proved in Lean: `someQJP_of_pairHigh` (bookkeeping, axioms clean). The pairwise disjunction must be proved
from all three carried HT. Its localized forms (HT only at the pair's own carried edges) are refuted at N = 24 and
N = 25 (see the lead).

**Tests.**

- abs397 mode low2, frame only: SAT at N = 22 (two low atoms, no HT).
- W_PC: UNSAT at N = 25 (2090 s). The hypothesis has models at N = 25, and the mutant "some atom low" is SAT at
  N = 25 (abs25, atom 1 low), so the statement holds with power there. N = 26: see the report line.
- #14: silent (QJ(2)).

### D. TriangleRegion directly, abstractly. Status: unresolved here.

The hypothesis (all six region HT, Jne) has no model for N ≤ 22. Runs at N = 24, 26 (H ≤ 6) and N = 27 (H ≤ 7) were
stopped without a result, and the hypothesis without Jne was stopped at N = 26. A worker with more time should run
`abs397.py N 7 hyp land,min1,Jne,u,mono1,rht_car1,rht_car2,rht_car3,rht_head1,rht_head2,rht_head3` at N = 23–28. If
it has a model, TriangleRegion is refuted in general. In that case the lead's payoff is only conditional, and
PlaneCapE and SomeQJP both remain standing statements without a consumer.

## Probe scripts

Corpus budget: **2 of 5 exact corpus runs used, both on the lead** (#14). The remaining 3 were not spent, because
every candidate of this brief is implied on #14 by QJ(2) unsat (§³⁹⁴): #14 has no low atom in W_PC, so no mutant can
fail there. All other runs are abstract searches or exact searches over all F on fixed small lattices, which do not
count against the budget.

- **abs397.py** (abstract). Variables:
  - the order on N elements;
  - one-hot joins;
  - unary longest-chain heights ≤ HMAX;
  - F one-hot on the first arguments X = {⊥, t₁, t₂, t₃, six rows}, extended monotonely to all first arguments (the
    extension does not change anything read);
  - true landings by descent ('land'), or abstract lines with the closure axiom ('clos');
  - pointers for J, Q_t and hingeTop;
  - region HT as clauses over B;
  - symmetry breaking on the free elements.

  The negated conclusion is mode-dependent. Groups are assumption literals, and the UNSAT core is deletion-minimized.
  SAT = a counterexample, dumped as JSON, converted by conv397.py and replayed by cexcheck397.py and vrf_abs397.py.
- **ej412.py** (copy of direct396/ej411.py with added columns). The world is NCH0 + min1 = W_PC + Jne (alias
  NCPRh = hypothesis column). The columns are:
  - **NCSNQ:** every exact edge atom t has Q_t ≠ ⊤ and some carried edge of a next atom t′ (an atom of an S-edge out of
    t's carried target) fails its output at Q_t.
  - **NCSNQe** (mutant, flag snqe): *some* atom fails.
  - **NCSNQt:** J ≠ ⊤ dropped.
  - **NCFJPhi:** FJ fails at a high atom.

  Replay asserts check every SAT model.
- **cexcheck397.py:** independent brute force written from the statements (subset order on the masks, lattice check,
  F monotone, heights, landings, edges, frame, J_t, Q_t, hingeTop, region HT, outputs, next atoms). It evaluates
  WinOutQ, HGQnxt, HeadGapQ, QJ, RunJoinEq, PlaneCapQ, FJ, SomeNextOutQ, SomeQJP, PlaneCapE and the OneHead
  hypothesis. No import of lat395/tight_probe.

Report lines:

```
SomeQJP(2) [lead] | abstract, all N-element lattices, H<=7, triangle | exists-atom; SAT = W_PC model where every atom fails QJP
  N=19-22: hypothesis models 0 (W_PC hyp UNSAT N=20,21,22) | - | - -> vacuous here
  N=23: hypothesis undecided | UNSAT 91 s | - -> silent (hypothesis may be empty)
  N=24: see b16_sqjp_wpc_N24.log (filled below)
  N=25: hypothesis models >=1 (b3_wpc_hyp_N25 SAT) | UNSAT 1814 s, solver core = all 8 groups (not minimized) | mutant "QJP at every atom" SAT (abs25, atom 1 low) -> holds with power
  N=26: see b15_sqjp_wpc_N26.log (filled below)
SomeQJP(2), frame only (relaxation) | abstract N=19-24 | SAT = frame model, every atom fails QJP
  N=19,20,21: UNSAT; N=22,23,24: SAT (cex/b397_sqjp_frame_abs22.json) -> relaxation refuted
SomeNextOutQ(2) [lead, corpus] | #14 exact (closure 7 18 10 20 #14, w 21, 6-cycle) | ej412 NCSNQ; SAT = W_PC model, every atom fails NextOutQ
  NCH0+min1: hypothesis models >=2 (NCPRh FIX SAT on s390_rgsh, s393_planecap_all) | unsat 703 s | mutant NCSNQe unsat 1956 s -> silent
SomeNextOutQ(2) | abstract, H<=7 | SAT = every atom fails NextOutQ
  frame only: SAT N=19..24 (cex/b397_snq_frame_abs19.json) -> refuted
  t1 carried HT only: SAT N=20..25 (cex/b397_snq_car1_abs20.json) -> refuted
  t1,t2 carried HT: UNSAT N=22 (hyp SAT at 22) | SAT N=23..26 (cex/b397_snq_car12_abs23.json) -> refuted
  W_PC: N=25 implied by SomeQJP UNSAT (hingeK_U + land_capture_row) -> holds with power at 25
SomeNextOutQ / PlaneCapE / FJhi | brief397 small lattices (24 abstract dumps, n=19..28), exact per lattice over all F | SAT = counterexample
  ej412 NCPRh (W_PC hypothesis): SAT on 6 lattices (N25 x2, N26, N27, N28 x2), unsat on 18
  NCSNQ: unsat 24/24 | mutant NCSNQe SAT 5/6 hypothesis lattices -> holds with power (6 lattices)
  NCPE (PlaneCapE): unsat 6/6 | mutant NCPR (PlaneCap at every atom) SAT 5/6 -> holds with power
  NCFJPhi (FJhi): unsat 6/6 | mutant NCFJP (FJ every atom) SAT 5/6 -> holds with power
  cc402 NC3 (TriangleRegion): unsat 24/24 | OH1 (OneHead) SAT 5 lattices -> NC3 silent (six-HT hypothesis untested)
PairHigh(2), localized | abstract, H<=7 | SAT = t1 and its next atom t2 both low
  frame only: UNSAT N=20, SAT N=21 (cex/b397_pairhigh_frame_abs21.json) -> refuted
  t2's carried HT only: SAT N=22, 23 (cex/b397_pairhigh_nextHT_abs22.json); t3's only: SAT N=22, 23 -> refuted
  t1's carried HT only: hypothesis models >=1 (N=20-22) | UNSAT N=22, 23 | mutants "t1 low", "t2 low" SAT N=22 | SAT N=24, 25, 26 (cex/b397_pairhigh_car1_abs24.json) -> refuted
  t1's and t2's carried HT: hypothesis models >=1 (N=22, 23) | UNSAT N=22, 23, 24 | mutant "t1 low" SAT (abs22) | SAT N=25 (cex/b397_pairhigh_car12_abs25.json) -> refuted
AtMostOneLow(2) | abstract, H<=7 | SAT = two low atoms
  frame only: SAT N=22 -> needs HT
  W_PC N=25: hypothesis models >=1 | UNSAT 2090 s (solver core all 8 groups) | mutant "some atom low" SAT (abs25) -> holds with power
  W_PC N=26: see b18_low2_wpc_N26.log (filled below)
TriangleRegion(2) hypothesis | abstract | SAT = TriangleRegion counterexample
  N=19..22: UNSAT (vacuous); N=24,26 (H<=6), N=27 (H<=7): stopped, no result -> untestable here
```

Refutations (each in cex/, checked by cexcheck397.py and by the workers' testers in FIX mode):

```
WinOutQ(2) | abstract N=21 (cex/b397_winoutq_abs21.json) | SAT = counterexample
  frame + t1 outputs at every prefixed T + t2 output at J: hypothesis holds | HeadGapQ(t1), HeadGap(t1) fail | -> refuted
  (abs397 hgq UNSAT N=19,20; ej411 FIX NCHQxoyj, NCHGxoyj, NCHQxy SAT; cc413 HQJ FIX SAT; cexcheck WinOutQ fails at atom 1)
HeadGapQNxt / HeadGapNxt / FJnxt | abstract N=22 (cex/b397_hgqnxt_abs22.json) | region HT at t1's and t2's carried edges
  -> refuted (ej411 FIX NCHQn, NCHGn, NCFJPn SAT; cexcheck HGQnxt fails at 1)
QJ, QJloc, PlaneCapQ, FJ, FJoutAll, HeadGap, HeadGapQ, RunJoinEq | abstract N=25 (cex/b397_wpc_hgq_abs25.json), W_PC
  -> refuted (ej411 FIX NCQJE, NCQJEl, NCPQ, NCFJP, NCFJPa, NCHG, NCHQ SAT; cc408 QJE, FJP, cc407 PCQ, cc412 HQW,
     cc413 HQJ FIX SAT; NCPE unsat on it; cexcheck: QJ, PlaneCapQ, FJ, RunJoinEq, HeadGapQ fail at atom 1)
OneHead(2) | abstract N=26 (cex/b397_onehead_abs26.json): W_PC + head j31->a clean, J = 24 != top = 25
  -> refuted (ej395 NCH1 search on the lattice SAT; cc402 OH1 FIX SAT; cc402 NC3 FIX unsat; cexcheck OneHead hypothesis model)
```

## Already failed (do not retry)

- Everything in frontier §4 and §2c.
- New in this run:
  - **The per-atom chain below TriangleRegion:** WinOutQ, HeadGapQNxt, QJ, QJloc, PlaneCapQ, FJ, FJnxt, FJoutAll,
    HeadGap(Q) at every atom, RunJoinEq, OneHead. All are false in general (cex above).
  - SomeNextOutQ with fewer than three carried region HT.
  - PairHigh with the pair's own carried HT only (one or two HT): refuted at N = 24 and N = 25.
  - Trusting an abstract UNSAT a few elements above the hypothesis's first model (PairHigh: UNSAT N ≤ 24, SAT N = 25).
  - SomeQJP without HT.
  - Exact search on #14 alone for any statement implied by QJ(2): it cannot fail there.

## Hard constraints

- Never invent file paths, theorem names or results. Samples (FIX replays of stored models) are calibration, not
  evidence. No time estimates.
- Corpus runs are silent for this whole family (#14 has no low atom). Power comes from abstract searches with N ≥ 25,
  or from a new corpus whose W_PC models have a low atom.
- Beware the §34.3z³⁷⁶, ³⁹² and ³⁹⁴ encoding traps.
  - ej412 NCSNQ quantifies over EXACT edge atoms.
  - The next atom is any atom of an S-edge out of the carried target.
  - The mutant NCSNQe uses an at-least-one selector over the atoms.
- abs397's "next atom" is fixed by the triangle labelling (t₁ → t₂ → t₃ → t₁).
- Abstract UNSAT is per exact N with heights ≤ 7.
- Write Lean against `Mordor.OrbitHeight` (F : α →o α →o α, `height H`, `NoChain`). Use `junction_capture` and
  `hingeK_U` as the only order-theoretic engines; everything else is bookkeeping.

## Formalization order

1. Done:
   - `headGap_of_nextOut`, `line_eq_join`, `headGapQ_of_nextOutQ`, `headGapQ_of_QJ_nextOutJ`,
     `jointPrefixTop_of_nextOutQ`, `jointPrefixTop_of_QJ_region` (ExitCapture397.lean).
   - `someQJP_of_pairHigh` (ExitCapture397.lean).
   - A wrapper `triangle6_jointPrefixTop_of_someQJP` is not written. It is a case split over the three atoms using
     `jointPrefixTop_of_Q_top` and `jointPrefixTop_of_QJ_region`, with rotated labels.
2. Abstract lemma (open): SomeQJP in the form "Q₁, Q₂, Q₃ all low contradicts three applications of `hingeK_U`".
   State it first with the lines and junctions as free points satisfying only the frame facts that the abs397 core
   keeps: land (or clos), min1, Jne, u, mono1, rht_car1–3.
3. AtMostOneLow (if Programme C's N = 25 run is UNSAT), then SomeQJP as its corollary.
4. FJhi (Programme B) as a second route to PlaneCapE.

## Expected report

For each programme the worker returns one verdict:

- **proves** (Lean, axioms clean);
- **conditional lemma** (name the tested extra hypothesis);
- **normal form**;
- **new conjecture**;
- **collapses onto X** (e.g. SomeQJP ≡ AtMostOneLow, or ≡ PlaneCapE);
- **restatement**;
- **refuted** (cex JSON + cexcheck397 output);
- **untestable here**;
- **vacuous here**.

The lead verdict must say:

- at which N the abstract search was run;
- whether the hypothesis had models at that N;
- the mutant's result at that N;
- whether 'clos' suffices in place of 'land'.

## Frontier corrections

1. **WinOutQ(2) is false in general** (§34.3z³⁹⁶ row "O, 2 enc #14"). Counterexample: 21 elements, H = 7,
   `cex/b397_winoutq_abs21.json`.
   - t₁'s outputs hold at every prefixed T and t₂'s output holds at J.
   - Q_{t₁} = J_{t₁} = u = 18 < J = 19 < ⊤ = 20, F(t₁,18) = 13 = λ_a, so a ≤ F(t₁,Q_{t₁}) ⊔ t₁.
   - The #14 result (ej411 1160 s, cc413 5714 s) holds but is a property of #14.
2. **QJ(2), QJloc(2), PlaneCapQ(2), FJ(2), FJoutAll(2), HeadGap/HeadGapQ in W_PC, RunJoinEq(2) are false in general.**
   Counterexample: 25 elements, `cex/b397_wpc_hgq_abs25.json`. It is W_PC with all heads pinned; J = 23 ≠ ⊤ = 24;
   atom 1 has J_{t₁} = Q_{t₁} = 22 ≠ J and F(t₁,22) = 13.
3. **FJnxt(2) and HeadGapQNxt are false in general:** `cex/b397_hgqnxt_abs22.json` (22 elements).
4. **OneHead(2) is false in general:** `cex/b397_onehead_abs26.json` (26 elements; carried edges and head j₃₁ → a
   clean, J = 24 ≠ ⊤). The rung "TriangleRegion ⟸ OneHead" (§³⁹¹) is dead. TriangleRegion itself is unrefuted.
5. The "exit-junction window" is not t's input. HeadGapQ(t) follows from the next atom's output at Q_t alone
   (`headGapQ_of_nextOutQ`). The frontier's reading "the window enters only through hinge outputs (t: every prefixed
   T; t′: J only)" should read "t′: at Q_t". The t-input of WinOutQ helped on #14 only because QJ holds there at every
   atom.
6. §6/§7: the statement "#14 is the only corpus where the frame has models" stays true for the generated corpora, but
   small non-corpus lattices host the frame from 19 elements and W_PC from 25 elements (abs397). For statements
   implied by QJ(2), #14 has no power (ej412 NCSNQe unsat 1956 s on #14).
7. Minor: brief run 56 cites `brief395/HeadGap395.lean`; the lemmas it lists are also in `lean/Mordor/HeadGap.lean`
   at the pin (the frontier cites HeadGap.lean). No mismatch in content was found.

## Files written (all under experiments/amalgamation/brief397/)

- `brief.md` (this file); `ExitCapture397.lean`
- probes:
  - `abs397.py` (abstract search), `vrf_abs397.py` (replay via lat395), `conv397.py` (dump → corpus JSON),
    `cexcheck397.py` (independent brute force);
  - `ej412.py` (ej411 + NCSNQ, NCSNQe, NCSNQt, NCFJPhi);
  - copies `ej411.py`, `cc413.py` (unmodified copies of direct396).
- cex:
  - `b397_winoutq_abs21.json`, `b397_hgqnxt_abs22.json`, `b397_wpc_hgq_abs25.json`, `b397_onehead_abs26.json`
    (frontier refutations);
  - `b397_snq_frame_abs19.json`, `b397_snq_car1_abs20.json`, `b397_snq_car12_abs23.json`,
    `b397_sqjp_frame_abs22.json`, `b397_pairhigh_frame_abs21.json`, `b397_pairhigh_nextHT_abs22.json`,
    `b397_pairhigh_car1_abs24.json`, `b397_pairhigh_car12_abs25.json` (relaxations refuted).

  All are checked by `probes/cexcheck397.py`.
- runs:
  - `abs/` (abstract logs b3–b17, batch1/2, dumps);
  - `smallcorpus/` (24 converted lattices; runsc.log, runsc_mutant.log, runsc_pce.log, runsc_fjhi.log);
  - `fix/` (FIX replays);
  - `c1/` (the two #14 corpus runs: r_ej412_NCSNQ_c718_14.txt, r_ej412_NCSNQe_c718_14.txt; calibration
    ej412_calib_c718_14.txt in fix/);
  - `lean_ExitCapture397.txt`, `lean_ExitCapture397_v2.txt`, `lean_ExitCapture397_v3.txt`;
  - `ExitCapture397_v1.lean`, `ExitCapture397_v2.lean` (earlier versions).
