# Brief run 68 (brief425): dominated hinge covers, and gl_U7_R5_s5 decided by symmetry

## Repository and pin

kaol/mordor at `/home/user/mordor`, commit `e026e0b` ("§34.3z⁴²⁴ direct round on HJ2: line closure is automatic
(landing_closed), HJ2 => C1 (world) unconditional; HJ2 conditions fail at some CGS witness; gl_U7_R5_s5 still
undecided"), confirmed with `git log --oneline -1`. Nothing tracked was edited. Everything written is under
`experiments/amalgamation/brief425/`.

## Mission

Certify J_C ≤ a(a(z)) with the action-canonical witness y = a(z), z flat. The hinge cover's edge atoms are not placed
below y. Each one only has to be dominated at y's least prefixed bound T_y (m ⊔ F(m,T_y) ≤ F(y,T_y)). Separately,
decide the 128-element Boolean lattice by quotienting out its symmetry.

## Results of this brief, in one place

1. **gl_U7_R5_s5 is decided for HJ2, in two encodings.** It is UNSAT, so HJ2 holds there, and therefore CycleGfpStage(2)
   and C1 (world) hold there too, by proved lemmas. The method is symmetry reduction: S_7 acting on the seven
   coordinates, plus rotation of the cycle. This leaves five cubes, fixing the cycle's first three or four rows.
   - bk425: all five cubes UNSAT, 182.5–817.0 s.
   - enc425 (the worker's encoding plus the same prefix units): all five UNSAT, 232.2–760.4 s.
   - The mutant HJF is SAT in every cube, replayed by two independent brute-force checkers.
2. **CycleGfpARoute(2) (CGA) is decided on gl_U7_R5_s5 in two encodings**: all five cubes UNSAT in bk425 and in
   enc425. Its mutants are SAT: CGS1 in bk425 and CGF in enc425 (flat y).
   - So CGA holds with power at 72, 96, both 128-element lattices.
   - This applies to the same cycles on which every hinge certificate below a(z) fails.
3. **The A-route HingeCover forms are refuted on gl_U7_R5_s5**, with two models found by search and replayed:
   - HJ2A: some y ≤ a(z), z flat, with HJ2's diagonal and cover.
   - Its T-relaxation HJ2AT.
   - In both models HJ2 holds only through b-route witnesses: no witness is flat or lies below any a(z). So on this
     lattice HJ2's witness must sometimes come from the b-route.
4. **Lead HJDa, the dominated hinge cover at y = a(z).**
   - At 72 it holds, and its mutant HJDF fails by search.
   - At 96 it holds, and its mutant fails by search.
   - At 128 gl_U8_R6_s7 it holds (4050.5 s), and also on its room branch h(J_C) ≤ H − 2 (4287.8 s), where DomRoute
     fell. Its mutant fails on banked search-found models on both.
   - On gl_U7_R5_s5 it holds in all five cubes (one encoding), with its mutant failing by search. That includes the
     two cubes where HJ2A is refuted.
   - It holds on all 67 stored HU_1 simple-cycle models, including both HJ2A counterexamples and DomRoute's room-branch
     counterexample.
   - Its payoff is proved in Lean: `hingeCoverD_gfp` and `cga_of_hingeCoverD`.
5. **Ladder audit.** `c1World_of_cycleGfpStage` consumes only GfpStage(2): under HU_1 a cycle forces some s ∈ R_2 with
   a point of height ≥ 4 below a(s).
   - GfpStage(2) lies below CGS and below FlatGfp(2).
   - It implies AHC1(2) (`ahc1_of_gfpStage`, Lean).
   - Hence AHC1(2), and C1 (world) at k = 2, hold on every lattice where CGS is decided, including both 128-element
     lattices. The frontier lists C1 (world) at 128 as "not decided".
6. **Lean.** `brief425/HingeGen425.lean` has 18 declarations, with no sorry and only propext, Classical.choice and
   Quot.sound. They cover:
   - the T-bound and dominated hinge covers;
   - the diagonal hull and the generator normal form of HJ2;
   - the A-route normal form;
   - the GfpStage rung and its links to CGS, FlatGfp, AHC1 and C1 (world).

## Frontier (checked at source)

**Definitions (k = 2), as used below.** These follow frontier §1 and HingeCover.lean / CycleAtom.lean.
- h = height. a(x) = gfp F(x,·) (`a := OrderHom.gfp.comp F`, Derived.lean:23). b(y) = lfp F(·,y).
- R_0 = ↓⊥ and R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j)) (`Rk`, Orbit.lean; `mem_succ_iff`, SideEntry.lean:38).
- HU F H 2 1 (StageNB.lean:103): every s with h(s) ≤ 1 and every B ≥ s with h(B) ≥ 4 have F(s,B) ≰ s.
- Under HU_1 and a cycle, a(⊥) = ⊥ and R_1 is the flat set {y : F(⊥,y) = ⊥}.
- λ_q is the first element of height ≤ 3 on the descent (F q)^i ⊤. Rows are height-2 q < λ_q.
- Row graph: b0 → b1 iff b1 ≠ b0, b1 ≤ λ_b0 and λ_b1 ≠ λ_b0.
- Simple cycle C = c_0 → … → c_{N−1} → c_0. J_C = ⋁ λ_{c_i}; edge atoms m_i = c_i ⊓ c_{i+1}.
- C1 (world) at k = 2: every z ∈ R_3 has h(z) ≤ 3 ⟹ no cycle.

**Established results used** (each read at source):
- `hingeCoverX_gfp`, `cgs_of_hingeCoverX`, `c1World_of_hingeCoverX_land`, `landing_closed`, `hcl_of_landing`
  (HingeCover.lean). HJ2 ⟹ CGS ⟹ C1 (world), with line closure automatic.
- `c1World_of_cycleGfpStage` (CycleAtom.lean:217). Its hypothesis is: under HU_1 a cycle gives two distinct height-3
  points x, y and s ∈ R_2 with x ⊔ y ≤ a(s). That is all it consumes (ladder audit below).
- `cycleAtom_gfp_dist`, `edgeAtom_mem_one`, `someRow_mem_one`, `row_mem_one_of_atoms_ne` (CycleAtom.lean).
- `hingeK_U` (HingeRegion.lean:95), `land_capture_row` (TightPoly.lean:32), `mem_succ_of_a` (SideEntry.lean:30).
- `c1World_of_ahc1` (EdgeJoinStage.lean:105), `htUp_of_tk_ohBelow` (StageNB.lean:48), `hu_of_world` (HUCycle.lean:94),
  `height_strictMono` (GapPotential.lean), `height_lt_sup_of_ne` (EdgeJoinStage.lean:39).
- Run data: verdict423/runs.txt, direct424/runs.txt, §34.3z⁴²¹–⁴²⁴. HJ2 at 72 (36.8/45.1 s), 96 (1110/515 s), 128
  gl_U8_R6_s7 (2744/2764 s). gl_U7_R5_s5 stopped at ≈ 2.5 h in both encodings, and LEAST slices 8–11 stopped at 70 min.
  All of this matches the frontier.

**Exact open targets after this brief:**
- HJ2, CGS, CGA and the lead HJDa as theorems (proofs).
- HJDa: a second encoding; 84/92; a non-distributive lattice.

## Ladder audit

The placements below are re-derived from the cited lemmas. P = proved (Lean), H = by hand here, O = open.

```
C1 (world), k = 2
  ⟸ AHC1(2): TK_2 ∧ AH_2 ⟹ no cycle                          [P c1World_of_ahc1]
     ⟸ GfpStage(2): HU_1 ∧ cycle ⟹ ∃ s ∈ R_2, ∃ w ≤ a(s), h(w) ≥ 4      [P ahc1_of_gfpStage, NEW]
  ⟸ GfpStage(2)                                                [P c1World_of_gfpStage, NEW]
     ⟸ FlatGfp(2) (flat s)                                      [P gfpStage_of_flat, NEW; FlatGfp O]
     ⟸ CycleGfpStage(2) = CGS                                   [P gfpStage_of_cycleGfpStage, NEW]
        ⟸ CGA (flat z, J_C ≤ a(a z))                            [P mem_succ_of_a; O, 2 enc 72, 96, 128 ×2]
           ⟸ HJDa (lead): flat z, dominated cover at a(z)        [P cga_of_hingeCoverD, NEW]
        ⟸ HJD-stage: y ∈ R_2 with the dominated cover            [P hingeCoverD_gfp, NEW]
           ⟸ HJDa                                               [mem_succ_of_a]
           ⟸ HJ2T: y ∈ R_2, y ≤ F(y,T_y), J_C ≤ cov_T(y)         [P dom_of_le (atoms ≤ y are dominated)]
              ⟸ HJ2                                             [H: J_C ⊔ y ≤ T_y; P hingeCoverX_of_T]
                 ⟺ some generator g of R_2 has diagHull(g) a witness   [P hingeCoverX_gen, NEW normal form]
                 ⟸ HJ2A ⟺ some maximal flat z has diagHull(a z) a witness [P hingeCoverA_gen; REFUTED, U7R5]
        HJA ⟹ HJDa                                              [H: y = a z, z ≤ a z; dom_of_le]
```

Findings:
1. **The final step of the CGS branch consumes only GfpStage(2).** `c1World_of_cycleGfpStage` uses J_C only through
   x ⊔ y ≤ a(s) with x ≠ y of height 3. That is a point of height ≥ 4 below a(s), s ∈ R_2.
   - GfpStage(2) is "HU_1 ∧ AH_2 ⟹ no cycle", the a(R_2)-low entry clause of `tight_succ_iff` read under HU_1. This
     matches the design rule "a C1 proof must use an entry clause" (frontier §4).
   - It is implied by CGS and by FlatGfp(2), and it implies AHC1(2): TK_2 ⟹ TK_1 ⟹ HU_1 by `htUp_of_tk_ohBelow`.
   - Consequence: wherever CGS is decided (72, 84, 92, 96, both 128-element lattices), AHC1(2) and C1 (world) hold there by
     proved lemmas. This uses the per-F reading: each lemma is proved for every F, so "CGS for all F on L" gives the
     conclusion for all F on L.
   - The frontier still lists C1 (world) at 128 as "not decided" and AHC1(2) on #18 as owed. These are stale at every
     lattice where CGS is decided (frontier correction 2). The cycle statements quantify over simple cycles; a
     successor-closed cycle set contains one.
2. **LineGfpRow, RowGfp and FlatRowGfp are anatomy, not rungs.** No lemma consumes their extra conjunct; the frontier
   already says so. With CGA now decided on gl_U7_R5_s5 (two encodings), they add nothing.
3. **StageTight(2) is pointless** (`c1World_iff_stageTight_two`), as on file.
4. **HJ2T is a free relaxation of HJ2.** Same payoff, and a strictly larger cover set. Nothing is lost by proving HJ2T or
   HJD in place of HJ2.
5. **HJ2A is refuted.** By the generator normal form, HJ2 is decided on the maximal generators of R_2. On gl_U7_R5_s5,
   only b-route generators carry it (two models).

## Reuse

- HingeCover.lean: `hingeCoverX_gfp` (proof template), `landing_closed` / `hcl_of_landing` (closure at any atom
  m ≤ b0, independent of y), `c1World_of_hingeCoverX_land` (template for an end-to-end HJD theorem).
- HingeRegion.lean: `hingeK_U`, `hingeTop`. CycleAtom.lean: `c1World_of_cycleGfpStage`, `cycleAtom_gfp_dom`,
  `edgeAtom_mem_one`. SideEntry.lean: `mem_succ_of_a`, `mem_succ_iff`, `mem_succ_of_le_b`. Derived.lean: `le_a`,
  `row_a`.
- EdgeJoinStage.lean: `c1World_of_ahc1`, `height_lt_sup_of_ne`. StageNB.lean: `htUp_of_tk_ohBelow`.
  GapPotential.lean: `height_strictMono`.
- brief425/HingeGen425.lean (new, compiles against `import Mordor`):
  - hinge covers: `hingeCoverT_gfp`, `hingeCoverD_gfp`, `dom_of_le`, `cga_of_hingeCoverD`, `hingeCoverX_of_T`;
  - diagonal hull: `diag_sSup`, `diagHull`, `diagHull_le`, `diagHull_diag`, `le_diagHull`, `diagHull_mono`;
  - generator forms: `hingeCoverX_gen`, `hingeCoverX_split`, `cga_of_hingeCoverA`, `hingeCoverA_gen`;
  - GfpStage: `c1World_of_gfpStage`, `ahc1_of_gfpStage`, `gfpStage_of_cycleGfpStage`, `gfpStage_of_flat`.

## Failure signature, recomputed

The worker reads the signature as "single-step naming of y". I agree, and sharpen it. Every refuted HingeCover form
(HJA, HCA, HC2, GOA, GO2 and now HJ2A, HJ2AT) certifies each needed row through an edge atom placed below the witness
(m ≤ y).
- Position forces y to be large. On gl_U7_R5_s5 a large enough y in R_2 exists only on the b-route: in both HJ2A models,
  every HJ2 witness lies below a b-route point and none below any a(z).
- DomRoute replaced position with action (domination), but demanded it at every edge atom of the cycle. It fell on the
  room branch.

**Inversion.** Keep the canonical action witness y = a(z) (the form refuted as HJA). Ask only that the atoms of the edges
actually used in the cover are dominated at T_y.

## Lead programme: the dominated hinge cover at a(z) (HJDa)

**Candidate (conjectural).** HJDa: for every finite lattice (tested: distributive only), every monotone F with
HU F H 2 1, and every
simple cycle C of rows, there is a flat z (z ∈ R_1) such that y = a(z) satisfies
- (D1) y ≤ F(y, T_y), where T_y = ⋀{T : J_C ⊔ y ≤ T, F(y,T) ≤ T}, and
- (D2) J_C ≤ y ⊔ ⋁{b1 : b0 → b1 an edge of the full row graph, m = b0 ⊓ b1 an atom, λ_b0 ⊔ λ_b1 ≤ T_y,
  m ⊔ F(m, T_y) ≤ F(y, T_y)}.

**Conditional payoff (proved, `hingeCoverD_gfp` / `cga_of_hingeCoverD`).** Write T = T_y.
- For each edge in (D2): m ≤ b0 ≤ λ_b0 and m ≤ b1 ≤ λ_b1, and the lines are landings. So `landing_closed` (with
  s = m ≤ b0, resp. b1) gives closure of both lines under F(m,·).
- HU_1 at the atom m feeds `hingeK_U`: b1 ≤ F(m,T) ⊔ m ≤ F(y,T), by domination.
- With (D1), every x ≥ y above all those b1 is ≥ J_C. So J_C ≤ F(y,T), and F(y,T) is prefixed and ≥ J_C ⊔ y.
- Hence T ≤ F(y,T), so T ≤ a(y) (`le_a`) and J_C ≤ a(a(z)). That is CGA. Since a(z) ∈ R_2, it is also CGS, and
  `c1World_of_cycleGfpStage` gives C1 (world). Two distinct lines of the cycle have height 3 and lie below J_C.

**Placement.** HJA ⟹ HJDa ⟹ CGA ∧ HJD-stage. HJ2 ⟹ HJ2T ⟹ HJD-stage ⟹ CGS ⟹ GfpStage(2) ⟹ AHC1(2) / C1 (world).
- HJDa is weaker than HJA, which is refuted, and stronger than CGA.
- HJDa is not comparable on file with HJ2: neither is known to imply the other.
- DomRoute (refuted) is not comparable: it asks domination at every cycle edge atom with T the bound of J_C alone, and
  allows y = z.

**Testability class.** Finitely refutable (∀ cycle ∃ flat z, a stage form).
**Hypothesis world.** HU_1 plus one simple cycle. It is populated on every corpus: mutant SAT at 72 and in every
gl_U7_R5_s5 cube. Not vacuous.

**Counterexample anatomy and room.** The nearest refuted relatives are HJA and HJ2A. Both fail on gl_U7_R5_s5 and
are not known to fail elsewhere (HJ2A holds at 72). Their failures there are cycles of length 8–9 with one atom on
three consecutive edges, width 35. A counterexample to HJDa is expected to need at least those coordinates. HJDa holds
on all of those models and on every gl_U7_R5_s5 cube.

Room vector reached:

| dimension | reached |
|---|---|
| height | 7 (72, U7R5, 96); 8 at 128 gl_U8_R6_s7 |
| width | 18, 25, 35 (U7R5), 30 (U8R6) |
| cycle length | up to 10 (B′-cube model) |
| carried atom run | 3 |
| h(⊤) − h(J_C) | 0 or 1 in the U7R5 models; ≥ 2 forced in the gl_U8_R6_s7 JH6 run |

The room branch h(⊤) − h(J_C) ≥ 2 (84, 92, U8R6) is reached by the U8R6 runs: the unrestricted one, and the JH6 run
(h(J_C) ≤ H − 2), UNSAT 4287.8 s. 84 and 92 are owed; brief423 found no failing mutant there for HJ2.

**Mode.** Signature inversion: position → action. **Limit.** HJDa certifies CGA, not HJ2: the witness is a(z), never a
b-route point. If HJDa fails at 84/92 or off the distributive class, the b-route will be needed for domination as
well.

**Decisive open step.** From the cycle, produce one flat z such that every join-irreducible of J_C outside a(z) lies
below a row b1 reached by a full-graph edge whose atom is dominated at T_{a(z)}, and such that a(z) ≤ F(a(z), T_{a(z)}).

Sub-question for the worker: is a maximal flat z always enough? Unlike HJ2A (`hingeCoverA_gen`), HJDa is not obviously
monotone in z, because T and the domination change with z.

## Other programmes

**P2. Deciding gl_U7_R5_s5 by symmetry (mode: set-aside reversal of "the lattice is too big"; result in hand).**
- The lattice is all 2⁷ subsets. Every permutation of the seven coordinates is a lattice automorphism σ.
  F ↦ σ∘F∘(σ⁻¹ × σ⁻¹) preserves monotonicity, h, λ, rows, the row graph, R_j, a, b, HU_1, cov_J, the diagonal and
  T_y. So every statement here is S_7-invariant, and also invariant under rotation of the cycle.
- In 2⁷ a line λ_c has height 3 and contains c and its successor, so λ_c = c ∪ succ(c) (as `line_eq_succ_sup` states).
- Case A: some position has m_{i−1} ≠ m_i. Then c_{i−1} = {x,y}, c_i = {y,z}, c_{i+1} = {z,w} with w ∉ {x,y}; w = x
  would force λ_{c_i} = λ_{c_{i−1}}. Map x,y,z,w ↦ 0,1,2,3.
  - c_{i+2} shares 2 or 3 with c_{i+1}. Distinctness and λ_{c_{i+2}} ≠ λ_{c_{i+1}} exclude {1,2} and {1,3}.
  - N ≥ 4, since c_{i+2} = c_{i−1} is impossible: it is disjoint from c_{i+1}.
  - So c_{i+2} ∈ {{0,2}, {0,3}, {2,u}, {3,u}}, with u ∈ {4,5,6} and residual S_3. That gives four cubes:
    c = ({0,1}, {1,2}, {2,3}, x) with x = {0,2}, {0,3}, {2,4}, {3,4}. Set values 3, 6, 12 and then 5, 9, 20, 24.
- Case B′: some position has m_{i−1} = m_i. The rows are {x,y}, {y,z}, {y,w} with w ≠ x by the line condition. This is
  one cube ({0,1}, {1,2}, {1,3}), values 3, 6, 10.
- A ∪ B′ covers every cycle. No theorem is used: the constant-atom case is covered by B′, not by `noClosedCycleK_region`.
- Implemented as unit clauses: the root is c_0, rows in S, successor literals. bk425 env `SYMV`; enc425 env `SYMV`.
- **Decided.** HJ2 is UNSAT in all five cubes in both encodings, so HJ2 holds on gl_U7_R5_s5 and with it CGS
  (`cgs_of_hingeCoverX`) and C1 (world). CGA: all five cubes UNSAT in bk425 and in enc425.
- Expected verdict: `proves` for the named open case "HJ2 / CGS / CGA on gl_U7_R5_s5" once the worker re-runs. The
  method on other lattices needs their automorphism groups.

**P3. GfpStage(2) as the proof target (mode: ladder audit).**
- Candidate: under HU_1, every simple cycle forces some s ∈ R_2 with h(a s) ≥ 4.
- Payoff, proved: `c1World_of_gfpStage` and `ahc1_of_gfpStage`.
- Placement: CGS ⟹ GfpStage and FlatGfp(2) ⟹ GfpStage (`gfpStage_of_cycleGfpStage`, `gfpStage_of_flat`).
- Testability: finitely refutable. But it is implied by CGS, which is decided on every corpus, so an exact run (enc425
  flags HU1+AH2+SC) can only be UNSAT there: **silent by implication**. Not run.
- Value: the weakest target on the CGS branch. It does not mention J_C or the cycle's lines, so a proof may use any high
  post-fixed point reachable through R_2, including b-route points.
- Decisive step: show HU_1 ∧ (∀ s ∈ R_2, h(a s) ≤ 3) has no simple cycle. FlatGfp(2) is the special case s flat, open
  with power at 72–96.
- Expected verdict: `normal form` for the ladder position; the statement itself `needs direct proof`.

**P4. Generator normal form of HJ2, and the b-route (mode: canonical form).**
- Proved: `hingeCoverX_gen`. If y ∈ R_2 carries HJ2's data, then so does d(g) = diagHull(g) for the R_2 generator g ≥ y.
  Here d(g) is the largest y ≤ g with y ≤ F(y, J ⊔ y), and it exists because the diagonal is join-closed
  (`diag_sSup`).
- So HJ2 ⟺ some maximal generator of R_2 (in R_1, a(R_1) or b⁻¹(R_1)) has a covering diagonal hull.
- `hingeCoverA_gen` reduces the a-route to maximal flat z. HJ2A is refuted on gl_U7_R5_s5, HJ2B (b-route only) at 72,
  and HJF (flat only) at 72. So any proof of HJ2 must case-split on the generator's route. In samples the a-route
  carries the witness at 72–128 and the b-route on gl_U7_R5_s5.
- Open: a statement saying *when* the b-route is needed. Candidate for the worker, untested: "if no maximal flat z has a
  covering d(a z), then some b-route g with b(g) a CGA witness has a covering d(g)". Samples only: it holds on both HJ2A
  models. Not probed exactly.
- Expected verdict: `normal form` (Lean).

## Probe scripts

All in `brief425/probes/`. Corpus lattices are copied into `brief425/runs/`.

- **lib425.py**: independent brute force written from the statements, sharing no code with bk423, enc423 or the vrf4xx
  scripts.
  - Order by bitmask inclusion; joins and meets by bounds; height by chains; a and b by Kleene iteration; R_0..R_3;
    lines by descent; rows; the full row graph.
  - Per-cycle J_C, the diagonal, T_y, cov_J, cov_T, and the dominated cover `covD` / `hjd`.
  - It asserts that F is monotone and that sigma is one simple cycle of real edges.
- **vrf425.py**: brute-force verdicts on a stored model: HJ2, HJ2A, HJ2B, HJF, HJ2T, HJ2AT, HJD, HJDA, HJDF, CGS, CGA,
  CGB. Every model in `cex/` and every SAT model below was checked with it.
- **bk425.py** = brief423's bk423 (Birkhoff encoding: f(x,y,p) ⟺ join-irreducible p ≤ F(x,y), upward-forced stages,
  exact descents and landings, one forced simple cycle) plus the following.
  - `SYMV=v0,v1,v2[,v3]` (set values): unit clauses rt(c0), S(c_i), Tc(c_i, c_{i+1}).
  - Columns HJ2A / HJ2B. pre(y) is forced TRUE when y ≤ F(y, J_C ⊔ y). ina2(z,y) is forced TRUE when y ≤ a(z), via
    post-fixed w ≥ y and cover-chain propagation. inb(y) is forced TRUE when y ≤ g with F(x,g) ≤ x for some x with
    r(1,x). Clause: no witness.
  - Columns HJDA / HJDF / HJD (the lead and its mutant):
    - T_y is exact: one-hot eqT(y,e) tied to bits, prefixed, ≥ J_C ⊔ y, and least.
    - gT(y,p) ⟺ p ≤ F(y,T_y) and hT(m,y,p) ⟺ p ≤ F(m,T_y), both exact.
    - td(y), lT(b,y) (λ_b ≤ T_y) and dm(m,y) (m ⊔ F(m,T_y) ≤ F(y,T_y)) are forced TRUE whenever the property holds.
      Their escape literals imply real violations.
    - bdD(y,p): p ≤ J_C, p ≰ y, and every full-graph atom edge into a row ≥ p fails eg, lT or dm.
    - HJDA: [¬r(1,z), ¬eqA(z,y), ¬td(y)] ∨ bads(y), with eqA exact (y = a(z)). HJDF: [¬r(1,y), ¬td(y)] ∨ bads(y).
  - Every SAT model is replayed by vrf420, vrf423 and lib425.
- **enc425.py** = the worker's enc423 (exact-stage order encoding; flag SC = one simple cycle) plus `SYMV`: unit clauses
  rt[c0], S[c_i], SCv[c_i, c_{i+1}]. Imports were redirected to brief425/probes (copies of vrf405, vrf416, vrf423w).
- **anat425.py, anat425b.py, anat425c.py**: anatomy and bank replay on the stored models (brief423/runs/models_in.json,
  111 paths). Samples only, except that a failure on a stored model is a refutation.

### Report lines

```
HJ2 | gl_U7_R5_s5 128 exact, symmetry cubes A{5,9,20,24} ∪ B′ | ∀C ∃y∈R_2 diag ∧ J ≤ cov_J(y); SAT = a cycle with no witness
  bk425:  UNSAT 182.5 / 286.6 / 235.3 / 258.1 / 817.0 s (A5 / A9 / A20 / A24 / B′)
  enc425: UNSAT 232.2 / 298.1 / 264.0 / 332.2 / 760.4 s
  hypothesis models: HU1-cycle models in every cube (mutant SAT) | candidate failures 0 |
  mutant HJF (flat y; refuted relative): bk425 SAT 39.3 / 17.3 / 14.9 / 34.9 / 28.6 s; 3-row cube bk 14.0 s, enc 73.7 s,
  every model replayed (vrf420/vrf423/vrf423w and vrf425: HJF False, HJ2 True) -> HOLDS WITH POWER (decided, 2 encodings)

CGA (CGSA) | gl_U7_R5_s5 128 exact, same five cubes | ∀C ∃ y ∈ R_1 ∪ ↓a(R_1), J ≤ a(y); SAT = a cycle with no witness
  bk425:  UNSAT 374.1 / 214.3 / 169.2 / 213.6 / 602.7 s | mutant CGS1 (flat y) SAT 81.5 s in cube A9 (vrf425: CGF False)
  enc425: UNSAT 255.3 / 323.3 / 311.9 / 427.8 / 1152.2 s | mutant CGF SAT 50.1 s in cube A9, replay ok
  -> HOLDS WITH POWER (decided, two encodings)

HJ2A | 72 exact | ∀C ∃ flat z ∃ y ≤ a(z) diag ∧ J ≤ cov_J(y) | UNSAT 25.1 s | mutant HJ2B SAT 5.3 s -> held at 72
HJ2A | gl_U7_R5_s5 cube A9: SAT 154.3 s; cube A20: SAT 120.9 s; both replayed (vrf423, lib425, vrf425: HJ2A False,
  HJ2AT False, HJ2 True via b-route, CGA True) -> REFUTED (cex/hj2a_hu1_k2_U7R5.json, cex/hj2a_hu1_k2_U7R5_b.json)
  (cube A5 UNSAT 249.9 s; A24 stopped after the refutation, moot)

HJDa (lead, HJDA) | 72 exact | ∀C ∃ flat z: y = a(z), y ≤ F(y,T_y), J ≤ covD(y); SAT = a cycle with no such z
  hypothesis models: yes (mutant SAT) | candidate UNSAT 91.3 s | mutant HJDF (flat y) SAT 7.0 s, replayed
  (vrf425: HJDF False, HJDA True) -> holds with power at 72
HJDa | gl_U7_R5_s5 cubes | A20 UNSAT 368.0 s, A9 UNSAT 567.8 s (the HJ2A-refuting cube), A5 UNSAT 860.2 s,
  A24 UNSAT 600.7 s, B′ UNSAT 1520.6 s | mutant HJDF (flat y) SAT 16.4 s by search in cube A9, replayed (vrf425:
  HJDF False, HJDA True; cex/hjdf_mutant_hu1_k2_U7R5_symA9.json) -> HOLDS WITH POWER on gl_U7_R5_s5 (all five cubes;
  one encoding). This is the lattice where HJA, HJ2A, HJ2AT, GOA, HCA and HC2 all fail.
HJDa | 96 gl_U7_R8_s8 exact | candidate UNSAT 1157.2 s | mutant HJDF SAT 31.2 s by search, replayed
  (cex/hjdf_mutant_hu1_k2_U7R8.json; also HJDF False on banked s420_atomjoinstage_hu1_k2_U7R8) -> holds with power
HJDa | 128 gl_U8_R6_s7 exact | candidate UNSAT 4050.5 s | mutant HJDF False on the banked search-found
  s420_cyclegfpflat_hu1_k2_U8R6 (vrf425) -> holds with power
HJDa | 128 gl_U8_R6_s7, HU1+JH6 (h(J_C) ≤ H − 2, the room branch) exact | hypothesis models: yes (banked
  s423_dma/dmz_hu1_jh6 are JH6 models; brief423 SC0+JH6 SAT 51.8 s) | candidate UNSAT 4287.8 s | mutant HJDF False on
  the banked search-found room-branch model s423_dma_hu1_jh6_k2_U8R6 (h(J_C) = 6, H = 8; vrf425) -> holds with power on
  the room branch (where DomRoute fell)
HJDa | bank replay, 111 stored models: 67 HU_1 simple-cycle models (43 skipped: S is not one simple cycle; 1 not HU_1)
  HJDA True on 67/67 (incl. s423_dma (DomRoute room-branch cex), s423_hja/hca/hc2/goa (U7R5)); both new hj2a cex
  checked separately with vrf425: HJDA True;
  HJDF False on 26/67 -> no stored refutation (bank replay, not evidence)

HJ2B (b-route only; mutant) | 72 exact | SAT 5.3 s, replayed (HJ2B False, CGB True) -> refuted (it implies CGB, and
  s421_cgbroute refutes CGB: vrf425 confirms HJ2B False there too)
```

The gen28 runs (not counted) were all UNSAT, 0.2–1.1 s: HJ2, HJ2A, HJ2B, HJDA, HJDF, HJD in bk425, and HJ2 in enc425.
On gen28 these columns are silent: no mutant fails there.

### Run accounting

A run is one (statement, named lattice ≥ 72, encoding). The five budgeted runs:
1. HJ2 on gl_U7_R5_s5, bk425 symmetry cubes (decisive; five cubes, all under the 2 h cap).
2. HJ2 on gl_U7_R5_s5, enc425 symmetry cubes.
3. HJ2A at 72 (bk425).
4. HJDa (lead) at 72 (bk425); this is the reserved lead run.
5. HJDa on gl_U7_R5_s5, bk425 cubes.

Extra runs, beyond budget, listed in full:

| extra run | purpose |
|---|---|
| HJ2A on gl_U7_R5_s5 (cubes A5, A9, A20; A24 stopped) | gave the refutation |
| CGA on gl_U7_R5_s5, bk425 (5 cubes) and enc425 (5 cubes) | decision of CGA |
| HJDa at 96 | room push |
| HJDa at 128 gl_U8_R6_s7 | room push |
| HJDa at 128 gl_U8_R6_s7 with HU1+JH6 | room branch |
| HJ2B at 72; HJDF at 72, at 96 and in U7R5 cube A9 | mutants |
| HJF in each of the 5 cubes (bk425), HJF in the 3-row cube (bk425 and enc425); CGS1 (bk425) and CGF (enc425) in cube A9 | mutants per cube |

## Pushes owed

- HJDa:
  - a second encoding (worker; enc425 plus exact T_y);
  - 84 and 92 (the room branch there has no known failing mutant, as for HJ2);
  - a non-distributive lattice: bk425 and enc425 are Birkhoff/distributive-only. brief410/probes/gen410.py generates
    non-distributive lattices, and lib425 can check given models.
- HJ2 and CGA on gl_U7_R5_s5: done in two encodings each. The worker should re-run in an independent encoding, with
  independent symmetry units.

## Already failed (do not repeat)

- **Positional hinge covers** (edge atoms ≤ y): HJA, HCA, HC2, GOA, GO2 (s423_*, U7R5); HJ2A and HJ2AT (brief425
  cex/hj2a_*, U7R5).
- **Route-restricted witnesses:** CycleGfpFlat / HJF / HJDF (flat), CycleGfpBRoute / HJ2B (b-route), AtomJoinStage.
- **Every named-position CGA witness** (s422_*).
- **DomRoute:** domination at every cycle edge atom (s423_dma, room branch).
- **HJ2's conditions at every CGS witness** (s424_hxd_*, s424_hxc_*).
- **HJ2-up** ("every maximal diagonal point of R_2 is a witness"): fails on stored models, e.g.
  s420_atomjoinstage_hu1_k2_U7R3, where two maximal diagonal points have cover height 6 < h(J_C) = 7 (anat425.py; a
  stored model, so a refutation).

## Hard constraints

- Design rules (frontier §4): a C1 proof uses an entry clause of `tight_succ_iff`. GfpStage is the a(R_2)-low clause;
  HJDa feeds it through CGS. Statements must be run on a generic lattice.
- Sharpness: HU_1 cannot be dropped. The no-world forms of the hinge statements are SAT (frontier §2c).
- No sorry, no new axioms, no native_decide or bv_decide. Never report samples as evidence.

## Formalization order

1. Done here: the 18 declarations in `brief425/HingeGen425.lean`. Move them into the tree, e.g. next to HingeCover.lean,
   after the worker's audit.
2. `c1World_of_hingeCoverD_land`: the end-to-end form of HJDa ⟹ C1 (world). Template: `c1World_of_hingeCoverX_land`
   with `hingeCoverD_gfp`. The closure at each cover atom comes from `landing_closed` with s = m ≤ b0 (resp. b1) and
   needs nothing about y.
3. HJA ⟹ HJDa as a Lean lemma (from `dom_of_le` and monotonicity).
4. If HJDa survives its pushes, attack the decisive step on maximal flat z first. Use `hingeCoverA_gen`'s pattern, but
   T_{a z} and the domination are not monotone in z: a lemma on how T_y moves along a(·) is the first thing to try.

## Expected report

One verdict per programme:
- **Lead HJDa:** `provisional` if the worker's second encoding agrees. It already holds with power at 72, 96,
  gl_U7_R5_s5 and gl_U8_R6_s7, including the JH6 branch, in one encoding. It becomes `new conjecture` once pushed (84/92,
  a non-distributive lattice). Otherwise `refuted`, with the banked model. Also `conditional lemma` for its payoff: proved,
  `hingeCoverD_gfp`, `cga_of_hingeCoverD`.
- **P2 (U7R5 by symmetry):** `proves` for the named open case "HJ2 / CGS / CGA / C1 (world) on gl_U7_R5_s5" (two
  encodings here; worker re-run).
- **P3 (GfpStage):** `normal form` for the ladder position (Lean); the statement `needs direct proof`; probes silent by
  implication.
- **P4 (generator normal form):** `normal form` (Lean), with HJ2A `refuted` (banked).

## Frontier corrections

1. §2b HJ2 row and §3 ladder: "gl_U7_R5_s5 undecided" is now **decided: HJ2 holds**, in two encodings by symmetry
   cubes (brief425). With it CGS holds there (`cgs_of_hingeCoverX`). CGA holds there in two encodings.
2. §2b "C1 in the world" row ("128 (gl_U8_R6_s7, gl_U7_R5_s5) not decided"): stale. CGS has been decided at
   gl_U8_R6_s7 in two encodings since §34.3z⁴²⁰, and `c1World_of_cycleGfpStage` is proved. So C1 (world) at k = 2
   holds on gl_U8_R6_s7, and now on gl_U7_R5_s5, by implication. Likewise AHC1(2): `ahc1_of_gfpStage` ∘
   `gfpStage_of_cycleGfpStage`. NEXT item 1 ("AHC1(2) on #18") is owed only on lattices where CGS is undecided.
3. §3 ladder: insert GfpStage(2) (HU_1 ∧ AH_2 ⟹ no cycle) between CGS / FlatGfp(2) and AHC1(2) / C1 (world), with
   `c1World_of_gfpStage`, `ahc1_of_gfpStage`, `gfpStage_of_cycleGfpStage`, `gfpStage_of_flat`. FlatGfp(2) ⟹ AHC1(2) was
   not recorded.
4. §2c add HJ2A and HJ2AT (refuted, U7R5, brief425 cex/hj2a_*) and HJ2B (b-route HingeCover; at 72; it implies CGB,
   already refuted by s421_cgbroute).
5. §3 add HJ2T and HJD-stage between HJ2 and CGS (`hingeCoverT_gfp`, `hingeCoverD_gfp`, `dom_of_le`), and HJDa below
   CGA (`cga_of_hingeCoverD`).
6. §7 corpora: gl_U7_R5_s5 is the full Boolean lattice 2⁷. Its S_7 symmetry, with cycle rotation, reduces every cycle
   statement to five prefix cubes (brief425 P2). Exact runs that stalled at 2.5 h finish in 3–14 minutes per cube.
7. §4 failure signature: add "positional cover (m ≤ y)". At gl_U7_R5_s5, positional covers exist only below b-route
   generators (both HJ2A models).
8. Bank: two new refuting models to add, brief425/cex/hj2a_hu1_k2_U7R5.json and hj2a_hu1_k2_U7R5_b.json (statements
   HJ2A and HJ2AT; world HU_1, k = 2). The mutant models in cex/ are power evidence, not refutations of open statements
   (HJ2B, HJDF, HJF, CGS1).
