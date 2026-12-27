# Brief run 59 (brief403): the cycle's line join, the column-J chain, and R_3

## Repository and pin

- kaol/mordor at `ced0fcf` (§34.3z⁴⁰² direct: ARoute's witness is the hub; JoinPost0(2) and JFlat(2) put the cycle's
  line join into R_2). The checkout was read-only. Everything this brief wrote is under
  `/home/user/mordor/experiments/amalgamation/brief403/`.
- Lean: `brief403/JoinStage3.lean` (`import Mordor`, namespace `Mordor.OrbitHeight`), compiled with
  `cd /home/user/mordor/lean && lake env lean /home/user/mordor/experiments/amalgamation/brief403/JoinStage3.lean`
  (Lean 4.28.0). No sorry, no new axioms, no `native_decide`/`bv_decide`; `#print axioms` gives only `propext`,
  `Classical.choice`, `Quot.sound` for every declaration.

## Mission

Stop predicting at which named point and after how many steps the line join J is crossed. Argue from the whole column-J
chain ⊥, F(⊥,J), F(F(⊥,J),J), … and from stage membership along it, and aim at J ∈ R_3. That is all C1(world) needs.

## Frontier

### Definitions restated (k = 2 throughout)

- L is a complete lattice with `NoChain α (H+1)`, rank h = `height H`, h ⊥ = 0. A column B is **high** when h B ≥ 4.
  F : α →o α →o α. a(x) = gfp of row x and b(y) = lfp of column y (`row_a`, `col_b`, Derived.lean); `le_a`: y ≤ F x y ⟹
  y ≤ a x.
- Stages: R_0 = ↓⊥, R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j)) (`Rk`, Orbit.lean). Equivalently (`mem_succ_iff`,
  SideEntry.lean), w ∈ R_{j+1} iff w ∈ R_j, or w ≤ a x for some x ∈ R_j, or b w ∈ R_j. Entry routes: `mem_succ_of_a`
  (SideEntry.lean) and `mem_succ_of_b` (SingletonLowerTransfer.lean:52); `flat_bot_mem_one` (EdgePolygon.lean):
  F ⊥ B ≤ ⊥ ⟹ B ∈ R_1.
- **HU_j** (`HU F H 2 j`, StageNB.lean): for every s with h s ≤ j and every B ≥ s with h B ≥ 4, ¬ F(s,B) ≤ s. A **pin**
  is a failure (t,B) of HU_1 at an atom t.
- **Cycle set** S: height-2 rows q < λ_q (λ_q = landing, the first point of row q's descent from ⊤ with h ≤ 3), edge
  c → e iff e ≠ c, e ≤ λ_c, λ_e ≠ λ_c; every row of S has an out-edge inside S. λ_c = c ⊔ e (`line_eq_sup`, ExitUp.lean).
  The **line join** is J = ⋁_{c∈S} λ_c. Write p = F(⊥,J), u = F(⊥,⊤) (so p ≤ u).
- **Column-J chain**: x_0 = ⊥, x_{i+1} = F(x_i, J), i.e. x_i = (col F J)^[i] ⊥. It increases and reaches b(J)
  (`colChain_eq_b`, below). JoinPost0 says x_2 ≥ J. JFlat says row ⊥ stops after two steps from J (F(⊥,F(⊥,J)) = ⊥).

### Established results used

- `c1World_of_edgeJoinStage` (EdgeJoinStage.lean): C1 in the level-2 world follows from "under HU_1 every cycle set has
  two distinct height-3 points x, y with x ⊔ y ∈ R_3". The world makes R_3 tight. Restated with the join J as
  `c1World_of_joinStage3` (brief403/JoinStage3.lean).
- `mem_two_of_joinPost`, `mem_two_of_le_joinPost` (EdgeJoinStage.lean): JFlat ∧ JoinPost0 ⟹ J ∈ R_2.
- `aBot_eq_bot_of_cycle_hu2` (BiFixed.lean): HU_1 and a cycle force a ⊥ = ⊥. Then R_1 is the flat set
  {y : F(⊥,y) = ⊥} (`mem_one_iff_flat_of_aBot`).
- `land_capture_row` (TightPoly.lean): line closedness. For x ≤ c, A ≤ F(x,A) ⊔ λ_c ⟹ A ≤ λ_c. So J ≰ F(x,J) for every
  x below a row of S, and a chain point where the chain first crosses J lies below no row of S.
- `pin_eq_botImage` (Hub.lean): a pin at column B sits at F(⊥,B). Hence HU_1 ⟺ HU_0 ∧ no high B with F(⊥,B) an atom and
  F(F(⊥,B),B) = F(⊥,B). In words, HU_1 constrains only the first two points of the chain of every high column.

### Exact open targets

- **JoinPost0(2)**: HU_1 ∧ cycle set S ⟹ J ≤ F(p,J). Open, two encodings with power (gen28, gl_U8_R4_s3, #18; §34.3z⁴⁰²).
- **JFlat(2)**: HU_1 ∧ S ⟹ F(⊥,p) = ⊥. **Refuted by banked models** (see Frontier corrections).
- The target these serve: **EdgeJoinStage_3(2)** (some internal edge join in R_3), and through it C1(world). A cheaper
  sufficient condition is **JoinStage₃(2)**: J ∈ R_3.

## Ladder audit

Each placement is re-derived from proved lemmas (all in `brief403/JoinStage3.lean` unless named otherwise).

```
C1(world), k = 2
 ⟸ EdgeJoinStage_3(2)                         [P c1World_of_edgeJoinStage]
 ⟸ JoinStage₃(2): J ∈ R_3                     [P c1World_of_joinStage3 (Rk_down from the edge join to J)]
    ⟸ ChainCross_2(2) (LEAD)                  [P mem_succ_of_chainCross]
       ⟸ JoinPost0 ∧ PStage2                  [P chainCross_of_joinPost_stage]; directly [P mem_three_of_joinPost_stage]
          PStage2 (p ∈ R_2) ⟸ UStage2 (u ∈ R_2)   [P botImage_mem_of_hub_mem]
          PStage2 ⟸ PB (F(⊥, b p) = ⊥)       [P mem_two_of_b_flat]
          PStage2 ⟸ JFlat                     [P flat_bot_mem_one, Rk_mono]
          PStage2 ⟸ JFlat≠⊤ ∧ (J = ⊤ ⟹ UStage2)   [P pStage2_of_split]; JFlat≠⊤ provisional (R5, #18)
    ⟸ JoinPost ∧ UStage2  (J ≤ F(u,J), u ∈ R_2)   [P mem_three_of_hubPost_stage]
    ⟸ JoinStage₂(2): J ∈ R_2                  [R_2 ⊆ R_3]
       ⟸ ChainCross_1(2)                       [P mem_succ_of_chainCross, k = 1]   REFUTED (bank)
          ⟸ JoinPost0 ∧ JFlat                  [P chainCross_of_joinPost_stage with p ∈ R_1; P mem_two_of_joinPost]
             JFlat REFUTED (bank: s377_limitwitness_k2_c7_18, s382_hubbridge_hu1_k2_c7_18, s383_bandbridge_hu1_k2_c7_18,
             s384_resflat_hu1_k2_c7_18; brief403/cex/b403_jflat_hu1_k2_c7_18_{lw,hb}.json)
```

Findings:

1. **The rung "JoinPost0 ∧ JFlat" is dead.** JFlat fails on four banked HU_1 models on closure 7 14 10 20 #18. All four
   satisfy JoinPost0, so the conjunction, not JoinPost0, is what fails. JoinStage₂ still holds in those models (J = ⊤ ∈
   R_2), so JoinStage₂ itself stays open, but it has lost its only proposed route.
2. **R_2 was more than C1 needs.** `c1World_of_edgeJoinStage` takes the edge join in R_{k+1} = R_3. The worker
   targeted R_2 because the payoff lemma `mem_two_of_joinPost` came that way. Aiming at R_3 replaces JFlat by PStage2
   (p ∈ R_2), which is strictly weaker. PStage2 holds in every stored HU_1 model, including the four JFlat
   counterexamples, where b(p) = 6 is flat (samples only).
3. **JoinStage₂ / EdgeJoinStage_2 vs JoinStage₃.** EdgeJoinStage_2 matters only for EntryC1(2) (`entryC1_of_edgeJoinStage`),
   which is a side rung. For C1 the R_3 forms are enough. Recommendation: move the lead target from R_2 to R_3.
4. **JFlat at J = ⊤ is a statement already refuted on file.** In the JFlat counterexamples J = ⊤, so p = u and JFlat
   reads "u is flat". §34.3z³⁷⁷ already refuted that statement ("dual u flat", banked with s377_limitwitness). The
   §34.3z⁴⁰² note "B = ⊤ fails both (FullU refuted)" did not catch that J = ⊤ actually occurs.
5. **JoinPost0 is a fixed-length statement**: the column-J chain crosses J at step 2. The length of this chain is a
   room dimension. Under HU_1, every stored model crosses at step exactly 2. Under HU_0 the bank has crossings at steps 3,
   4 and 5 (`s401_ejs2_hu0_k2_U8R4`: chain 0, 1, 6, 18, 29, 47 with J = 27 ≤ 47). ChainCross removes the constant.
6. **The HU_0 siblings fail exactly** (run R1, gen28, variant HU_0): JS3, PS2, U2, JA1, JFn are all SAT, and the JS3
   model also refutes the HU_0 form of ChainCross_2 (`brief403/cex/b403_chaincross_hu0_k2_gen28.json`: chain 0, 7, 18,
   23 with 23 ∉ R_2, J = 25 ≰ 23). So HU_1, not HU_0, is the world input of the lead.
7. Pointless rungs: JoinStage₂ is not needed for C1 (finding 2). LineHub/HubRoute (§2b) are implied by JoinPost and have no
   payoff of their own beyond ARoute. JoinPost has a payoff now: with UStage2 it gives J ∈ R_3
   (`mem_three_of_hubPost_stage`).
8. Not equivalent to the target. ChainCross_2 does not follow from J ∈ R_3: a chain point outside R_2 may stay below J
   while J enters R_3 by another route. In the world (R_3 tight) ChainCross_2 is the contradiction-mode form of C1; in
   the relaxation (HU_1 only) it is a non-vacuous finite statement (models below).

## Reuse

- Orbit.lean: `Rk`, `Rk_down`, `Rk_succ`, `bot_mem_Rk`.
- Derived.lean: `row_a`, `col_b`, `le_a`, `b_le`. SideEntry.lean: `mem_succ_of_a`, `mem_succ_of_le_b`, `mem_succ_iff`,
  `b_route_iff`, `a_route_maximal`. SingletonLowerTransfer.lean: `mem_succ_of_b`.
- EdgePolygon.lean: `flat_bot_iff_b`, `flat_bot_mem_one`. BiFixed.lean: `aBot_eq_bot_of_cycle_hu2`,
  `mem_one_iff_flat_of_aBot`, `b_eq_bot_iff`.
- EdgeJoinStage.lean: `c1World_of_edgeJoinStage`, `c1World_of_edgeJoinStage_k`, `entryC1_of_edgeJoinStage`,
  `mem_two_of_joinPost`, `mem_two_of_le_joinPost`, `mem_two_of_flatLine_gfp`.
- ExitUp.lean: `line_eq_sup`, `exitUp_no_twoCycle`. TightPoly.lean: `land_capture_row`. Hub.lean: `pin_eq_botImage`,
  `hub_line`. LateParent.lean: `le_a_of_upper`, `le_a_of_interval`, `eq_of_le_of_height_ge`.
- GapPotential.lean: `height_strictMono`, `height_le`. GroundCut.lean: `NoChain`, `chainTo`.
- New (brief403/JoinStage3.lean): `mem_three_of_joinPost_stage`, `mem_three_of_le_joinPost_stage`,
  `mem_three_of_hubPost_stage`, `botImage_mem_of_hub_mem`, `mem_two_of_b_flat`, `pStage2_of_split`, `colChain_stab`,
  `iterate_bot_le_lfp`, `colChain_eq_b`, `mem_succ_of_chainCross`, `chainCross_of_joinPost_stage`,
  `c1World_of_joinStage3`.

## Lead programme: ChainCross_2(2)

**Candidate lemma (conjectural).** Let L be a complete lattice with `NoChain α (H+1)`, F : α →o α →o α, and assume
`HU F H 2 1`. Let S be a cycle set of height-2 rows, J = ⋁_{c∈S} λ_c and x_i = (col F J)^[i] ⊥. Then for every i,
x_i ∈ R_2 or J ≤ x_i.

**Conditional payoff (proved, `mem_succ_of_chainCross`).** If every chain point lies in R_2, then b J (a chain point by
`colChain_eq_b`) lies in R_2 and J ∈ R_3 by the b-route. Otherwise let i be least with x_i ∉ R_2. Then i ≥ 1 and
x_{i−1} ∈ R_2, and J ≤ x_i = F(x_{i−1}, J), so J ≤ a(x_{i−1}) (`le_a`) and J ∈ R_3 (`mem_succ_of_a`). Then
`c1World_of_joinStage3` gives C1(world) (any internal edge join lies below J, `line_eq_sup`).

**Placement.** JoinPost0 ∧ PStage2 ⟹ ChainCross_2 (`chainCross_of_joinPost_stage`) ⟹ JoinStage₃ ⟹ EdgeJoinStage_3 ⟹
C1(world). The k = 1 form ChainCross_1 (R_1 in place of R_2) would give JoinStage₂. It is refuted by the JFlat models,
whose chain 0, 38, 62 has 38 ∉ R_1 and J = 62 ≰ 38. ChainCross_2 is strictly weaker than JoinPost0 ∧ PStage2 in the HU_0
relaxation: `s401_ejs2_hu0_k2_U8R4` satisfies ChainCross_2 and fails JoinPost0 (one model, brute force). Under HU_1 the
two are not known to differ.

**Testability.** Finitely refutable, stage form (R_2 membership along a finite chain).

**Hypothesis world.** HU_1 ∧ a cycle set. Models (bank replay, brute force): 11 on two 28-element lattices (9 on
lat_gen28), 3 on gl_U8_R4_s3 (48), 1 on gl_U8_R2_s1 (53), 17 on #18 (63), 4 on closure 7 18 10 20 #14 (68). In the
level-2 world the hypothesis is the counterexample branch (C1 says there is no cycle), so the lemma is used in
contradiction mode. The relaxation is to drop R_3 tightness and keep HU_1, and that relaxation has the models above.

**Counterexample anatomy.** Some chain point x ∉ R_2 with J ≰ x. This means one of:
- (a) i = 1. p ∉ R_2, so p is not flat (row-⊥ descent from J has length ≥ 3), p lies below a(y) for no flat y, and b(p)
  is not flat;
- (b) i ≥ 2. The chain crosses J only at step ≥ 3 (JoinPost0 fails) and passes a point outside R_2 first.

Room coordinates per dimension:
- Row-⊥ descent length from J. It is 3 in the #18 bank models, the first named corpus with room; gen28 and gl_U8_R4_s3
  have no HU_1 model with p non-flat (R1: JFn and PS2 unsat under HU_1 on gen28; §34.3z⁴⁰² JF on gl_U8_R4_s3).
- Column-p chain reaching a non-flat lfp. Never seen under HU_1.
- Column-J chain crossing index. Always 2 under HU_1 (samples); up to 5 under HU_0 on gl_U8_R4_s3.

So the smallest named lattice where the open step can first occur is closure 7 14 10 20 #18 (63 elements, height 7,
width 18), through branch (a). No named corpus gives branch (b) room under HU_1.

**Mode.** Signature inversion: a fixed process length and a named point are replaced by the whole chain and stage
membership along it.

**Limit.** It gives J ∈ R_3, not R_2, so it does nothing for EntryC1(2) or EdgeJoinStage_2. It is k = 2 only. It does
not say why the chain crosses J. That is where the cycle set must enter.

**Decisive open step (named): CrossStep.** For a chain point x ∈ R_2 with J ≰ x, either x' = F(x,J) ∈ R_2 or J ≤ x'.
By induction from x_0 = ⊥ this gives ChainCross_2 (once the chain is above J it stays there). What a proof must
supply:
- (i) If x' is flat, or b(x') is flat (`mem_two_of_b_flat`), or x' ≤ a(y) for a flat y, then x' ∈ R_2. So a failure
  has x' and b(x') non-flat.
- (ii) Line closedness forces any crossing point to lie below no row of S. So the step "J ≤ F(x,J)" must use every
  line at once: J ≤ F(x,J) iff c ⊔ e ≤ F(x,J) for every edge, i.e. every row of S lies below F(x,J) (λ_c = c ⊔ e).
- (iii) HU_1 enters only through the first two points of high columns' chains (`pin_eq_botImage` normal form).

The step needs one of two things: a reason why a non-flat chain point x' with J ≰ x' must have b(x') flat (this is
what the #18 models show: b(38) = 6), or a reason why every row of S lies below F(x,J) once x leaves the flat set.

## Other programmes

### P2. UStage2(2): HU_1 ∧ a cycle ⟹ u = F(⊥,⊤) ∈ R_2

- Candidate (conjectural). Under `HU F H 2 1`, if some cycle set exists then F(⊥,⊤) ∈ R_2. The statement is free of S
  and J.
- Payoff (proved): UStage2 ⟹ PStage2 for every J (`botImage_mem_of_hub_mem`). So UStage2 ∧ JoinPost0 ⟹ ChainCross_2.
  UStage2 ∧ JoinPost (J ≤ F(u,J), weaker than JoinPost0) ⟹ J ∈ R_3 (`mem_three_of_hubPost_stage`).
- Placement: between the refuted "u flat" (§34.3z³⁷⁷) and PStage2. UStage2 ⟸ PB_u: F(⊥, b u) = ⊥
  (`mem_two_of_b_flat`).
- Testability: finitely refutable. World: HU_1 ∧ cycle (models as for the lead). Mutant: UStage1 ("u flat"), refuted by
  the #18 bank models (u = 38, F(⊥,38) = 6).
- Anatomy: u not flat, b(u) not flat, u below no a(flat). Room: #18 (u non-flat occurs there under HU_1).
- Mode: ladder audit (repair of JFlat at J = ⊤). Limit: needs JoinPost, which is open (2 enc with power, §34.3z⁴⁰²).
- Decisive open step: the column-u chain ⊥, u, F(u,⊤)… has a flat lfp, or u ≤ a(y) for a flat y.

### P3. JoinPost0 needs HT only at the cycle's trace atoms (JoinPost0_tr)

- Candidate (conjectural). Under HU_0, if HT holds at every atom t lying below some row of S, at every high column
  B ≥ t, then J ≤ F(p,J).
- Payoff: it localizes the world input of JoinPost0. With PStage2 it gives ChainCross_2 under the weaker world. It also
  tells a proof which pins to exclude: only pins over the cycle's own atoms.
- Placement: HU_1 ⟹ (HU_0 ∧ trace HT); JoinPost0_tr ⟹ JoinPost0 under HU_1. Calibrated mutant: **JoinPost0_p** (HT
  only at atoms ≤ p), REFUTED by exact run R4 on #18 (`brief403/cex/b403_joinpost0p_hu0_k2_c7_18.json`: S = [8, 9, 11,
  14], J = 55, p = 23, F(p,J) = 50; the atoms below p, 6 and 7, lie below no row of S; the pins are at atom 1, below
  all four rows). Two weaker ablations are also refuted: "HT at column J only" (R1, gen28,
  `b403_joinpost0j_hu0_k2_gen28.json`) and "HT at columns ≥ J" (bank `s378_edgejoinbridge_hu0_k2_c7_18`,
  `b403_joinpost0abovej_hu0_k2_c7_18.json`).
- Bank replay: in all 34 stored HU_0 cycle sets where JoinPost0 fails there is a pin at a trace atom (samples only). That
  includes the R1 and R4 models. No exact run: the budget was spent (see Pushes owed).
- Testability: finitely refutable. World: HU_0 ∧ trace HT ∧ cycle. Mode: set-aside reversal (TraceFullU's "HT only at
  trace atoms", §34.3z³⁸³, applied to JoinPost0 instead of FullU). Limit: it does not prove JoinPost0, only names the
  world input.
- Decisive open step: why a pin over a trace atom t is needed to stop the column-J chain from crossing at step 2.

### P4 (diagnostic). JFlat≠⊤: HU_1 ∧ S ∧ J ≠ ⊤ ⟹ F(⊥,p) = ⊥

- This asks whether every JFlat failure is the old "u not flat" failure at J = ⊤. **R5: unsat on #18 under HU_1
  (8198 s).** Every JFlat failure there has J = ⊤. Mutant: JFlat itself, refuted by the bank on the same corpus.
  Provisional: one encoding, and the descent-3 room on #18 occurs only at J = ⊤, so J ≠ ⊤ with descent 3 is not
  shown to have room.
- Payoff (proved, `pStage2_of_split`): JFlat≠⊤ and UStage2 at J = ⊤ alone (where p = u) give PStage2. With
  JoinPost0 this gives ChainCross_2 and J ∈ R_3. At J = ⊤, JoinPost0 reads ⊤ ≤ F(u,⊤) (u full), so the J = ⊤ case of
  C1 is exactly "u full ∧ u ∈ R_2 ⟹ ⊤ ∈ R_3". Hence P2 (UStage2) is needed only at J = ⊤.

## Probe scripts

All are under `/home/user/mordor/experiments/amalgamation/brief403/probes/`. Run from a scratch dir under `brief403/runs/`
with
`PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation`.

- **ej403.py** is a copy of direct402/ej402e.py (order encoding over all monotone F on a fixed lattice). Variables:
  P(x,y,u) ⟺ u ≤ F(x,y), Q(x,u) ⟺ u ≤ a(x), stages R(i,w) for i ≤ 3, landings, edges, S-membership, world flags.
  New columns, each with its own J/p pointers, all clauses guarded by the column selector:
  - `PS2` SAT = p ∉ R_2.
  - `U2` SAT = u = F(⊥,⊤) ∉ R_2.
  - `JS3` SAT = J ∉ R_3.
  - `JFn` SAT = J ≠ ⊤ and F(⊥,p) ≠ ⊥.
  - `JA1` SAT = J ≰ a(p).
  - `P0p` SAT = J ≰ F(p,J) with HT at every atom ≤ p at all high B ≥ t (run under HU_0).
  - `P0j` SAT = J ≰ F(p,J) with HT at atoms ≤ J at column J only (run under HU_0; mutant).
  - `CC` SAT = some point of the column-J chain (one-hot pointers X(i,x), i ≤ H+1; step clauses force X(i+1) = F(X(i),J)
    as the exact maximum of the u ≤ F(x,J) set) is ∉ R_2 and not ≥ J. SAT refutes ChainCross_2.
  - `CC1` is the same with R_1 (mutant).

  Each SAT model is replayed by brute force (stages, F, chain) before it is printed. The quantifier and SAT meaning are
  printed in the output. Usage: `python3 ej403.py 2 COLS closure 7 14 10 20 only 18 variants H1=HU1` (or `file
  LAT.json`). `FIX=model.json` pins F to a stored model (bank replay).
- **bf403.py**: an independent brute-force library (stages, landings, edges, minimal cycle sets, HU_j, pins).
  **chk403.py** is a second checker with no shared code. It prints JFlat, JoinPost0, PS2, U2, JS2, JS3, JA_p, HT below p,
  the column-J chain, ChainCross2 and ChainCross1 for a cex JSON. Every file in `brief403/cex/` was checked by both.
- **scan403.py, scan403b.py, scan403c.py, scan403d.py, anat403.py**: SAMPLES ONLY. Replays over the stored models
  (bank, verdict401, brief401 runs). They suggest; they are not evidence.

### Report lines

The five exact runs (R1–R5) and the bank replays follow.

```
JFlat(2) | bank replay on closure 7 14 10 20 #18 (exact on each stored F) | ∀ HU_1 cycle set: F(⊥,p) = ⊥
  HU_1: 17 stored HU_1 models on #18 | 4 failures (s377_limitwitness, s382_hubbridge, s383_bandbridge, s384_resflat)
  -> refuted (cex/b403_jflat_hu1_k2_c7_18_{lw,hb}.json, checked by bf403 and chk403)

ChainCross_1 (mutant of the lead) | bank replay #18 (ej403 FIX on s377_limitwitness) | SAT = chain point ∉ R_1, ≱ J
  HU_1: 1 model | CC1 SAT -> refuted (same models as JFlat)

R1  PS2, U2, JS3, JFn, JA1 | lat_gen28 (exact, all F) | SAT = conclusion fails for some cycle set
  HU_1: hypothesis models (bank: 9 on this lattice) | 0 failures each (unsat, 80 s) | HU_0 siblings SAT for all five
        (mutant = dropped world hypothesis, not calibrated); calibrated mutants ("p flat", "u flat", JFlat) also hold
        here -> SILENT: gen28 has no HU_1 model with row-⊥ descent 3
R1  P0p | lat_gen28 (exact) | SAT = JoinPost0 fails under HU_0 + HT at atoms ≤ p
  HU_0: models (N/HU_0 variants SAT) | 0 failures (unsat) | mutant P0j SAT (cex/b403_joinpost0j_hu0_k2_gen28.json)
        -> holds with power on gen28 (then refuted on #18 by R4)
R1  ChainCross_2 HU_0 sibling | lat_gen28 (exact, via JS3 under HU_0) | -> fails (cex/b403_chaincross_hu0_k2_gen28.json)

R2  ChainCross_2 (LEAD) | closure 7 14 10 20 #18 (exact) | SAT = some chain point ∉ R_2 and ≱ J
  room reached: row-⊥ descent from J = 3 (bank models with p ∉ R_1), height 7, width 18, chain crossing index 2 | anatomy
  needs: descent 3 (branch a) or crossing index ≥ 3 (branch b)
  HU_1: 17 stored models | 0 failures (unsat, 9187 s) | mutant CC1 fails on the same corpus (bank FIX replay of
        s377_limitwitness: CC1 SAT, CC unsat) -> holds with power on branch (a): PROVISIONAL (one encoding; branch (b)
        has no room on any named corpus)

R3  UStage2 | closure 7 14 10 20 #18 (exact) | SAT = u ∉ R_2
  HU_1: 17 stored models | 0 failures (unsat, 15268 s) | mutant UStage1 ("u flat") fails on the same corpus (bank, 4
        models with F(⊥,u) = 6) -> holds with power: PROVISIONAL (one encoding). Since UStage2 ⟹ PStage2, PStage2 also
        holds on #18 under HU_1

R4  JoinPost0_p | closure 7 14 10 20 #18 (exact) | SAT = J ≰ F(p,J) under HU_0 + HT at atoms ≤ p
  HU_0: models | 1 failure found (SAT, 90 s) -> refuted (cex/b403_joinpost0p_hu0_k2_c7_18.json)

R5  JFlat≠⊤ | closure 7 14 10 20 #18 (exact) | SAT = J ≠ ⊤ and F(⊥,p) ≠ ⊥
  HU_1: 17 stored models | 0 failures (unsat, 8198 s) | mutant JFlat fails (bank, 4 models, all with J = ⊤)
        -> holds with power: PROVISIONAL (one encoding). Every JFlat failure on #18 has J = ⊤
```

Abstract search (does not count toward the budget). brief401/probes/abs401.py `hyp` mode with groups mono1, land, min1,
u, hu0, htup encodes the 6-cycle triangle (three atoms, six rows) under HU_1 (hu0 + htup), with true landings. N = 22,
HMAX = 7 is UNSAT (65 s) and N = 25 is UNSAT (1757 s): there is no HU_1 triangle model with ≤ 25 elements of height
≤ 7. N = 27 is SAT (4010 s, height 6, J = ⊤). So the smallest HU_1 triangle has 26 or 27 elements (26 was not run).
The 27-element model, extended to all of L by joins over X and checked by chk403 and bf403
(`brief403/runs/abs/abs_hyp_N27_model.json`), satisfies every statement here, ChainCross_1 and JFlat included. Its
column-J chain is 0, 11, ⊤ with 11 flat, so it has no room.

## Pushes owed

- Lead (ChainCross_2): a second encoding on #18 (worker's own, written from the statement). Then push one step in
  every dimension. Height: a corpus of height 8 (none is named in this brief). Width: closure 7 18 10 20 #14 (68 elements,
  4 HU_1 models on file). Chain length: a corpus whose HU_1 models cross J at step ≥ 3. None is known; the HU_0 room is
  gl_U8_R4_s3 (crossing at step 5), so a relaxed run there (HU_0 + trace HT) is the next best. Also gl_U8_R2_s1, the only stored HU_1 model where
  F(p,J) ≠ J (`m_je1_hu1_U8R2`: J = 48 < F(p,J) = 51), where JoinPost0 is owed (§34.3z⁴⁰²).
- UStage2: second encoding; #14; gl_U8_R2_s1.
- JoinPost0_tr: its first exact run (#18 under HU_0 + trace HT, with JoinPost0_p as the calibrated mutant, which R4
  refutes on the same corpus).
- JFlat≠⊤: second encoding; #14.

## Already failed (do not repeat)

- JFlat(2), and with it the rung JoinPost0 ∧ JFlat (bank, #18). At J = ⊤ it is §34.3z³⁷⁷'s "u flat".
- ChainCross_1 / "chain points outside R_1 lie above J" (same models).
- JoinPost0 with HT only at column J (R1, gen28), only at columns ≥ J (bank s378, s380), only at atoms ≤ p (R4, #18).
- Everything refuted on the generic triangle in §34.3z⁴⁰¹: TopBandK/W, StageC1⁺, FullU, ResLine, the JoinTop/region/
  triangle chain, EJB/UJB, the pin family. Also LineRoute(2) (s401_lineroute_hu1to2_k2_gen28), and the HT-free and HU_0
  forms of EdgeJoinStage_2.
- Bridge, hub and named-place statements on #18 (§34.3z³⁷⁵–³⁸⁴): LimitWitness, HubBridge, BandBridge, ResFlat, "u flat",
  CycleBridgeK. Their models are the JFlat models: the room dimension that killed them, row-⊥ descent 3 from J, is the
  one that kills JFlat.
- Per-edge hinge arguments (an atom t ≤ c ⊓ e ⊓ p with J F_t-prefixed gives e ≤ F(t,J) ⊔ t). They fail on change edges
  (s384_resflat: 4 of 7 change edges). Every per-edge or per-line strengthening of EJB was refuted (§34.3z³⁸⁰).

## Hard constraints

- Sharpness boundary: every lead statement needs HU_1. The HU_0 siblings of JS3, PS2, U2, JA1, JFn and ChainCross_2 fail
  on gen28 (R1). HT only at column J, only at columns ≥ J, or only at atoms ≤ p does not give JoinPost0.
- A proof of JoinPost0 or of the crossing step must use the cycle set as a whole. Line closedness
  (`land_capture_row`) forbids crossing from any point below a row of S, and no single line is post-fixed in row p
  (frontier, samples).
- Design rule (§34.3z³⁸⁵ onward): R_k non-tightness enters only through ExitUpExists. The lead uses the world only through
  R_3 tightness (inside `c1World_of_edgeJoinStage`).
- Samples are never evidence. Exact runs only. Keep the exactly-one selectors and the §34.3z³⁷⁶ trap in mind: ej403's
  new columns use per-column pointers because the inherited JP/JP0/JF pointers are global.

## Formalization order

1. Done in brief403/JoinStage3.lean (all compiled, standard axioms): `mem_three_of_joinPost_stage`,
   `mem_three_of_le_joinPost_stage`, `mem_three_of_hubPost_stage`, `botImage_mem_of_hub_mem`, `mem_two_of_b_flat`,
   `pStage2_of_split`, `colChain_stab`, `iterate_bot_le_lfp`, `colChain_eq_b`, `mem_succ_of_chainCross`,
   `chainCross_of_joinPost_stage`, `c1World_of_joinStage3`.
2. Next: state ChainCross_2 and CrossStep as `def`s in the repository style. Prove `chainCross_of_crossStep` (induction
   on i, using monotonicity of the chain), then `c1World_of_chainCross` by composition.
3. Then the HU_1 normal form as a Lean lemma: HU_1 ⟺ HU_0 ∧ ∀ high B, ¬(F(⊥,B) atom ∧ F(F(⊥,B),B) ≤ F(⊥,B)), from
   `pin_eq_botImage`.
4. Only then the open steps (CrossStep, UStage2). No sorry, no new axioms.

## Expected report

One verdict per programme, from: proves / conditional lemma / normal form / new conjecture (pushed) / provisional /
collapses onto X / restatement / refuted / untestable here / vacuous here. Each verdict comes with its ladder update.
- Lead ChainCross_2: `conditional lemma` (payoff proved: `mem_succ_of_chainCross`) and `provisional` (#18 exact unsat in
  one encoding, calibrated mutant CC1 fails there; the HU_0 sibling fails on gen28; branch (b) has no room).
- P2 UStage2: `conditional lemma` (`mem_three_of_hubPost_stage`, `botImage_mem_of_hub_mem`) and `provisional` (R3 unsat on
  #18, mutant "u flat" refuted there; on gen28 silent for room).
- P3 JoinPost0_tr: survives bank replay, no exact run. Its mutant JoinPost0_p is `refuted` (R4).
- P4 JFlat≠⊤: `provisional` (R5 unsat on #18, mutant JFlat refuted there). It is also a `conditional lemma` toward
  PStage2 (`pStage2_of_split`).
- Ladder audit: `normal form` (JoinStage₃ suffices, and JFlat can be replaced by PStage2); JFlat `refuted`.

## Frontier corrections

1. **JFlat(2) is refuted** by four banked HU_1 models on closure 7 14 10 20 #18: `s377_limitwitness_k2_c7_18`,
   `s382_hubbridge_hu1_k2_c7_18`, `s383_bandbridge_hu1_k2_c7_18`, `s384_resflat_hu1_k2_c7_18`. In each, S = [8, 9, 16,
   17, 18, 20, 21], J = ⊤ = 62, p = u = 38, F(⊥,38) = 6, and HU_0, HU_1 and JoinPost0 all hold. Copies are in
   brief403/cex/, checked by two independent scripts. §34.3z⁴⁰²'s "JFlat 2 enc on gen28, gl_U8_R4_s3" was silent: those
   corpora have no HU_1 model with row-⊥ descent 3. The stopped JF run on #18 (2.6 h) would have been SAT.
2. "In every stored HU_1 model p has height 3 and is flat" is false. In the four models above p is not flat.
3. JFlat at J = ⊤ is "u flat", refuted in §34.3z³⁷⁷. Ladder line 512 should cite that.
4. §34.3z⁴⁰²'s verdict text "JFlat(2), JoinStage₂(2) `new conjecture` (one encoding, gen28 and gl_U8_R4_s3 two
   encodings each)" contradicts itself on the number of encodings. Also, by the evidence rule it was never a pushed
   `new conjecture` (no room in the descent dimension).
5. JoinStage₂ is not needed for C1. `c1World_of_edgeJoinStage` takes R_3. Ladder lines 505–513 should add JoinStage₃,
   ChainCross_2 and PStage2 as proved placements (brief403/JoinStage3.lean).
6. The room vector should list the **column-J chain crossing index** (2 in JoinPost0) and the **row-⊥ descent length from
   J** (2 in JFlat) as dimensions. The corpora reach crossing index 2 under HU_1 (5 under HU_0, gl_U8_R4_s3) and descent
   3 under HU_1 (#18 only).
7. The vacuity/room map should say that gen28 and gl_U8_R4_s3 have no HU_1 cycle model with p non-flat (R1 exact for gen28),
   so PStage2, UStage2 and JFlat are silent there.
8. Three ablations of JoinPost0 are refuted (banked in brief403/cex/): HT at column J only (gen28), HT at columns ≥ J
   (s378, #18), and HT at atoms ≤ p (R4, #18).
9. Bank files named `*_gen28` lie on two different 28-element lattices. `s401_dualab_hu1_k2_gen28` (and verdict401's
   `m_thj_gen28`) is not on direct402/lat_gen28.json, unlike `s401_topbandk_k2_gen28`. The corpus notes should say which.
10. NEXT §8 says JoinPost0 and JFlat are "statements about one high column J and row ⊥'s two-step descent". Both are
    fixed-length statements. Their lengths are the room dimensions of item 6, and the frontier's failure signature (§4)
    should add "a fixed step count along a process from a named point". LimitWitness, HubBridge, BandBridge and JFlat
    all fell to the same model family on #18 for this reason.
