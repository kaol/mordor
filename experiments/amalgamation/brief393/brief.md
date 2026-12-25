# Brief run 55 (brief393): PlaneCap — cap F(t, Q_t) inside the plane of the edge atoms

## 1. Repository and pin

- **Repository.** `/home/user/mordor` (kaol/mordor), pinned at commit `e48a9b0` ("§34.3z³⁹² direct round: OneHead
  needs only hinge outputs at Q_t; RunJoinEq"). Nothing else was checked out, and no tracked file was edited.
- **Files written.** Everything this brief wrote is under `experiments/amalgamation/brief393/`:
  - `brief.md`;
  - `PlaneCap393.lean`;
  - `probes/` (`lat393.py`, `vrf395.py`, `anat393.py`, `anat393b.py`, `bank393.py`, `ej403.py`, `cc406.py`);
  - `runs/` (`r1`, `r2e`, `r3`, `r4`, `r5` exact runs; `fix/` fixed-model runs; `small/` smoke tests; the replay and
    verifier outputs; `lean_PlaneCap393.txt`);
  - `cex/` (three refuting models).
- **Inputs read.**
  - `docs/frontier.md` (all of it);
  - `docs/rounds/26-v3.7.md` §34.3z³⁹⁰–³⁹²;
  - `experiments/amalgamation/brief390/brief.md`;
  - `lean/Mordor/HingeRegion.lean`, `lean/Mordor/TwoAtom.lean`, and `land_capture_row` (TightPoly.lean);
  - the direct391 testers `ej399.py`, `cc403.py`, `cc404.py`, `vrf394.py`, and `direct391/runs.txt`.

## 2. Mission

Close the change-free atom triangle by a height cap rather than by J = ⊤ directly. Show that on a chordless triangle
with region HT at its carried edges, some edge atom t (lead: PlaneCapE), or every edge atom with Q_t ≠ ⊤ (programme B:
PlaneCapQ), has F(t, Q_t) ⊔ t inside the plane Π = t₁ ⊔ t₂ ⊔ t₃. The payoff is proved in Lean
(`triangle6_head_false`, `triangle6_jointPrefixTop`).

## 3. Frontier

### Definitions (k = 2, as in the log)

**Lattice and lines**

- L is a complete lattice with `NoChain α (H+1)`; h = `height H`; F is monotone in both arguments.
- λ_q is the first point of height ≤ 3 on (F q)^i ⊤. A row is a height-2 q with q < λ_q.
- There is an edge c → e iff e ≠ c, e ≤ λ_c and λ_e ≠ λ_c. Then λ_c = c ⊔ e (heights).
- S is a set of rows, each with an S-successor. J = ⋁_{q∈S} λ_q. u = F(⊥, ⊤).

**Edges of S**

- A trace-meet edge (c, e, t) has an atom t ≤ c ⊓ e ⊓ u. A change edge has c ⊓ e ⊓ u = ⊥.
- The **edge atoms** are the atoms of the trace-meet edges of S. In the testers this is the exact edge atom variable
  EAX; this avoids the §34.3z³⁹² trap.
- (c, e, t) is **carried** if some S-edge p → c has t ≤ p; otherwise it is a **run head**.
- **Region HT** at (c, e, t): there is no pin F(t, B) ≤ t at high B (h B ≥ 4) with λ_c ≤ B ≤ hingeTop t λ_c λ_e
  (`hingeTop`, HingeRegion.lean).
- The **hinge output** at T is e ≤ F(t, T) ⊔ t.

**Derived points**

- J_t = ⋁ {λ_q : q ∈ S, t ≤ q}.
- Q_t = ⋀ {T ≥ J_t : F(t, T) ≤ T}.
- D_t = F(t, Q_t) ⊔ t.
- Π = ⋁ edge atoms.
- T_joint = the least T ≥ J that is F_t-prefixed for every trace atom.
- Q_t ≤ T_joint, because J_t ≤ J.

**Shapes**

- **cap(t)**: D_t ⊔ Π ≤ y for some y with h y ≤ 3. This is the payoff form; on every model it means D_t ≤ Π and
  h Π = 3.
- **min1**: every S-row has exactly one S-successor and at least one S-predecessor. A minimal successor-closed S is a
  chordless cycle, and a chordless cycle is min1.
- **6-cycle triangle**: j₃₁ → a → j₁₂ → b → j₂₃ → c → j₃₁. The junction j_{xy} = t_x ⊔ t_y (`junction_eq_sup`), so
  every junction is ≤ Π.
- **Closure at rows**: for s ≤ r, A ≤ F(s, A) ⊔ λ_r implies A ≤ λ_r (`land_capture_row`, TightPoly.lean).

### Established results used

- `hingeK_U` (HingeRegion.lean). Region HT on the hinge region plus the two line closures gives e ≤ F(t, T) ⊔ t at
  every F_t-prefixed T ≥ λ_c, λ_e. This includes Q_t when t ≤ c, e.
- `hubPrefixTop_of_jointPrefixTop` (HingeRegion.lean). JointPrefixTop for atoms below u gives HubPrefixTop
  (T_u = ⊤), which is RHP's conclusion. `hubPrefixTop_of_joinTop` (TraceClose.lean).
- `junction_eq_sup`, `noCycleK_twoAtom_region(_land)`, `runCover_region`, `certCover_region` (TwoAtom.lean).
  `noCycleK_cover_region` (HingeRegion.lean). `eq_of_le_of_height_ge` (LateParent.lean). `height_strictMono`
  (GapPotential.lean).
- **New, proved here** (`brief393/PlaneCap393.lean`; `#print axioms` gives propext, Classical.choice and Quot.sound, or
  fewer):
  - `two_rows_line_eq`;
  - `interior_row_not_le_plane`;
  - `planeCap_head_false`;
  - `planeCap_head_false_land`;
  - `triangle6_head_false`;
  - `jointPrefixTop_of_Q_top`;
  - `triangle6_jointPrefixTop`.

### Exact open targets

1. **TriangleRegion(2)** (frontier NC3). No world clause; S successor-closed, change-free, ≤ 3 edge atoms; region HT
   at every trace-meet edge ⟹ J = ⊤.
   - It is hereditary, so it reduces to chordless cycles (min1).
   - The two-atom case is proved. Open: three atoms.
   - The rung read is weaker: RHP (T_u = ⊤), which follows from JointPrefixTop (T_joint = ⊤).
2. **PlaneCapE(2)** (lead). TriangleRegion's world restricted to min1 S, with J ≠ ⊤ and region HT at every carried
   trace-meet edge ⟹ cap(t) for **some** edge atom t.
3. **PlaneCapQ(2)** (programme B). The same world ⟹ cap(t) for **every** edge atom t with Q_t ≠ ⊤.
4. **OutputQJ_min(2)** (programme C). Outputs at Q_t at carried edges and ≥ 1 head, J_t = J ≠ ⊤ for every edge atom,
   S min1 ⟹ False.

## 4. Ladder audit (placements re-derived from the cited lemmas)

- **TriangleRegion(2) ⟹ RHP on change-free ≤ 3-atom sets.** Correct. Its hypothesis is JTMU's minus HU_0, and J = ⊤
  gives HubPrefixTop by `hubPrefixTop_of_joinTop`.
  - **Finding:** J = ⊤ is more than the chain reads. `jointPrefixTop_of_Q_top` and `hubPrefixTop_of_jointPrefixTop`
    show that T_joint = ⊤ is enough, and that a single edge atom with Q_t = ⊤ already gives it.
  - So the case split "some Q_t = ⊤ / all Q_t ≠ ⊤" is free. Only the second case needs an argument, and PlaneCapQ
    supplies it (`triangle6_jointPrefixTop`).
- **OneHead(2) ⟹ TriangleRegion(2).** Correct: region HT everywhere includes the carried edges and every head.
  - **Finding: OneHead is not hereditary.** Q_t, J_t and the carried/head split depend on S, and a head of a
    sub-cycle can be carried in S.
  - Only OneHead_min (S min1) is needed: TriangleRegion reduces to minimal S.
- **OutputHead(2) ⟹ OneHead(2)**, by `hingeK_U`: region HT at an edge gives its output at every prefixed T above the
  two lines. **OutputQ(2) ⟹ OutputHead(2)**, since Q_t is such a T.
  - The placements are correct, but **both rungs are refuted** (§9), so they are pointless as targets.
- **RunJoinEq(2).** Not on the implication chain through any lemma.
  - With outputs it does not suffice for non-minimal S (R3).
  - The PlaneCap payoff does not use it.
  - It is still the right description of the world: J_t = J on every carried-region model seen, including R1's.
- **PlaneCap at every edge atom (CF_R, the first form of this brief's lead) is refuted** by R1. Atom 7 has J_7 = J = 66
  but Q_7 = ⊤, D_7 = 55 (height 4); atoms 1 and 6 are capped. So the ∀-atom rung is pointless, and its weakenings
  (some atom; every atom with Q_t ≠ ⊤) are the live forms.
- **AF\*, XF, run-local absorption.**
  - AF* fails on stored carried models (samples).
  - By hand, AF and XF each need ≥ 2 head outputs, which the zero-head carried worlds never give.
  - Run-local absorption is dead (§³⁹²).
  - Pointless.
- **Pointless rungs, summary:**
  - OutputQ and OutputHead (refuted);
  - OneHead for all S (not hereditary);
  - PlaneCap∀ and PlaneCapJ∀ (refuted by R1);
  - AF*, XF;
  - JoinTop (§³⁸⁰).

## 5. Reuse

- HingeRegion.lean:
  - `hingeTop`, `hingeK_gen_U`, `hingeK_U`;
  - `noClosedCycleK_region`, `noCycleK_cover_region`, `hubHinge_region`;
  - `jointPrefixTop_of_joinTop`, `hubPrefixTop_of_jointPrefixTop`;
  - `edge_le_hubImage_region`, `fullU_of_certified_region`.
- TraceClose.lean: `hubPrefixTop_of_joinTop`.
- TwoAtom.lean: `junction_eq_sup`, `per_mul`, `per_mod`, `noCycleK_twoAtom_region`, `noCycleK_twoAtom_region_land`,
  `runCover_region`, `certCover_region`.
- TightPoly.lean: `land_capture_row`.
- LateParent.lean: `eq_of_le_of_height_ge`. GapPotential.lean: `height_strictMono`.
- brief393/PlaneCap393.lean (new): the seven lemmas listed in §3.

## 6. Lead programme: PlaneCapE(2)

**What the refuted routes share.** Every route refuted since §³⁸⁹ tries to force the global conclusion J = ⊤ from
local per-edge or per-run data. This covers:
- run-position localizations of HT;
- outputs at Q_t or at all prefixed T (OutputQ/OutputHead, refuted here);
- run-local absorption;
- outputs plus RunJoinEq (OutputQJ, refuted here for non-minimal S).

**Inversion.** Aim at a height **cap**, not at ⊤. Consume region HT at the carried edges (world-level data about F at
high B) and output "F(t, Q_t) ⊔ t stays inside the 3-dimensional plane Π spanned by all three atoms". Π is a
cross-run object. The contradiction then needs only heights: the head output a ≤ D_t ≤ Π puts an interior row into
Π, and two adjacent lines both become Π. J ≠ ⊤ enters only as the hypothesis keeping Q_t below ⊤. It is needed: the
J = ⊤ mutant s377_dualab_bcn fails the cap at every atom.

**Candidate lemma (fully quantified).** k = 2. Assume:
- L a complete lattice with NoChain (H + 1), and F monotone;
- S a min1 set of rows with no change edge and at most 3 edge atoms;
- J ≠ ⊤;
- region HT at every carried trace-meet edge of S.

Then there is an edge atom t and a y with h y ≤ 3 and F(t, Q_t) ⊔ t ⊔ Π ≤ y.

**Status.** On #14 it holds with power in the order encoding: R2e (ej403 NCPE) is unsat in 1690 s; the hypothesis
has ≥ 2 models; the J ≠ ⊤-dropped mutant NCPEt is SAT on fixed s377_dualab_bcn. It stays Unverified (one encoding)
until the one-hot run.

**Conditional payoff (proved: `triangle6_head_false`, PlaneCap393.lean).** On the 6-cycle triangle, region HT at
every edge includes the carried edges, so PlaneCapE gives a capped atom t_i. Every run has length 2.
`triangle6_head_false`, applied to run i, uses:
- region HT at the head of run i, read by `hingeK_U`, with closures by `land_capture_row`;
- Q = Q_{t_i} as the `sInf` of the F_{t_i}-prefixed bounds of the lines of the S-rows above t_i;
- `junction_eq_sup` for j ≤ Π;
- `interior_row_not_le_plane`.

It gives False, so TriangleRegion(2) holds on the 6-cycle triangle (J = ⊤ unless the configuration is absent).

What remains is bookkeeping:
- naming run i's rows from S (cyclic relabelling);
- the general minimal triangle needs a capped atom whose run has length ≥ 2. By hand, at most one run has length 1:
  two such runs are consecutive and make adjacent lines equal Π.

**Placement.** PlaneCapE ⟹ TriangleRegion(2) on 6-cycle triangles (proved modulo relabelling). TriangleRegion(2) ⟹
RHP on change-free ≤ 3-atom sets.

**Testability class.** Exact SAT on #14 (closure 7 18 10 20, width 21). Room to fail for 6-cycles:
- the carried-region world on #14 contains min1 6-cycles (b390_rgsh, R1's model);
- the cap can fail at an atom (atom 7 of R1);
- the J = ⊤ mutant fails at all atoms (s377_dualab_bcn).

Width 23 is vacuous for TriangleRegion's world (frontier §6, ej394 NCV3, one encoding). PlaneCap's world there is
untested.

**Hypothesis world.** TriangleRegion's world, min1, J ≠ ⊤, carried-region HT. It is non-vacuous on #14: b390_rgsh and
R1's model both satisfy it (vrf395_b390rgsh.txt, vrf395_r1.txt).

**Relaxation if vacuous.** Drop min1 and quantify over a chordless 6-cycle inside S. Keep J ≠ ⊤.

**Mode.** Lattice argument with a case split on Q_t. On both carried-region models:
- every atom with Q_t ≠ ⊤ has Q_t = J_t = J and is capped;
- R1: D_1 = 19 and D_6 = 15 are the exit junctions of their runs;
- b390_rgsh: D_t = Π = u.

**Limit.**
- k = 2 and three atoms only: with ≥ 4 atoms Π has height ≥ 4, and HU_0 is needed (s390_ncr*).
- PlaneCapE says nothing about which atom is capped. The 6-cycle payoff does not care; general minimal triangles do.

**Decisive open step: "CarriedCap".** For an edge atom t with Q_t ≠ ⊤, region HT at the carried edges over t gives
F(t, Q_t) ≤ Π. Sub-steps:
- (a) Q_t = J. This is RunJoinEq's J_t = J plus "J is F_t-prefixed when Q_t ≠ ⊤"; it holds on both models.
- (b) F(t, J) ≤ Π. Route: `hingeK_gen_U` at T = J on each carried edge over t gives ψ with t < ψ ≤ e and
  ψ ≤ F(t, J) ⊔ t. Then cap F(t, J) by the closure at the interior row (`land_capture_row`).

CarriedCap is exactly PlaneCapQ (programme B). It implies PlaneCapE once some Q_t ≠ ⊤. If all Q_t = ⊤, then
T_joint = ⊤, which is the rung read anyway (`jointPrefixTop_of_Q_top`).

## 7. Other programmes

**B. PlaneCapQ(2): cap at every edge atom with Q_t ≠ ⊤** (the per-atom form a proof would produce).
- **Payoff (proved, `triangle6_jointPrefixTop`).** On the 6-cycle triangle with region HT at the head of run 1,
  PlaneCapQ at t₁ gives JointPrefixTop for S: either Q_{t₁} = ⊤ (`jointPrefixTop_of_Q_top`), or the cap holds and
  `triangle6_head_false` applies. With the trace atoms below u, `hubPrefixTop_of_jointPrefixTop` then gives T_u = ⊤,
  RHP's conclusion. This is the rung the chain reads, so this payoff is enough for the ladder even though it is weaker
  than J = ⊤.
- **Calibration (FIX, samples, not evidence):**
  - NCPQ unsat on fixed R1 model and on fixed b390_rgsh;
  - NCPQt (J ≠ ⊤ dropped) SAT on fixed s377_dualab_bcn, where Q_t = 64, 65, 66 ≠ ⊤ and D_t = 32, 44, 38 are lines.
- No exact run was left in the budget. First thing to run next round, in two encodings on #14 (ej403 NCPQ is
  written; cc406 needs the `qnt` clause [-FA(t), -QT(t, ⊤)]).

**C. OutputQJ_min(2)** (the frontier's §8 target, output level, restricted to minimal S).
- Payoff: OneHead_min via `hingeK_U`, hence TriangleRegion(2) via heredity.
- Without min1 it is refuted (R3, `cex/b393_outputqj_none_k2_c722_18.json`).
- With min1: R5 unsat at width 23 (1715 s), but its hypothesis-model count is not established. NCQ0Jm (the hypothesis
  without the head) is unsat on all three stored width-23 models (FIX), and there was no budget for an exact NCQ0Jm
  run. Verdict: **silent** (possibly vacuous here).
- Weaker than PlaneCap: it consumes outputs only, and R1's model is also a counterexample to the output-level cap
  PlaneCapJ∀ (vrf395_r1.txt).

## 8. Probe scripts

All testers are copies with added columns:
- `probes/ej403.py` = direct391/ej399.py, order encoding P(x, y, u) ⟺ u ≤ F(x, y);
- `probes/cc406.py` = direct391/cc404.py, one-hot.

Each invocation takes one alias. New clauses:
- **EAX(t)**: the exact edge atom; t is an edge atom iff some S-edge c → e has t ≤ c, e and t ≤ u.
- **PI(x)**: the exact one-hot join of the EAX atoms.
- **PT/QT(t, T)**: Q_t, the existing §³⁹² least-bound encoding over the S-rows above t.
- **cf3**: some EAX atom t fails cap(t).
- **cfall**: every EAX atom fails cap.
- **qnt**: the failing atom has Q_t ≠ ⊤.
- **jeq**: J_t = J for every EAX atom.
- **min1**.
- **noJ**: drops J ≠ ⊤.
- **nohead**: drops the head clause.
- Retired: **cf** (D_t ≰ Π) and **cfm** (D_t below no height-≤ 2 point; a false-mutant calibration).

Every SAT model is replayed in the tester (each flag asserted) and again by `probes/vrf395.py`. vrf395.py is
independent: it is written from §3 on `probes/lat393.py`, which recomputes order, meets, joins, heights, λ, edges, Q_t
and pins from the raw sets and F.

| alias | enc | base | flags | SAT means |
|---|---|---|---|---|
| NCPR / PCR | order / one-hot | NCH0 / OH1-no-head (carried region HT only) | min1, cf3 | PlaneCap∀ fails |
| NCPRh / PCRh | both | same | min1 | the hypothesis has a model |
| NCPRt / PCRt | both | same | min1, cf3, noJ | J ≠ ⊤ dropped (mutant) |
| NCPE / NCPEt | order | NCH0 | min1, cf3, cfall (+ noJ) | PlaneCapE fails / mutant |
| NCPQ / NCPQt | order | NCH0 | min1, cf3, qnt (+ noJ) | PlaneCapQ fails / mutant |
| NCQ / NCQ0 | order | NCO3 | – / nohead | OutputQ fails / its no-head hypothesis |
| NCQJ / NCQ0J / NCQJm / NCQ0Jm | order | NCO3 | jeq; jeq + nohead; jeq + min1; jeq + min1 + nohead | OutputQJ fails / hyp / OutputQJ_min fails / hyp |

Corpora:
- #14 = `closure 7 18 10 20 only 14` (n = 68, width 21);
- #18 = `closure 7 22 11 20 only 18` (n = 69, width 23).

Room to fail:
- width ≥ 21: both corpora;
- cycle length 6: present in the carried-region world on #14 (b390_rgsh, R1) and in the outputs world on #18 (s388
  sub-cycle, R3).

**Exact runs (budget 5, all completed in the order encoding):**

| run | candidate | corpus | result |
|---|---|---|---|
| R1 | PlaneCap∀ (NCPR) | #14 | SAT 1752 s: refutes PlaneCap∀ |
| R2e (lead) | PlaneCapE (NCPE) | #14 | unsat 1690 s: holds with power, one encoding |
| R3 | OutputQJ (NCQJ) | #18 w23 | SAT 678 s: refutes OutputQJ |
| R4 | OutputQJ's no-head hypothesis (NCQ0J) | #18 w23 | SAT 858 s: R3's hypothesis is non-vacuous |
| R5 | OutputQJ_min (NCQJm) | #18 w23 | unsat 1715 s, silent (see C) |

**Budget disclosure.** Three launches were killed unfinished, and none of their output is used:
- R1 and the one-hot R2 were first launched with the retired `cf` flag and killed after about 15 min, when `cf3`
  replaced it;
- the relaunched one-hot R2 (cc406 PCR, PlaneCap∀) was killed after about 31 min, once R1 had refuted the same
  statement. Its second encoding was instead confirmed on the R1 model by FIX: cc406 PCR is SAT on the fixed R1 model
  (`runs/fix/fix_cc406_PCR_r1model.txt`).

The lead therefore has one encoding (R2e), not two.

**Report lines.**

```
PlaneCapE(2) | #14 closure 7 18 10 20 (exact) | ∃ S min1, change-free, ≤3 edge atoms, J≠⊤, region HT at carried edges, ∀ edge atoms t: ¬cap(t); SAT = PlaneCapE fails
  order (ej403 NCPE, R2e): hypothesis models ≥ 2 (b390_rgsh, R1 model; NCPRh/PCRh FIX SAT) | candidate failures 0 (unsat 1690 s) | mutant (J≠⊤ dropped, NCPEt) SAT on fixed s377_dualab_bcn -> holds with power (one encoding: Unverified)
  FIX calibration: NCPE unsat on fixed R1 model (atoms 1, 6 capped)
PlaneCap∀(2) (CF_R) | #14 (exact) | as above but ∃ edge atom t: ¬cap(t); SAT = it fails
  order (ej403 NCPR, R1): hypothesis models ≥ 1 (b390_rgsh) | candidate failures: SAT 1752 s (S = [14,15,16,19,22,24], atom 7: Q_7 = ⊤, D_7 = 55) | mutant NCPRt SAT on fixed s377 -> refuted
  one-hot (cc406 PCR): FIX on the R1 model SAT (second encoding agrees); PCR unsat on fixed b390_rgsh; PCRt SAT on fixed s377
PlaneCapQ(2) | #14 (FIX only = samples) | as PlaneCap∀ with the failing atom's Q_t ≠ ⊤
  order (ej403 NCPQ): unsat on fixed R1 and b390_rgsh | mutant NCPQt SAT on fixed s377 -> untested here (no exact run)
OutputQ(2) | #18 w23 (banked exact model, re-checked) | ∃ S change-free ≤3 atoms, J≠⊤, outputs at Q_t at carried edges and ≥1 head; SAT = OutputQ fails
  order (ej403 NCQ, FIX s388): 1 failure (s388 sub-triangle) | mutant (no head, NCQ0) SAT -> refuted
  one-hot (cc404 OHQ FIX s388) SAT; cc403 OHO (OutputHead) FIX s388 SAT; lat393/vrf395 and worker vrf394 agree -> refuted
OutputQJ(2) | #18 w23 (exact) | OutputQ + J_t = J for every edge atom
  order (NCQJ, R3): hypothesis models ≥ 1 (R4 NCQ0J SAT) | candidate failures: SAT (10-row non-min S) | mutant = R4 (no head) SAT -> refuted
OutputQJ_min(2) | #18 w23 (exact) | OutputQJ with S min1
  order (NCQJm, R5): hypothesis models: not established (NCQ0Jm FIX unsat on R3, R4, s388 models) | candidate failures 0 | mutant (min1 dropped) = R3 SAT -> silent
```

## 9. Already failed (do not re-try)

- **OutputQ(2) and OutputHead(2).** Refuted at width 23 by the chordless 6-cycle S = [8,12,16,18,19,20] inside banked
  `s388_hingeglue_hu0_k2_c722_18` (also inside `s381_targetpin_*`). Data:
  - closure 7 22 11 20 #18; J = 67 ≠ ⊤ = 68; edge atoms 3, 4, 6; u = Π = 38;
  - all carried outputs hold at Q_t and at every prefixed T;
  - heads (19,18,6) and (20,16,4) have outputs; head (12,8,3) fails;
  - pins at 52 on (12,8,3) and on the carried (8,19,3);
  - J_t = 62, 63, 64; D_t = 19, 33, 37.

  Checked by lat393/vrf395, the worker's vrf394, cc404 OHQ, cc403 OHO and ej403 NCQ (FIX). Model:
  `cex/b393_outputq_none_k2_c722_18.json`.
- **OutputQJ(2), non-minimal S.** R3; `cex/b393_outputqj_none_k2_c722_18.json`; vrf395.
- **PlaneCap∀(2) and PlaneCapJ∀(2).** R1; `cex/b393_planecap_all_none_k2_c718_14.json`; vrf395 and cc406 FIX. Q_t can
  be ⊤ while J_t = J ≠ ⊤.
- **Cap without J ≠ ⊤.** s377_dualab_bcn: D_t = λ(interior row).
- **AF\*.** Fails on ej395_NCH0 and ej400_NCJ0 (samples).
- **Still dead from the frontier:**
  - zero heads (s390_rgsh);
  - one clean atom (s391_oa1);
  - run-position localizations (§³⁸⁹);
  - HingeGlue (s388_hingeglue);
  - RunGlueHub (s390_rgsh);
  - NCR/HBC with ≥ 4 atoms (s390_ncr*);
  - run-local absorption (§³⁹²).

## 10. Hard constraints

- Never invent file paths, theorem names or results. Never report samples as evidence. Give no time estimates.
- Write only under the round's directory. Do not commit or push. Do not edit tracked files.
- Runs: at most 5 exact large runs, at most 4 at once, nohup, foreground polls ≤ 590 s, no `lake build` beside them,
  no background processes left.
- Lean: `import Mordor`; no `sorry`, no new axioms, no `native_decide` or `bv_decide`; `#print axioms`.
- Traps:
  - §34.3z³⁷⁶: S itself must be successor-closed (min1 here). A column of the form "some row of S" does not put that
    row on a cycle.
  - §34.3z³⁹²: atom variables must be EDGE atoms (EAX).

## 11. Formalization order

1. Done (`PlaneCap393.lean`, compiled with `lake env lean`; `runs/lean_PlaneCap393.txt`):
   - `two_rows_line_eq`;
   - `interior_row_not_le_plane`;
   - `planeCap_head_false`;
   - `planeCap_head_false_land`;
   - `triangle6_head_false`;
   - `jointPrefixTop_of_Q_top`;
   - `triangle6_jointPrefixTop`.
2. Package TriangleRegion(2) and the JointPrefixTop form for the 6-cycle:
   - the cycle is a period-6 `g : ℕ → α` as in `noCycleK_twoAtom_region`;
   - cyclic relabelling picks the capped run;
   - R = the S-rows above the atom.
3. Heredity of TriangleRegion (sub-cycle, region HT per edge, J monotone).
4. CarriedCap / PlaneCapQ, after exact evidence in two encodings.

## 12. Expected report

For each of PlaneCapE, PlaneCapQ, CarriedCap, OutputQJ_min and the 6-cycle packaging, give one verdict from:
**proves / conditional lemma / normal form / new conjecture / collapses onto X / restatement / refuted / untestable
here / vacuous here**. Each verdict comes with:
- report lines in §8's format;
- a second encoding for PlaneCapE (one-hot cc406 with the `cfall` clause [-EAX(t), FA(t)]);
- exact NCPQ in both encodings;
- an exact NCQ0Jm run, to settle R5's power;
- PlaneCapE/Q at cycle lengths 7 and 9 where a corpus has them;
- a replayed model for every SAT.

## 13. Frontier corrections

1. **OutputQ(2) [O] → [R]** and **OutputHead(2) [O] → [R]** at width 23 (`cex/b393_outputq_none_k2_c722_18.json`;
   three independent checkers plus FIX in both testers).
   - The #14 unsat runs only show that #14 has no room for them.
   - "closure 7 22 11 20 #18 is vacuous for TriangleRegion" stays true, but that lattice is **not** vacuous for the
     output rungs.
2. **§8's target is false as stated.** "(i) outputs at Q_t at carried edges and one head, (ii) J_t = J ≠ ⊤, (iii)
   closure, (iv) heights ⟹ contradiction" is refuted for non-minimal S by R3. Hence the commission's "equivalently
   with RunJoinEq" is false.
   - For min1 S, R5 is unsat but silent (power not established).
3. **OutputQ and OneHead are not hereditary in S.** TriangleRegion is. Proofs should target the min1 forms.
4. **The rung read needs only T_joint = ⊤, not J = ⊤.** Q_t = ⊤ for one edge atom already gives it
   (`jointPrefixTop_of_Q_top` with `hubPrefixTop_of_jointPrefixTop`). R1 shows that Q_t = ⊤ with J_t = J ≠ ⊤ happens
   in the carried-region world.
5. **New [P]** in brief393/PlaneCap393.lean, outside the lake build:
   - `two_rows_line_eq`;
   - `interior_row_not_le_plane`;
   - `planeCap_head_false`;
   - `planeCap_head_false_land`;
   - `triangle6_head_false`;
   - `jointPrefixTop_of_Q_top`;
   - `triangle6_jointPrefixTop`.

   TriangleRegion(2) on the 6-cycle triangle is proved conditional on PlaneCapE (up to cyclic relabelling).
   JointPrefixTop for it is proved conditional on PlaneCapQ at one atom.
6. **AF\*** fails on stored carried models (samples).
