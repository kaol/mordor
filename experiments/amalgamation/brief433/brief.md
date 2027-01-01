# Brief run 71 (brief433): where HT at d is consumed — the hinge region of the rows through d

Outside briefer, frontier-only, no seed. Every claim below is checked at source at the pin, or is a probe result with
its run line in `runs/runs.txt`. Samples and stored-model checks are marked as such and are never evidence.

## 1. Repository and pin

- Repository `/home/user/mordor`, commit `f00b80f` ("§34.3z⁴³² direct round: HubInt (the hub's witness in [d, u])
  refuted under HU_1 at 96 and 2⁷"); `git status --short` clean at start and at end. Nothing tracked was edited.
- Written: `experiments/amalgamation/brief433/` only (this file, `HubAtom433.lean`, `probes/`, `runs/`, `cex/`).

## 2. Mission

Stop asking *which witness* carries the hub into R_2, and ask instead *where the one hypothesis that separates the
theorem from its counterexamples (HT at d) is consumed*: localize it, in contradiction mode, to the hinge region of
the σ-rows through d, and take the U-point from the hub edge atoms that the UF proof already certifies.

## 3. Frontier

### 3.1 Definitions (restated; level k = 2)

h = height; λ_q = first element of height ≤ 3 on (F q)^i ⊤; rows: h(q) = 2, q < λ_q; row edge b0 → b1 iff b1 ≠ b0,
b1 ≤ λ_b0, λ_b1 ≠ λ_b0. σ = one simple cycle c_0 → … → c_{n-1} → c_0 of row edges; J_C = ⋁ λ_{c_i}; edge atoms
m_i = c_i ⊓ c_{i+1}. a(x) = gfp F(x,·), b(y) = lfp F(·,y). R_0 = ↓⊥, R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j))
(`Rk`, Orbit.lean). "HT at s": every B ≥ s with h(B) ≥ 4 has F(s,B) ≰ s; HU_j (StageNB.lean line 103) = HT at every
s with h(s) ≤ j. u = F(⊥,⊤) (hub), d = F(⊥,u), U = {y : F(y,⊤) = ⊤}. XE = HT at the edge atoms of σ; XDA = (d an atom ⟹
HT at d). A *pin* of d is a column B, h(B) ≥ 4, B ≥ d, with F(d,B) ≤ d (so XDA says: d an atom ⟹ d has no pin).
"z routes y": z ∈ R_1 and (y ≤ a(z) or F(z,y) ≤ z); y ∈ R_2 ⟺ y ∈ R_1 or some z routes y.

New in this brief:
- **hub edge atoms**: the m_i with m_i ≤ u; **s_u** := ⋁{m_i : m_i ≤ u} (s_u ≤ u); s_C := ⋁ m_i.
- **XDL** (line-local XDA): d an atom ⟹ no pin of d lies above a σ-line λ_c with d ≤ λ_c.
- **XDR** (row-local XDA): d an atom ⟹ no pin of d lies above the line λ_c of a σ-row c with d ≤ c.
  XDA ⟹ XDL ⟹ XDR (fewer columns constrained), and HU_1 ⟹ XDA.

### 3.2 Established results used (checked at source)

- `uf_of_cycle`, `uf_of_cycle_hu` (HubUF.lean): UF, ⊤ ≤ F(u,⊤) on an abstract cycle with ⨆ c_i = ⊤ from HU_0 above the
  lines and HT at the edge atoms above the lines. Read at source: `hxe` is used only in the branch `m ≤ F ⊥ ⊤`
  (hub edges, via `hingeK_U`); the other branch uses `cover_of_hub_miss` and HU_0 only.
- `top_le_of_atoms_le` (HubUF.lean): any s above **all** edge atoms lies in U (edge-atom HT alone).
- `c1World_of_uStage2top` (HubUF.lean): UStage2⊤ (HU_1 ⟹ u ∈ R_2 on every J_C = ⊤ cycle) ⟹ C1 (world) there.
- `c1World_of_cycleGfpStage` (CycleAtom.lean): under HU_1, some s ∈ R_2 with x ⊔ y ≤ a(s) for two distinct height-3
  x, y ⟹ no cycle when R_3 is tight (uses `mem_succ_of_a`, SideEntry.lean).
- `hub_mem_two_of_pin`, `botImage_hub_mem_one` (HubUF.lean); `pin_le_hub`, `pin_eq_botImage`, `hub_meet` (Hub.lean);
  `edgeAtom_mem_one`, `someRow_mem_one` (CycleAtom.lean); `hingeK_U` (HingeRegion.lean: HT at s needed only on columns
  B ≥ L₀ inside the hinge region, lines closed for s); `landing_closed`, `hcl_of_landing` (HingeCover.lean: every row
  t ≤ c gives closure of λ_c under F(t,·)); `le_a`, `a`, `b` (Derived.lean); `hu_of_world` (HUCycle.lean).
- Round log §34.3z⁴²⁸–§34.3z⁴³² (docs/rounds/26-v3.7.md lines 27364–27561) agrees with the commission's account:
  UF proved (§⁴³¹), HubStage_d in 4 encodings at 72, 96, 2⁷ (5 cubes), HubStage_e refuted on cubes (banked
  s431_hubstage_hu0xe_*), HubInt refuted under HU_1 at 96 and 2⁷ (s432_hubint_*).

### 3.3 Exact open targets (J_C = ⊤ branch)

- **UStage2⊤**: HU_1 ∧ σ with J_C = ⊤ ⟹ u ∈ R_2 (closes the branch: `c1World_of_uStage2top`).
- **HubStage_d**: HU_0 ∧ XE ∧ XDA ⟹ u ∈ R_2 (implies UStage2⊤).
- **CGS⊤_e**: HU_0 ∧ XE ⟹ U ∩ R_2 ≠ ∅.
- New (this brief): **HubStage_R** (lead) and **HAS_1** (HU_1 ⟹ s_u ∈ R_2), each closing the branch by proved lemmas.

## 4. Failure signature (recomputed)

The worker reads it as "the certificate cannot be named". I agree with the symptom and locate the cause one step
earlier. Every statement on the J_C = ⊤ branch (TopJoin, TopCore_d, HubOrCore, AU, BU, HubInt, EA/TA/HA/BHA, UR1, and
my own first lead below) fixes **an object to be put into R_2** — ⊤, u, a(z) for a named z, s_C, s_u — and then
searches for its route, while treating XDA as an opaque side hypothesis. But XDA is the only hypothesis that separates
HubStage_d (UNSAT everywhere) from HubStage_e (SAT on four cubes), and no statement on file says where it is used.
So the shared assumption is: **"the proof is organized around the object routed, not around the hypothesis
consumed."**

Inversion used here: (a) contradiction mode on XDA — assume u ∉ R_2 and locate the pin of d that must exist, then
shrink the hypothesis to the columns where such pins live (lead); (b) take the U-point from the part of the cycle the
only existing U-proof consumes (hub edge atoms), not from row ⊥'s descent (programme 2). (b) is still "name an
object"; it was refuted in its HU_0 ∧ XE form, which is itself evidence for the recomputed signature.

## 5. Ladder audit (J_C = ⊤ branch)

Re-derived from the cited lemmas:

1. **UF needs HT only at the hub edge atoms.** Proved: `uf_of_cycle_hubXE` (HubAtom433.lean). The frontier's UF line
   ("HU_0 ∧ edge-atom HT") over-states the hypothesis. More generally `top_le_of_hubAtoms_le`: under HU_0 and HT at
   the hub edge atoms, **every y above all hub edge atoms lies in U**. `uf_of_cycle` (y = u) and, with HU_0 added,
   `top_le_of_atoms_le` (y = s_C) are its two extreme instances; s_u is the least instance.
2. **HubStage_d ⟹ HAS_d ⟹ CGS⊤_d**, where HAS_d: HU_0 ∧ XE ∧ XDA ⟹ s_u ∈ R_2 (s_u ≤ u and `Rk_down`; then s_u ∈ U by
   (1)). And **HAS_1 ⟹ C1 (world) on the branch** is proved without UF: `c1World_of_hubAtomStage` (HubAtom433.lean),
   via `c1World_of_cycleGfpStage`. So the branch target may be lowered from u to s_u. As a *probe* HAS_d is
   pointless (implied by HubStage_d, which already has four encodings); it is a proof target only.
3. **HubStage_R ⟹ HubStage_L ⟹ HubStage_d ⟹ UStage2⊤** (weaker hypothesis each step left; HU_1 ⟹ XDA ⟹ XDL ⟹ XDR;
   the last arrow is `c1World_of_uStage2top` after HU_1 ⟹ HU_0 ∧ XE ∧ XDA). The inclusions XDA ⊊ XDL ⊊ XDR are strict
   on the corpus (separation checks S72b, S96b, SA9b, S72c, S96c), so HubStage_L and HubStage_R are strictly stronger
   statements than HubStage_d there, not renamings.
4. **c1World_of_cycleGfpStage consumes much less than every J_C = ⊤ rung supplies.** Its hypothesis is "some s ∈ R_2
   with two distinct height-3 elements below a(s)". Every rung of the branch asks ⊤ ≤ a(s) (u ∈ R_2 gives a(u) = ⊤
   via UF; CGS⊤, TopCore likewise). The gap is real room for an intermediate rung; none is on file. (Not probed here.)
5. **CGS⊤_e is not implied by anything proved** and is independent of (2): HAS_e (the HU_0 ∧ XE form) is refuted
   (programme 2), so CGS⊤_e cannot be reached through s_u. In the HAS_e counterexample U ∩ R_2 ∋ {2,5} (a height-2 U
   point below s_u): CGS⊤ holds there through a point *below* s_u.
6. **Pointless or collapsed rungs**: HubBelow (flat z ≤ u routing u) — refuted here, so the witness is not even
   confined to ↓u; HAS_d as a search target (see 2); "TopCore_tr = TopCore under HU_1 on the corpus" is a
   corpus-specific identification, not a placement, and should not be used as an arrow.

## 6. Reuse (real names)

HubUF.lean: `cover_prop`, `cover_of_hub_miss`, `uf_of_cycle`, `uf_of_cycle_hu`, `phi_top_of_xe`,
`top_le_of_atoms_le`, `hub_mem_two_of_pin`, `botImage_hub_mem_one`, `c1World_of_uStage2top`, `c1World_of_hubStage`.
CycleAtom.lean: `c1World_of_cycleGfpStage`, `edgeAtom_mem_one`, `row_mem_one_of_atoms_ne`, `someRow_mem_one`.
HingeRegion.lean: `hingeK_U`, `noClosedCycleK_region`. HingeCover.lean: `landing_closed`, `hcl_of_landing`.
Hub.lean: `hub_meet`, `pin_eq_botImage`, `pin_le_hub`. SideEntry.lean: `mem_succ_of_a`, `mem_succ_of_le_b`.
Derived.lean: `a`, `b`, `le_a`, `b_le`. HUCycle.lean: `hu_of_world`. JointDom.lean: `c1World_of_topCore`,
`topCore_iff_post`, `top_le_a_iff`.
New, compiled here (no sorry; `#print axioms` = propext, Classical.choice, Quot.sound):
`brief433/HubAtom433.lean`: `top_le_of_hubAtoms_le`, `uf_of_cycle_hubXE`, `c1World_of_hubAtomStage`.

## 7. Lead programme — HubStage_R (row-local XDA), contradiction mode

**Candidate lemma (conjectural).** Let σ = c_0 → … → c_{n-1} → c_0 be a simple cycle of row edges with J_C = ⊤, u = F(⊥,⊤),
d = F(⊥,u). Assume HU_0, HT at every edge atom of σ, and
  XDR: if d is an atom, then F(d,B) ≰ d for every B with h(B) ≥ 4 and B ≥ λ_c for some i with d ≤ c = c_i.
Then u ∈ R_2.
Contradiction-mode reading (equivalent): **PIN_R**: HU_0 ∧ XE ∧ u ∉ R_2 ⟹ d is an atom and some pin B of d lies above
the line of a σ-row through d. Its world (HU_0 ∧ XE ∧ u ∉ R_2) has models on 2⁷ (banked s431_hubstage_hu0xe_*, and
`cex/hubatomstage_e_hu0xe_k2_U7R5_A9.json`).

Intermediate form (also probed): **HubStage_L** — the same with XDL (lines λ_c ∋ d in place of rows c ∋ d).

**Conditional payoff.** HU_1 ⟹ HU_0, XE (edge atoms have height 1) and HT at d whenever d is an atom, hence XDR.
So HubStage_R ⟹ UStage2⊤ ⟹ C1 (world) on J_C = ⊤ by `c1World_of_uStage2top`. Equally HubStage_R ⟹ HubStage_L ⟹
HubStage_d.

**Placement.** Strictly above HubStage_d on the ladder (XDA ⊊ XDL ⊊ XDR on the corpus). Below it: UStage2⊤. Nearest
refuted relatives: HubStage_e (XDA dropped: s431_hubstage_hu0xe_k2_U7R5_{A9,A9w,A20,A24,B}), BU-only and HubInt
(s431_bu_hu1_*, s432_hubint_*), HubBelow (this brief, `cex/hubbelow_hu1_k2_U7R8.json`).

**Why this shape (the anatomy that produced it; samples only).** In all 8 stored models of HU_0 ∧ XE ∧ u ∉ R_2 (the 7
of the commission's bank plus the new A9 model): d is an atom, never an edge atom, lies in 2 or 3 σ-rows (the extra
point of "doubled" rows c = m ⊔ d whose two edge atoms coincide); every pin B of d has h(B) = 4, F(⊥,B) = F(d,B) = d,
B ≱ u, B ∈ R_2, and at least one pin lies above the line of a σ-row through d. Stored-model check
(`probes/replay433b.py`, 70 stored models in HU_0 ∧ XE): PIN_L and PIN_R 0 failures; HubStage 8 failures in HU_0 ∧ XE,
0 in the XDA (55), XDL (56) and XDR (56) worlds.

**Testability.** Finitely refutable (a stage-form statement on a finite lattice).
**Hypothesis world.** HU_0 ∧ XE ∧ XDR on J_C = ⊤; non-vacuous: contains every HU_1 model (v72_AJN, e96_AJN are HU_1
models) and, strictly, models with XDL or XDA false (S72b, S96b, SA9b, S72c).
**Counterexample anatomy / room.** A counterexample must be a J_C = ⊤ cycle with u ∉ R_2, hence (PIN_R fails) d an atom
whose pins avoid every row-line through d, or d not an atom. The J_C = ⊤ branch exists only on 72, 96, 2⁷; all were
searched (2⁷ by the five symmetry cubes). Room in height/width cannot be pushed beyond the corpus; cycle length reached
7–9 rows in the SAT models of the separation checks.

**Mode.** Signature inversion (contradiction mode on the separating hypothesis) + ladder audit.

**Limit.** It does not name a route of u and does not by itself prove anything: it says which pins of d a proof must
rule out, and that XDA's strength beyond them is unused on the corpus.

**Decisive open step (named).** Prove PIN_R: from HU_0 ∧ XE ∧ u ∉ R_2 produce a pin of d above λ_c for a σ-row c ∋ d.
Equivalently (direct mode): under XDR, show u ∈ R_2. The hypothesis XDR has exactly the shape `hingeK_U` consumes for
s = d: HT at d on the columns above L₀ = λ_c, with λ_c closed under F(d,·) because d ≤ c (`hcl_of_landing` /
`landing_closed`). When d lies in two σ-rows c, c' with distinct lines (all 8 anatomy models), `hingeK_U` at s = d with
L₀ = λ_c, L₁ = λ_{c'}, T = ⊤ gives b ≤ F(d,⊤) ⊔ d for a height-2 b, d ≤ b ≤ λ_c ⊓ λ_{c'} (if such b exists). The open
step is to turn that cover (or its failure, which yields the pin) into a route of u: either F(x,u) ≤ x for a flat x,
or u ≤ a(z) for a flat z. Two sub-questions the worker can test exactly: (i) u ∉ R_2 ⟹ d lies in ≥ 2 σ-rows
(samples only so far); (ii) under XDR, is u routed by some z ≥ d? (HubInt, d ≤ z ≤ u, is refuted; the upper bound
is what fails, see programme 3.)

**Probe reports (lead).** Encoder `probes/enc433.py` (JI encoding, stages exact; see §10).
```
HubStage_L | 72, 96, 2⁷ (5 cubes) exact | ∀ cycle σ (J_C = ⊤), SAT = HU_0 ∧ XE ∧ XDL ∧ u ∉ R_2
  72:  hypothesis models: yes (HU_1 models; XDL∧¬XDA S72b) | candidate failures 0 (UNSAT 24.3s)
       | mutant failures: AtomJoinStage SAT (v72_AJN), BU-only SAT (bank s431_bu_hu1_k2_U7R3) -> holds with power
  96:  models yes (S96b) | 0 (UNSAT 438.2s) | AtomJoinStage SAT (e96_AJN), HubBelow SAT (H96), HubInt/BU-only
       (bank s432_hubint_hu1_k2_U7R8, s431_bu_hu1_k2_U7R8) -> holds with power
  2⁷ A9: models yes (SA9b) | 0 (UNSAT 184.4s) | HubStage_e (bank, search SAT by worker enc431w), HAS_e SAT (eA9_SUN)
       -> holds with power
  2⁷ A20 | 0 (UNSAT 159.8s) | HubStage_e (bank s431_hubstage_hu0xe_k2_U7R5_A20) -> holds with power
  2⁷ A24 | 0 (UNSAT 206.9s) | HubStage_e (bank ..._A24) -> holds with power
  2⁷ B′  | 0 (UNSAT 488.2s) | HubStage_e (bank ..._B), HubInt (bank s432_hubint_hu1_k2_U7R5_B) -> holds with power
  2⁷ A5  | 0 (UNSAT 207.6s) | HubInt SAT at A5 (direct432 runs.txt, not banked) -> holds with power
HubStage_R | 72, 96, 2⁷ (5 cubes) exact | ∀ cycle σ (J_C = ⊤), SAT = HU_0 ∧ XE ∧ XDR ∧ u ∉ R_2
  72:  models yes (XDR∧¬XDL S72c) | 0 (UNSAT 34.2s) | mutants as for HubStage_L at 72 -> holds with power
  96:  models yes (S96c) | 0 (UNSAT 491.3s) | mutants as at 96 above -> holds with power
  2⁷ A9 0 (UNSAT 177.0s) | A20 0 (207.0s) | A24 0 (227.8s) | B′ 0 (506.1s) | A5 0 (200.6s)
       | mutants as for HubStage_L on each cube -> holds with power
```
Status: **provisional, one encoding (mine)**, on every lattice that carries the J_C = ⊤ branch (72, 96, all five
2⁷ cubes); HubStage_R is the strongest form probed and holds wherever HubStage_L does. The worker owes a second encoding (e.g. XDR as a column of bk432's
element encoding, negative-only stage literals are fine: u ∉ R_2 is the conclusion, XDR is a world clause).

## 8. Other programmes

### P2 — HubAtomStage (HAS): the U-point from the hub edge atoms (signature inversion (b))

- **Candidate** (conjectural as first stated): HAS_e: on σ with J_C = ⊤, HU_0 ∧ XE ⟹ s_u ∈ R_2.
- **Conditional payoff (proved in Lean).** `top_le_of_hubAtoms_le` gives s_u ∈ U; `c1World_of_hubAtomStage`: under
  HU_1, s_u ∈ R_2 (any y ∈ R_2 above the hub edge atoms) on every cycle ⟹ no cycle when R_3 is tight. No UF needed.
- **Placement.** HubStage_d ⟹ HAS_d ⟹ CGS⊤_d; HAS_e ⟹ CGS⊤_e. Nearest refuted relative: AtomJoinStage (s_C ∈ R_2).
- **Probe.**
```
HAS_e | 72, 2⁷ A9 exact | SAT = HU_0 ∧ XE ∧ s_u ∉ R_2
  72:  UNSAT 14.1s | mutant AtomJoinStage (HU_1 ∧ s_C ∉ R_2) SAT 6.2s -> holds with power at 72
  2⁷ A9: SAT 111.2s -> REFUTED (cex/hubatomstage_e_hu0xe_k2_U7R5_A9.json; lib433 replay: single cycle of 8 real
       edges, J_C = ⊤, HU_0, XE, XDA false, u ∉ R_2, h(u) = 4, d = {0} atom, hub edge atoms {2},{4},{5}, s_u = {2,4,5}
       ∉ R_2, b(s_u) = ⊤, no flat z with s_u ≤ a(z); d has two pins {0,1,2,5}, {0,1,4,5}, each above a line through d)
  96, 2⁷ B′: runs stopped once A9 refuted (no result; see runs.txt)
AtomJoinStage (mutant) | 72, 96 exact | SAT = HU_1 ∧ s_C ∉ R_2: SAT both (v72_AJN, e96_AJN) -> refuted (already banked
  as s420_atomjoinstage_*)
```
- **Verdict proposed: refuted (HAS_e) + conditional lemma (payoff proved).** HAS_d/HAS_1 remain open and hold wherever
  HubStage_d does (implied). In the HAS_e counterexample XDA, XDL and XDR all fail, so HAS_R (HU_0 ∧ XE ∧ XDR ⟹
  s_u ∈ R_2) is not refuted by it; it is implied by HubStage_R.
- **Limit / open step.** s_u ∈ R_2 under HU_1: stored-model check shows both routes occur (a-route in HU_1 models,
  b-route with x = d when h(s_u) = 3, where the pin F(d,s_u) ≤ d is not excluded by HT because h(s_u) < 4). This is
  the one place where the low height of s_u helps: the worker's obstruction "HT at d with B = u excludes the pin" does
  not apply to s_u when h(s_u) ≤ 3. Open: is F(d,s_u) ≤ d forced under HU_1 when h(s_u) = 3 and d ≤ s_u? (samples: it
  holds in many but not all stored models, and then another flat x routes s_u.)

### P3 — HubBelow: the witness below the hub (region relaxation of HubInt)

- **Candidate**: HU_0 ∧ XE ∧ XDA ⟹ some flat z ≤ u routes u (HubInt without the lower bound d).
- **Payoff**: ⟹ HubStage_d. **Placement**: HubInt ⟹ HubBelow ⟹ HubStage_d. Stored-model check: 0 failures in 54
  (XDA world) and 49 (HU_1) stored models — a bank replay that could not see the failure.
- **Probe.**
```
HubBelow | 96 exact | SAT = HU_0 ∧ XE ∧ XDA ∧ no flat z ≤ u routes u
  96: SAT 28.0s -> REFUTED under HU_1 (cex/hubbelow_hu1_k2_U7R8.json; lib433: single cycle of 8 real edges, J_C = ⊤,
      HU_1, u ∈ R_2 with 21 witnesses, all by the a-route, none below u; h(u) = 4, d atom)
```
- **Verdict proposed: refuted.** New bank item, strictly stronger than the HubInt refutation: the hub's witness need
  not lie in ↓u at all.

## 9. Answers to the commission's questions

1. *Contradiction mode*: answered by the lead — the pins of d live above the lines of σ-rows through d (all 8
   stored u ∉ R_2 models), and restricting XDA to those columns keeps UNSAT at 72, 96 and all five cubes (HubStage_L;
   HubStage_R see §7).
2. *Edge-atom route*: stored-model check (samples only), world HU_0 ∧ XE ∧ XDA (54 models): "some edge atom routes u"
   fails in 52, "some row routes u" in 49, "some join of two edge atoms routes u" in 15; "some flat z above a hub edge
   atom routes u" fails in 0 — but HubBelow (z ≤ u) fails by search at 96, so no edge-based region is known to hold.
3. *Fixed point G(x) = F(x,u)*: in the 8 u ∉ R_2 models the b-ascent ⊥ → d → F(d,u) → … leaves R_1 at height 2–3 and
   ends at b(u) = ⊤ (samples). The b-route at u alone (BU) is refuted (banked s431_bu_hu1_*). No fixed-point
   statement was promoted.
4. *Lean*: `HubAtom433.lean` (three theorems, §6). No proof of HubStage_d; the case h(d) ≥ 2 (XDA vacuous): in all 15
   stored models with h(d) ≥ 2 in HU_0 ∧ XE, u ∈ R_2 by the a-route only (no b-route witness), and d ∈ R_1 in 14 of
   15 (samples).

## 10. Probe scripts

All in `brief433/probes/`; run from `brief433/runs/` (imports vrf405/vrf416 from the probe dir via `sys.path`, lib428
from brief428/probes by absolute path, as in direct432).

- `enc433.py` = direct432/enc432.py (worker's JI-bit encoding: F as JI bit-vectors, pf/pre/ga and stages R_0–R_J
  **exact**, one simple cycle σ by successor variables SCv with reachability, XE on σ's edge atoms, lines exact) plus:
  - `SUN` (SAT = s_u ∉ R_2): hub(t) ⟺ [t is an edge atom of σ (OR of SCv[c,e] with c ⊓ e = t)] ∧ t ≤ u, exact; for
    every join-of-atoms x a clause (s_u ≠ x) ∨ ¬r2[x]. `SUF` (s_u ∉ R_1), `SUA`/`SUB` (one route only), `AJN`
    (s_C ∉ R_2, same with ea in place of hub).
  - `HBN` (SAT = no flat z ≤ u routes u): for all x, z ≤ x: (u ≠ x) ∨ ¬r1[z] ∨ ¬ga[z][x], and the same with pre.
  - World flags `XDL`, `XDR`: eqd(t) ⟺ ∃x (u = x ∧ F(⊥,x) = t), exact; clause ¬eqd(t) ∨ ¬S[c] ∨ ¬lam[c][y] ∨
    (F(t,B) ≰ t) for every atom t, row c (XDR: t ≤ c), height-3 y ≥ t, column B ≥ y of height ≥ 4.
  - Separation flags `XDN` (XDA fails: ∃ atom t = d with a pin) and `XLN` (XDL fails), for vacuity/separation checks.
  - Every SAT model is replayed by the inherited vrf416/lib428 replay **and** by `lib433.py` (my independent brute
    force), which checks σ is one cycle of real edges, J_C = ⊤, HU_0/HU_1, XE on σ, XDA/XDL/XDR, u/s_u/s_C stages.
    All SAT models replayed `ok`.
- `lib433.py`: brute force from the definitions (order from sets, heights, a/b by iteration, exact stages, lines,
  edges, HT, pins, σ check). `replay433.py`, `replay433b.py`: stored-model checks. `collect433.py`: builds
  `runs/stored433.json` (107 stored models ≥ 72 elements with one J_C = ⊤ cycle of real edges, deduplicated).
  `mut433.py`: world/mutant columns on banked models. `chk_hbn.py`: HubBelow on one model. `anat433.py`: pin anatomy
  (samples). `bk433.py` is an unmodified copy of direct432/bk432.py (element encoding), left for the worker's second
  encoding of XDL/XDR; vrf405/vrf416/vrf429t/vrf430/vrf431/vrf432 are copies of the worker's modules (imports).
- Corpus: `runs/gl_U7_R3_s4.json` (72), `gl_U7_R8_s8.json` (96), `gl_U7_R5_s5.json` (2⁷; cubes via `SYMW`).

## 11. Budget

Commissioned: five exact runs on ≥ 72. **Used: 19** exact runs with a result plus 2 stopped without result (listed
in `runs/runs.txt`); in addition 6 separation/vacuity checks (S72a, S72b, S96b, SA9b, S72c, S96c) and stored-model checks,
which do not count. The overrun is declared; every run is in runs.txt. The extra runs were spent on (i) the refuted
first lead (HAS_e), (ii) giving the lead all five cubes and 96, and (iii) the row-local strengthening HubStage_R.

## 12. Already failed (do not repeat)

TopJoin(2); TopCore_d; HubOrCore; TopCore_XD; b-route at u alone (BU); a-route at u alone under HU_1 (AU); HubInt
(d ≤ z ≤ u); either route alone in [d,u]; every maximal flat point of [d,u]; EA/TA/HA/BHA; h(u) = 4; UR1;
HubStage_e; AtomJoinStage; **HAS_e** (this brief, cube A9); **HubBelow** (this brief, 96, HU_1). Reason common to the
last two: each fixes a point or region for the certificate; the witness set of u under HU_1 can avoid ↓u entirely,
and s_u can leave R_2 once HT at d fails.

## 13. Hard constraints and design rules

- Sharpness boundary on the branch: HubStage_e (no HT at d) fails on four cubes; HubStage_L/R (HT at d only on the row
  hinge region) holds. Any proof must use HT at d on a column above the line of a row through d.
- HT constrains only columns of height ≥ 4: a pin F(d,y) ≤ d with h(y) ≤ 3 is always allowed (this is how s_u
  enters R_2 when h(s_u) = 3).
- Stage literals in the element encoders are upward-forced only; the enc43x JI encoders have exact stages.

## 14. Formalization order

1. (done here) `top_le_of_hubAtoms_le`, `uf_of_cycle_hubXE`, `c1World_of_hubAtomStage` — move into HubUF.lean.
2. `c1World_of_hubStageR`: HubStage_R (as a hypothesis on every cycle) ⟹ C1 (world) on J_C = ⊤ — a two-line corollary
   of `c1World_of_uStage2top` once XDR is stated; discharge XDR from HU_1.
3. The hinge at s = d over two σ-rows through d (`hingeK_U` with hc₀, hc₁ from `hcl`): b ≤ F(d,⊤) ⊔ d.
4. Then the decisive step (PIN_R / HubStage_R). No sorry, no new axioms.

## 15. Expected report (one verdict per programme)

- Lead HubStage_R / HubStage_L: provisional (one encoding, all of the J_C = ⊤ corpus) → new conjecture once the second
  encoding agrees; proves if PIN_R is proved; refuted if a second encoding finds a model (bank it).
- P2 HAS: refuted (HAS_e) + conditional lemma (payoff in Lean); HAS_1 remains a lower proof target.
- P3 HubBelow: refuted (bank `cex/hubbelow_hu1_k2_U7R8.json`).
Taxonomy: proves / conditional lemma / normal form / new conjecture / collapses onto X / restatement / refuted /
untestable here / vacuous here.

## 16. Frontier corrections

1. **UF hypothesis over-stated** (frontier §3, line 656: "UF: HU_0 ∧ edge-atom HT"). `uf_of_cycle` uses `hxe` only at
   edge atoms m ≤ F ⊥ ⊤; proved form `uf_of_cycle_hubXE` (HT at hub edge atoms only), and the general
   `top_le_of_hubAtoms_le` (every upper bound of the hub edge atoms is in U).
2. **Missing rungs**: HubStage_d ⟹ HAS_d ⟹ CGS⊤_d, and HAS_1 ⟹ C1 (world) on J_C = ⊤ [P c1World_of_hubAtomStage];
   HubStage_R ⟹ HubStage_L ⟹ HubStage_d (provisional, one encoding).
3. **New refutations to bank**: HAS_e (cube A9, `cex/hubatomstage_e_hu0xe_k2_U7R5_A9.json`); HubBelow (96, HU_1,
   `cex/hubbelow_hu1_k2_U7R8.json`). The frontier's "its witness is not confined to [d,u]" should read "not confined to
   ↓u".
4. **c1World_of_cycleGfpStage** is cited for CycleGfpStage(2) "J_C ≤ a(y)"; its actual hypothesis is weaker (two
   distinct height-3 elements below a(s), s ∈ R_2). Placement is correct, but the ladder hides that every J_C = ⊤ rung
   asks ⊤ ≤ a(s), far more than is consumed.
5. **XDA vs its localizations**: XDA ⊊ XDL ⊊ XDR strictly on 72 (S72b, S72c), 96 (S96b, S96c), cube A9 (SA9b); the frontier
   records XDA as the needed hypothesis without saying which of its columns matter.
6. Stored-model fact (not evidence): in every stored HU_0 ∧ XE model with u ∉ R_2, d is a non-edge atom lying in ≥ 2
   σ-rows; the frontier's "h(d) ∈ {2,3} occurs" is true, but in the 15 stored HU_0 ∧ XE models with h(d) ≥ 2
   (14 of them HU_1) u ∈ R_2 always, by the a-route only: the case XDA-vacuous has shown no difficulty.
