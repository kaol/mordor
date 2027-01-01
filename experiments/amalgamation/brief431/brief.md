# brief431 — brief run 70 (outside briefer): the hub on J_C = ⊤, with the route left open

## Repository and pin

kaol/mordor at `/home/user/mordor`, commit `c7c961a` ("§34.3z⁴³⁰ direct round: the hub on J_C = top (UF); h(u) = 4 and
AU refuted"); working tree clean when read. Nothing tracked was edited. Everything written is in
`experiments/amalgamation/brief431/`:

- `UF431.lean`: 13 theorems, compiled with `lake env lean` against `import Mordor`; no sorry, no new axioms, no
  native_decide or bv_decide; `#print axioms` reports only propext, Classical.choice, Quot.sound.
- `probes/`: `lib431.py` (independent brute force written from the definitions), `chk431.py` (model checker:
  lattice, monotonicity, cycle, world, statements), `replay431.py` (bank replay of this brief's candidates),
  `anat431.py` (stored-model columns), `enc431t.py` (E1: copy of `direct430/enc430t.py` plus new columns and flags),
  `bk431.py` (E2: copy of `direct430/bk430.py` plus new columns and flags), and copies of `vrf405.py`, `vrf416.py`
  (imported by E1's built-in replay).
- `runs/runs.txt`: every exact run, with its result; logs `rt_*.txt` / `rb_*.txt` and SAT models `m_*.json` / `b_*.json`.
- `cex/`: every refuting model found or replayed here (list in "Probe scripts").

## Mission

Stop fixing the route into R_2 in advance. Keep the one canonical point whose membership in U is now a theorem, the hub
u = F(⊥,⊤) (UF, proved here), leave its route into R_2 open (a-route or b-route), and put the one extra hypothesis on
the hub's own descent (the atom d = F(⊥,u)) instead of on a positional family of atoms.

## Frontier

**Definitions** (as in docs/frontier.md §1, checked in StageNB.lean, Orbit.lean, Derived.lean). Level k = 2, h =
height. λ_q is the first point of height ≤ 3 on (F q)^i ⊤. Rows are height-2 q < λ_q, with an edge b0 → b1 iff b1 ≠ b0,
b1 ≤ λ_b0 and λ_b1 ≠ λ_b0. C = c_0 → … → c_{n−1} → c_0 is a simple cycle of rows; J_C = ⋁ λ_{c_i} = ⋁ c_i
(`line_eq_succ_sup`); m_i = c_i ⊓ c_{i+1} are the edge atoms; trace atoms are the atoms below a row of C.
a(x) = gfp F(x,·), b(y) = lfp F(·,y) (Derived.lean `a`, `b`, `b_le`). R_0 = ↓⊥ and
R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j)) (`Rk`, `Rk_down`, `mem_succ_of_a`, `mem_succ_of_le_b`). HT at s: every B ≥ s with
h(B) ≥ 4 has F(s,B) ≰ s. HU_j = HT at every s with h(s) ≤ j (`HU F H 2 j`, StageNB.lean line 103). XE = HT at the
edge atoms of C; XT = HT at its trace atoms. U = {y : F(y,⊤) = ⊤}; u = F(⊥,⊤); **d = F(⊥,u)**. C1 world at k = 2:
HU_1 ∧ R_3 tight. **New flag XDA**: if d is an atom, then HT at d.

**Established, used here (checked at source):** `c1World_of_cycleGfpStage` (CycleAtom.lean line 217): under HU_1, two
distinct height-3 points below a(s) for some s ∈ R_2 ⟹ C1 (world). `c1World_of_topCore` and `top_le_a_iff`
(JointDom.lean): on J_C = ⊤ the certificate is ⊤ ≤ F(y,⊤). `jointAtom_sInf` (JointDom.lean line 42): its hypotheses
(periodic cycle, heights, closure `hcl`, `hstart`) are the template for every abstract-cycle statement below.
`hingeK_U` (HingeRegion.lean line 95), `hub_meet` (Hub.lean line 32), `pin_eq_botImage` / `pin_le_hub` (Hub.lean),
`edgeAtom_mem_one` (CycleAtom.lean line 231), `landing_closed` (HingeCover.lean, supplies `hcl`).

**Open targets on this branch.** TopCore (some flat z with F(a z, ⊤) = ⊤) from HU_1, which is what TopCore_tr says on
the corpus (Ladder audit (a)). Or anything else that puts a point of U into R_2 under HU_1: on J_C = ⊤ that is
exactly CycleGfpStage(2), and it closes C1 (world) on the branch by `c1World_of_cycleGfpStage`.

## Ladder audit

Each item was re-derived from the lemmas it cites. Items marked [P here] are proved in `UF431.lean`.

**(a) TopCore_tr is "HU_1 ⟹ TopCore" on every corpus lattice that has the branch.** Every lattice with a J_C = ⊤ cycle
(gl_U7_R3_s4, gl_U7_R8_s8, gl_U7_R5_s5) is distributive (frontier §7). There atoms are join-prime, and every atom is
below ⊤ = ⋁ c_i, so every atom is a trace atom. Both encoders' XT quantifies over the same columns as HU_1
(B ≥ s, h(B) ≥ 4). So HU_0 ∧ XT ⟺ HU_1 on the branch. The "trace" relaxation is empty on the corpus, and the
two-encoding evidence for TopCore_tr is evidence for TopCore under HU_1 (= HJDa on ⊤), not for anything weaker. TopCore
is untouched by relaxations between the two: TopCore_e (HU_0 + XE) fails at 72 (banked s429_topcore_hu0xe). Here,
TopCore_d (HU_0 + XE + HT at d) also fails, at 2⁷ (`cex/topcore_d_hu0xe_k2_U7R5_B.json`), and so does TopCore_XD
(`cex/huborcore_*`). TopCore needs trace-atom HT beyond the edge atoms and d.

**(b) UF is proved** [P here `uf_of_cycle`, world form `uf_of_cycle_hu`]. Hypotheses: those of `jointAtom_sInf`
minus HU_1, plus ⋁ c_i = ⊤, HU_0 on the columns above the lines and HT at the edge atoms there. Proof:
- At an edge with m_i ≤ u, the hinge at T = ⊤ (`hingeK_U`) gives c_{i+1} ≤ F(m_i,⊤) ⊔ m_i ≤ F(u,⊤) ⊔ m_i.
- At m_i ≰ u, `hub_meet` gives w = c_{i+1} ⊓ u ≠ ⊥ with w ≰ m_i, so c_{i+1} = m_i ⊔ w ≤ m_i ⊔ u ≤ m_i ⊔ F(u,⊤) by
  heights (`cover_of_hub_miss`).
- The cover propagates round the cycle from `hstart` (`cover_prop`), so J_C ≤ F(u,⊤).

UF moves from [O, 2 enc] to [P]. What remains is the world instantiation, the one the worker already does for
`jointAtom_sInf` (`hstart` from `atom_le_of_le_sup_atom`, `hcl` from `landing_closed`). UF's old payoff arrow
`topCore_of_hub` needs AU, which is refuted, so that arrow is dead. Its live payoff is (d) below.

**(c) Normal form of TopCore** [P here `topCore_iff_cover`, `topCore_iff_cover_hub`]. On ⋁ c_i = ⊤,
⊤ ≤ F(y,⊤) ⟺ ∀ i, c_{i+1} ≤ m_i ⊔ F(y,⊤). Under HU_0 the cover holds automatically at every edge with m_i ≰ u. So a
TopCore witness is constrained only at the hub edges (m_i ≤ u). Also [P here `phi_top_of_xe`, `top_le_of_atoms_le`]:
edge-atom HT alone gives ⋁_i F(m_i,⊤) = ⊤, so every upper bound of the edge atoms, s_C included, lies in U.
AtomJoinStage (s_C ∈ R_2) is refuted, so s_C is in U but not a stage-2 certificate.

**(d) New payoffs** [P here]. `c1World_of_hubStage`: under HU_1, UF ∧ u ∈ R_2 ⟹ C1 (world) on the branch
(⊤ ≤ a(u) by `le_a`, then `c1World_of_cycleGfpStage` with s = u). `c1World_of_hubOrCore`: UF ∧ (TopCore ∨ b(u) ∈ R_1)
⟹ C1 (world). `hub_mem_two_of_pin`: F(d,u) ≤ d with d flat ⟹ u ∈ R_2, by the b-route. `botImage_hub_mem_one`:
d is flat when h(d) ≤ 1. `c1World_of_pinSplit`: UF, h(d) ≤ 1, and TopCore whenever F(d,u) ≰ d ⟹ C1 (world).

**(e) On J_C = ⊤, CycleGfpStage(2) reads "U ∩ R_2 ≠ ∅"** (⊤ ≤ a(y) ⟺ y ∈ U). CycleGfpARoute reads TopCore (z ∈ U
forces a(z) ∈ U). UStage2⊤(2) (u ∈ R_2) is the frontier's existing rung, and with UF it now implies CGS⊤ directly
(item d). Before, its payoffs ran through column-J arrows that §34.3z⁴¹⁵ declares dead.

**(f) Rungs that are now pointless:** AU and `topCore_of_hub` (refuted). "TopCore_tr weaker than HU_1" (item a). UF as
a probe target (proved). EA (a(m_i) ∈ U for some edge atom: false on all 11 stored HU_1 models with J_C = ⊤, see
Already failed). TopJoin(2) (refuted by the bank, see Frontier corrections).

## Reuse

Proved lemmas:
- CycleAtom.lean: `per_mul'`, `line_eq_succ_sup`, `c1World_of_cycleGfpStage`, `edgeAtom_mem_one`, `someRow_mem_one`,
  `cycleAtom_gfp`.
- JointDom.lean: `jointAtom_sInf` (template), `top_le_a_iff`, `c1World_of_topCore`, `topCore_iff_post`,
  `topCore_of_hub`.
- HingeRegion.lean: `hingeK_U`, `hingeK_gen_U`, `hingeTop`.
- Hub.lean: `hub_meet`, `pin_eq_botImage`, `pin_le_hub`.
- HingeCover.lean: `landing_closed`, `hcl_of_landing`.
- TightPoly.lean: `land_capture_row`.
- SideEntry.lean: `mem_succ_of_a`, `mem_succ_of_le_b`.
- Derived.lean: `le_a`, `b_le`.
- Orbit.lean: `Rk`, `Rk_down`.
- EdgePolygon.lean: `flat_bot_mem_one`.
- BiFixed.lean: `eq_bot_of_height_zero`.
- LateParent.lean: `eq_of_le_of_height_ge`, `height_bot_eq_zero`.
- GapPotential.lean: `height_strictMono`.

From `brief431/UF431.lean`: `cover_prop`, `cover_of_hub_miss`, `uf_of_cycle`, `uf_of_cycle_hu`, `topCore_iff_cover`,
`topCore_iff_cover_hub`, `phi_top_of_xe`, `top_le_of_atoms_le`, `c1World_of_hubStage`, `hub_mem_two_of_pin`,
`botImage_hub_mem_one`, `c1World_of_pinSplit`, `c1World_of_hubOrCore`.

## Lead programme: HubStage_d (UStage2⊤ with its hypothesis localized to the hub's descent)

**Candidate lemma (conjectural).** Let L be a finite lattice with a monotone F : L → L → L, let k = 2, and let C be a
simple cycle of rows with J_C = ⊤. Write u = F(⊥,⊤) and d = F(⊥,u). Assume:
- HU_0: HT at ⊥ at every column of height ≥ 4;
- XE: HT at every edge atom m_i of C, at the columns B ≥ m_i with h(B) ≥ 4;
- XDA: if d is an atom, HT at d, at the columns B ≥ d with h(B) ≥ 4.

Then u ∈ R_2. Equivalently: u ∈ R_1, or u ≤ a(z) for some flat z (AU), or b(u) ∈ R_1 (BU).

**Conditional payoff (proved, `c1World_of_hubStage` + `uf_of_cycle_hu`).** HU_1 implies HU_0, XE and XDA. UF gives
⊤ ≤ F(u,⊤), hence ⊤ ≤ a(u). With u ∈ R_2, two distinct lines (height 3, both below ⊤ = J_C) lie below a(u), so
`c1World_of_cycleGfpStage` gives C1 (world) on the branch J_C = ⊤. The only step not yet in the
repository's world form is the instantiation of `uf_of_cycle_hu`'s abstract-cycle hypotheses (the same as for
`jointAtom_sInf`).

**Placement.** Under HU_1 it is UStage2⊤(2) on simple cycles (frontier §2b, line 282). It implies CGS⊤ (with UF) and
hence C1 (world) on the branch. It sits beside TopCore (the a-route certificate), not under it: on the 2⁷ cube B′,
HU_0 + XE + XDA holds, TopCore fails and u ∈ R_2 (`cex/topcore_d_hu0xe_k2_U7R5_B.json`). Nothing known implies it.
Its route-fixed halves are refuted:
- AU (a-route at u): stored s423_hc2, s425_hj2a ×2;
- BU (b-route at u): 72, run 9.

Its nearest relative without XDA, HubStage_e, is refuted at 2⁷ (below).

**Testability:** finitely refutable (a stage statement with a fixed stage 2 and one named point).
**Hypothesis world:** HU_0 ∧ XE ∧ XDA on J_C = ⊤. It has models strictly beyond HU_1 at 72 (vacuity run
`HU0+XE+XDA+NH1`: SAT, replay ok, HU_1 false).

**Counterexample anatomy** (from the four refuting models of HubStage_e, the same statement without XDA):
- h(u) = 4;
- the column-u ascent ⊥ → d → d ⊔ x → … is flat for two or three steps, then leaves R_1;
- no flat z has a(z) ≥ u;
- HT fails at d at columns B ≠ u of height 4, with F(⊥,B) = d (as `pin_eq_botImage` forces).

**Room:** such shapes occur only on 2⁷ (at 72 and 96 even HubStage_e is UNSAT). Room vector reached: H = 7 on all
three lattices, width up to 35 (2⁷), h(u) = 4 and 5, h(d) = 1 to 3, ascent length up to 6.

**Mode:** signature inversion (canonical point, open route) plus set-aside reversal: UStage2⊤ was "no room anywhere"
(§34.3z⁴⁰⁵), and the bank now gives it room (Frontier corrections 1–2).

**Limit:** it says nothing off ⊤, and nothing about which route. It does not give TopCore.

**Decisive open step, named:** prove u ∈ R_2 from HU_0 ∧ XE ∧ XDA on J_C = ⊤. Contradiction mode: assume b(u) ∉ R_1
and no flat z has u ≤ a(z). Then show HT fails at d, i.e. produce a high column B with F(d,B) ≤ d. Proof pieces already
available:
- if F(d,u) ≤ d, then b(u) ≤ d and u ∈ R_2 (`hub_mem_two_of_pin`; d flat when h(d) ≤ 1, `botImage_hub_mem_one`; h(d)
  can be 2 or 3, runs 26–27, where XDA is vacuous and the lemma still held in every run);
- under HU_0 every pinned atom is F(⊥,B) ≤ u (`pin_eq_botImage`), so d is the only non-edge atom whose HT the statement
  uses;
- UF forces c_{i+1} ≤ m_i ⊔ u at every edge outside the hub (`cover_of_hub_miss`).

Samples only, not evidence: in the refuting models of HubStage_e, the pinning columns B of d lie in R_2 (b(B) ≤ d) and
in U.

**Evidence (exact; report lines in "Probe scripts").** Two encodings:
- E1 UNSAT at 72, 96 and all five 2⁷ cubes;
- E2 UNSAT at 72 (in the stronger form without XDA), at 96, and on all five 2⁷ cubes (runs 12, 45, 46).

Calibrated mutants:
- BU only (b-route at u) fails at 72 (run 9);
- AU only (a-route at u) fails on stored 128-element models;
- HubStage_e (drop XDA) fails on 4 of the 5 cubes of 2⁷.

**Status: provisional.** The evidence rule holds at 72, 96 and 2⁷, but no corpus lattice beyond 2⁷ has the branch (84,
92 and gl_U8_R6_s7 are vacuous), so no push is possible here.

## Other programmes

**P2. CGS⊤_e: the set, not a member.** The UF world is HU_0 ∧ XE; CGS⊤_e says U ∩ R_2 ≠ ∅ on every simple cycle with
J_C = ⊤ there (equivalently, ⊤ ∈ R_3 by the a-route from R_2).
- *Payoff:* C1 (world) on the branch by `c1World_of_cycleGfpStage`, since HU_1 gives HU_0 ∧ XE.
- *Placement:* CycleGfpStage(2) restricted to J_C = ⊤, in a world strictly weaker than HU_1. It is implied by HubStage_d
  + UF in the world with XDA, and by TopCore.
- *Evidence:* E1 UNSAT at 72, 96 and all five 2⁷ cubes.
- *Every route-fixed form fails:*
  - a-route only (TopCore_e): SAT at 72;
  - the hub only (HubStage_e): SAT at 2⁷;
  - TopCore ∨ b(u) ∈ R_1 (HubOrCore): SAT at 2⁷, where every generator of R_2 that lies in U is a b-route point not
    above u;
  - flat level (UR1): SAT at 72 (run 48, an HU_1 model);
  - XE without HU_0: SAT at 96 (`cex/cgstop_xe_k2_U7R8.json`, where XT also holds).
- *This is the failure signature at its sharpest:* the certificate set is nonempty but no route can be fixed in advance.
- *Suggested proof:* case split on HT at d. If HT(d) holds, use HubStage_d. If it fails at B, then B ∈ R_2 because
  b(B) ≤ d with d flat (proved shape: `b_le`, `mem_succ_of_le_b`), and what is needed is "some pinning column of d lies
  in U" (PinU; samples only, holds on the refuting models of HubStage_e and HubOrCore).
- *Testability:* finitely refutable; PinU is vacuous under HU_1, so it is a contradiction-mode lemma whose relaxation is
  the world HU_0 ∧ XE.
- *Limit:* for C1 (world) only the HU_1 case matters, and there P2 is the lead. P2's value is the relaxed-world theory
  and the clean signature.
- *Decisive step:* PinU.

**P3. Formalize the audit (normal-form programme).** Move `UF431.lean` into the repository's world form:
- `uf_of_cycle_hu` instantiated as `jointAtom_sInf` is;
- `topCore_iff_cover_hub` as the branch normal form;
- `c1World_of_hubStage` as the payoff of UStage2⊤ / HubStage_d.

Expected verdict: normal form (UF proved, normal form of TopCore, new arrow UStage2⊤ ⟹ C1 (world) on ⊤). No search is
needed.

## Probe scripts

Encodings, in words:
- **E1 = `probes/enc431t.py`** (JI-bit encoding; stages r[j] exact in both directions; S forced to one simple cycle by
  successor variables; J_C = ⊤ by JTOP; replayed by the worker's lib428 and by lib431). New columns, each negated (SAT
  = counterexample):
  - `U2N`: u ∉ R_2;
  - `AUN`: no flat z has u ≤ a(z);
  - `BUN`: b(u) ∉ R_1;
  - `URN`: no y ∈ R_2 has F(y,⊤) = ⊤;
  - `UR1N`: the same with R_1;
  - `D1N`: h(d) ≥ 2.

  New world flags:
  - `XD`: d = ⊥ or F(d,u) ≰ d;
  - `XDA`: HT at d when d is an atom, at high B ≥ d;
  - `NH1`: HU_1 fails (vacuity helper).

  Existing: `JSU` (no flat z with F(a z,⊤) = ⊤), `XE`, `XT`, `HU0`, `HU1`. Columns combine by conjunction: `JSU+BUN`
  is "HubOrCore fails".
- **E2 = `probes/bk431.py`** (element-indexed F with JI bits; stages upward-forced and used only negatively, so UNSAT
  and SAT are both sound; replayed by lib431). New column `U2X` (= U2N). New flags `XD`, `XDA`, `NBU` (b(u) ∉ R_1).
  Existing column `TCX` (TopCore fails).
- **Independent checker** `probes/chk431.py` / `lib431.py`: lattice (all joins and meets exist), monotonicity, the
  chosen cycle (one cycle through S, every step an edge), R_0..R_3 exact, HU_0 / HU_1 / XE / XT / XDA / XD, and every
  statement. Every SAT model and every file in `cex/` passes it. `probes/replay431.py` is the bank replay.

Corpus: 72 = gl_U7_R3_s4, 96 = gl_U7_R8_s8, 128 = gl_U7_R5_s5 by the SYMW/SYMV cubes A5 = 3,6,12,5, A9 = 3,6,12,9,
A20 = 3,6,12,20, A24 = 3,6,12,24, B′ = 3,6,10 (as in direct429/runs.txt). Run numbers refer to `runs/runs.txt`.

Report lines (a failure = a replayed SAT model; a mutant failing = its search found a model):

```
HubStage_d (lead) | 72, 96, 128 exact | ∀ simple cycle, J_C = ⊤, HU_0 ∧ XE ∧ XDA: u ∈ R_2; SAT = counterexample
  72:  E1 UNSAT (run 1, in the stronger form without XDA); E2 UNSAT (run 12, without XDA)
       mutant BU-only (b-route at u): SAT (run 9, HU_1 model) -> holds with power
  96:  E1 UNSAT (run 31, without XDA); E2 UNSAT 399.4 s (run 45); mutants AU-only SAT (32), BU-only SAT (33)
       -> holds with power
  128: E1 UNSAT on all 5 cubes (run 42); E2 UNSAT on all 5 cubes (run 46); mutant HubStage_e (drop XDA) SAT on A9,
       A20, A24, B′ (run 39) -> holds with power
  hypothesis models: HU0+XE+XDA+NH1 SAT at 72 (vacuity, beyond HU_1); bank: 11 models in world, 0 failures
UStage2⊤ = HubStage under HU_1 | 72, 96, 128 exact | SAT = HU_1 J_C = ⊤ cycle with u ∉ R_2
  72: E1 UNSAT (6), E2 UNSAT (11); mutant BU-only SAT (9) | 96: E1 UNSAT (34) | 128: E1 UNSAT all 5 cubes (40) -> holds with power
HubStage_e (HU_0 ∧ XE ⟹ u ∈ R_2) | 72, 96, 128 exact
  72: UNSAT (1, 12) | 96: UNSAT (31) | 128: SAT on A9, A20, A24, B′ (39) -> refuted (cex/hubstage_hu0xe_k2_U7R5_*.json)
CGS⊤_e (P2: HU_0 ∧ XE ⟹ U ∩ R_2 ≠ ∅) | 72, 96, 128 exact
  72: UNSAT (17); mutants TopCore_e SAT (18), UR1 SAT (48) | 96: UNSAT (36) | 128: UNSAT all 5 cubes (41);
  mutant HubStage_e SAT (39) -> holds with power (one encoding)
CGS⊤ under XE alone | 96: SAT (35) -> refuted (cex/cgstop_xe_k2_U7R8.json)
HubOrCore (HU_0 ∧ XE ⟹ TopCore ∨ b(u) ∈ R_1) | 72: E1 UNSAT (28), E2 UNSAT (29) | 96: E1 UNSAT (38)
  | 128: E1 SAT on A24 and B′ (43) -> refuted (cex/huborcore_hu0xe_k2_U7R5_{A24,B}.json)
TopCore_XD (HU_0 ∧ XE ∧ [F(d,u) ≰ d] ⟹ TopCore) | 72: E1 UNSAT (23), E2 UNSAT (24); mutant TopCore_e SAT (18, 25)
  | 96: E1 UNSAT (37) | 128: refuted by the HubOrCore models (XD holds, TopCore fails)
TopCore_d (HU_0 ∧ XE ∧ XDA ⟹ TopCore) | 72: E1 UNSAT (21) | 128: SAT on B′ (47) -> refuted (cex/topcore_d_hu0xe_k2_U7R5_B.json)
```

Stored-model checks (bank replay; no search; size bound = the stored model): `probes/replay431.py` over 25 distinct
stored models with a simple cycle and J_C = ⊤. It finds:
- HubStage_d: 11 models in world, 0 failures;
- CGS⊤_e: 18 in world, 0 failures;
- TopCore_d: 11 in world, 0 failures;
- HubOrCore and TopCore_XD: 2 failures each (the 128 models found here).

`probes/anat431.py` refutes EA and TA on every stored HU_1 model with J_C = ⊤ (11 of 11), and HA and BHA on
s423_hc2_hu1_k2_U7R5, s425_hj2a_hu1_k2_U7R5 and s425_hj2a_hu1_k2_U7R5_b.

**Budget.** The commission allowed five exact runs on named lattices of ≥ 72 elements. This brief used many more: 48
numbered entries in `runs/runs.txt`, of which entries 39–43 and 46 are five-cube families and 47 is one cube. Most of the 72-element
runs are 15–30 s. Every one is listed in runs.txt with its result. Two lines of runs were stopped once refuted (the
remaining HubOrCore cubes A9 and A20, and the remaining TopCore_d runs at 96, A5, A9, A20, A24) and are not reported as
results. Vacuity runs are entries 7, 13, 14, 26, 27 and 44.

`cex/` contains:
- `hubstage_hu0xe_k2_U7R5_{A9,A20,A24,B}.json` (refute HubStage_e);
- `hubstage_hu0_k2_U7R3.json` (HU_0-only HubStage);
- `cgstop_xe_k2_U7R8.json` (CGS⊤ under XE alone);
- `huborcore_hu0xe_k2_U7R5_{A24,B}.json` (refute HubOrCore and TopCore_XD);
- `topcore_d_hu0xe_k2_U7R5_B.json` (refutes TopCore_d);
- `topjoin_hu1_k2_U7R3.json` (copy of bank s423_ajd_hu1_k2_U7R3 with a note; refutes TopJoin(2)).

Each has keys sets, F, k, S, sigma and is checked by `chk431.py`.

## Already failed (do not repeat)

- Route-fixed certificates on ⊤, in the UF world HU_0 ∧ XE:
  - TopCore_e (s429_topcore_hu0xe, 72);
  - TopCore_d (cube B′, 128);
  - TopCore_XD and HubOrCore (cubes A24 and B′, 128);
  - HubStage_e (four cubes, 128).
- AU (stored s423_hc2, s425_hj2a ×2); BU alone (72, under HU_1); CycleGfpBRoute (s421_cgbroute, 72).
- EA (a(m_i) ∈ U for an edge atom; 11 of 11 stored HU_1 models), TA (a(t) ∈ U for a flat trace atom; 11 of 11), HA and
  BHA (3 stored models): the canonical-atom witnesses of the commission's question 2 are all refuted.
- CGS⊤ under XE alone (96); h(u) = 4 (s430_u4); TopJoin(2) (bank, see corrections); AtomJoinStage (s_C ∈ R_2).
- Every canonical column off ⊤ (JointDom T*, JBridge-A J_C, T_y forms, maximal or rising-maximal points): frontier
  §4 and §2c.

## Hard constraints

- **Sharpness on this branch:**
  - HU_0 alone kills every statement here (runs 4, 15);
  - XE without HU_0 kills CGS⊤ (run 35);
  - HU_0 + XE kills the hub statement at 2⁷ (run 39) and TopCore at 72;
  - HU_0 + XE + HT(d) kills TopCore at 2⁷, but not HubStage.
- **Design rules on file** (frontier §4): a proof must use the world beyond HU_0, and must not route through column-J
  arrows (§34.3z⁴¹⁵).
- **New:** a proof of TopCore must use HT at trace atoms other than the edge atoms and d. A proof of the hub statement
  must use HT at d. Under HU_0 every atom pin is at an atom F(⊥,B) ≤ u (`pin_eq_botImage`), so d is the first atom on
  the hub's descent.

## Formalization order

1. `UF431.lean` as is (compiles standalone; no sorry, no axioms beyond the standard three). In the repository, put it
   after JointDom.lean. Instantiate `uf_of_cycle_hu` as `jointAtom_sInf` is instantiated.
2. `c1World_of_hubStage` and `c1World_of_hubOrCore` in world form (Cyc = "a simple cycle with J_C = ⊤").
3. The lead's smallest cases: `hub_mem_two_of_pin` already covers the pinned case. Next, the case h(d) ≥ 2 (XDA
   vacuous): is u ∈ R_2 there for a structural reason? Samples only: d of height 2 occurs under HU_1 at 72 (run 26).
4. Then the unpinned case with d an atom, under HT(d).

## Expected report

One verdict per programme, in this taxonomy: proves / conditional lemma / normal form / new conjecture / collapses onto
X / restatement / refuted / untestable here / vacuous here.

- **Lead (HubStage_d).** Expected verdict: conditional lemma (payoff proved here) plus provisional. If the worker's
  independent encoding finds a counterexample: refuted, banked with h(u), h(d), the ascent length and the pinning
  columns of d. If it reduces to TopCore_tr or to HJDa: collapses onto that rung (not expected: TopCore fails where the
  lead holds).
- **P2 (CGS⊤_e).** Expected verdict: provisional (one encoding here). If PinU is proved: a conditional lemma (HubStage_d
  ⟹ CGS⊤_e).
- **P3.** Expected verdict: normal form.

## Frontier corrections

1. **TopJoin(2) is refuted by banked models** (frontier §2b line 281 and ladder line 596 list it [O]; §7 line 1100 says
   "under HU_1 still none found"). Each of the following is a simple cycle with J_C = ⊤, HU_1 and ⊤ ∉ R_2 (replayed by
   `chk431.py`): s423_ajd_hu1_k2_U7R3, s423_goa_hu1_k2_U7R5, s423_hc2_hu1_k2_U7R5, s423_hca_hu1_k2_U7R5,
   s423_hja_hu1_k2_U7R5, s425_hj2a_hu1_k2_U7R5, s425_hj2a_hu1_k2_U7R5_b, s428_auat_hu1_k2_U7R3. Copy:
   `cex/topjoin_hu1_k2_U7R3.json`. The arrow `pStage2_of_topJoin` is dead.
2. **UStage2⊤(2) "NO ROOM ON ANY CORPUS" is stale** (line 282, ladder line 595). The same models give it room on 72 and
   128, and it holds under HU_1 in E1 at 72, 96 and all five 2⁷ cubes, and in E2 at 72, with power (mutant BU-only
   fails at 72). With UF it now implies C1 (world) on the branch (`c1World_of_hubStage`).
3. **UF is proved** (`uf_of_cycle`, `uf_of_cycle_hu` in brief431/UF431.lean; world instantiation as for
   `jointAtom_sInf`). Ladder line 656: [O, 2 enc] → [P].
4. **TopCore_tr = TopCore under HU_1 on the corpus** (Ladder audit (a)). Ladder line 654 should say so, and §8's
   "weaker than HU_1" reading is empty on distributive lattices.
5. **"No row of C lies in U"** (§8, listed as a sample) is a theorem. F(c,⊤) = ⊤ makes the row-c descent constant at
   ⊤ (h(⊤) = 7 > 3), so λ_c would not exist.
6. **"Row ⊥ descends ⊤ → u → atom → ⊥"** (§8, samples) is false in general: d = F(⊥,u) has height 2 in an HU_1 model
   and height 3 in an HU_0 model at 72 (runs 26–27, models `runs/m_D1N_*.json`).
7. **The normal form of TopCore** (`topCore_iff_cover_hub`) and **s_C ∈ U under XE alone** (`top_le_of_atoms_le`)
   are new [P] entries for §2a.
8. **New refutations to bank:** HubStage_e (4 cubes), HubOrCore and TopCore_XD (A24, B′), TopCore_d (B′), CGS⊤ under
   XE alone (96), EA / TA / HA / BHA (stored models). All in `cex/` or replayed from the bank by `anat431.py`.
9. **On J_C = ⊤ the branch target is CycleGfpStage(2) = "U ∩ R_2 ≠ ∅"** (Ladder audit (e)). TopCore is only its
   a-route half. The frontier's §8 NEXT names TopCore as the branch target. It should name CGS⊤, with TopCore and
   UStage2⊤ as its two proved-payoff halves.
