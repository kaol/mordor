# Brief run 67 (outside briefer): certify the cycle's gfp by the hinge's own action, not by the witness's position

## Repository and pin

kaol/mordor at `/home/user/mordor`, commit `f91956d` ("§34.3z⁴²² direct round naming the CycleGfpARoute witness…").
Checked with `git -C /home/user/mordor log --oneline -1`. Nothing outside `experiments/amalgamation/brief423/` was written.

## Mission

Stop naming the witness z by where it sits relative to the cycle. Certify J_C ≤ a(y) by the **hinge's action**: the
row pairs whose atom lies below y, and whose lines lie below J_C ⊔ y, push their target rows into F(y, T) at the least
F(y,·)-prefixed T. Once those targets with y cover J_C, `hingeCoverX_gfp` (proved here) gives J_C ≤ a(y).

## Frontier (checked at source)

**Definitions** (k = 2; frontier §1; CycleAtom.lean). h = height. λ_q is the first element of height ≤ 3 on (F q)^i ⊤.
A row is a height-2 q < λ_q. The row graph has an edge c → e iff e ≠ c, e ≤ λ_c and λ_e ≠ λ_c. For a simple cycle
C = c_0 → … → c_{n−1} → c_0: lines λ_i = c_i ⊔ c_{i+1} (`line_eq_succ_sup`), edge atoms m_i = c_i ⊓ c_{i+1},
J_C = ⋁ λ_i and s_C = ⋁ m_i. a(x) = gfp F(x,·) (`a`, Derived.lean); b(y) = lfp F(·,y). Stages: R_0 = ↓⊥ and
R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j)) (`Rk`, Orbit.lean). HU_j (`HU F H k j`, StageNB.lean:103): every s with h(s) ≤ j
and every B ≥ s with h(B) ≥ 4 have F(s,B) ≰ s. Under HU_1 and a cycle, a(⊥) = ⊥ and R_1 = {y : F(⊥,y) = ⊥}. The C1 world
is HU_1 ∧ R_3 tight; C1 (world) says there is no cycle in that world.

**Established results used (proved, CycleAtom.lean unless noted):**
- `c1World_of_cycleGfpStage`: CycleGfpStage(2) ⟹ C1 (world).
- `cycleAtom_gfp_dom`, `cycleAtom_gfp`, `cycleAtom_gfp_dist`: J_C ≤ a(s) for every s ≥ s_C (HU_1, line closure, join-prime
  start). This uses `hingeK_U` (HingeRegion.lean) at each m_i.
- `edgeAtom_mem_one`, `someRow_mem_one`, `row_mem_one_of_atoms_ne`, `hingeTop_le_a_iff`.
- `mem_succ_of_a` (SideEntry.lean:30): z ∈ R_1 ⟹ a(z) ∈ R_2.

**Exact open targets** (frontier §2, ladder §3, §34.3z⁴²⁰–⁴²²), each under HU_1, for every simple cycle C:
- **CGS = CycleGfpStage(2):** some y ∈ R_2 with J_C ≤ a(y).
- **CGA = CycleGfpARoute(2):** some flat z with J_C ≤ a(z) or J_C ≤ a(a(z)).
- **FlatRowGfp(2):** CGA with c ≤ a(z) for a flat row c of C.
- **LineGfpRow(2):** CGA with λ_c ≤ a(z).

The frontier records these as holding in two encodings, with power, at 72, 96 and 128 (gl_U8_R6_s7). gl_U7_R5_s5 (128,
H 7, width 35) is undecided for CGS. Every gl_* lattice is distributive (frontier §7). Non-distributive lattices were not
touched here.

## Failure signature (recomputed)

Agreed with the worker, and widened. Every refuted witness names z by position: a row, below or above a row, below s_C,
above edge atoms. Every proved cycle lemma, in turn, argues from **atoms below one row value s**, the hinge applied at
m_i ≤ s:
- `cycleAtom_gfp` needs all m_i ≤ s;
- the domination form needs F(m_i, T_s) ≤ F(s, T_s).

This brief's first three candidates kept the second half of that shape. They used gap ≤ 1 at the cycle's atoms (GOA),
then the cycle's atom-entered rows (HCA, HC2). **All three are refuted at gl_U7_R5_s5.** The widened signature: *every
route certifies only through the cycle's own edges, and every diagonal hypothesis is y ≤ F(y,y).* The lead inverts both:
- the certificate ranges over **all row-graph edges** whose atom is below y and whose lines are below J_C ⊔ y;
- the diagonal hypothesis is weakened to **y ≤ F(y, J_C ⊔ y)**.

On the HC2 counterexample, the weaker diagonal alone already gives a witness (y = 40 there, height 3, cycle edges only).
The lead's own a(z) form (HJA) also fails at gl_U7_R5_s5. Taken together with GOA and HCA, a third shared assumption
falls: *the witness is a gfp a(z)*. The lead keeps y anywhere in R_2.

## Ladder audit

Each placement below is re-derived from the lemma it cites. ✔ = proved here in `GapOne423.lean`, compiled,
`#print axioms` = propext, Classical.choice, Quot.sound.

1. **CGS ⟹ C1 (world)**: `c1World_of_cycleGfpStage` (CycleAtom.lean). Correct.
2. **CGA ⟹ CGS.** For flat z: z ∈ R_1 ⊆ R_2, and a(z) ∈ R_2 by `mem_succ_of_a`. Correct.
3. **LineGfpRow ⟹ FlatRowGfp ⟹ RowGfp ⟹ CGA** is placed correctly: each is CGA plus one conjunct. But no proved lemma
   consumes the conjunct (c ≤ a(z), λ_c ≤ a(z)). As proof targets they are **strictly harder than CGA, with no
   leverage**. Keep them as anatomy, not as rungs to prove. The nearest consumer found here also fails: λ_c ≤ a(z) puts
   three consecutive atoms below a(z), which feeds HingeCover, and HCA is refuted (see 7).
4. **DomRoute (brief run 66 question 1)**: some flat z with DOM(z) or DOM(a(z)), where
   DOM(y) :⟺ ∀i F(m_i, T_y) ≤ F(y, T_y) and T_y = least F(y,·)-prefixed point ≥ J_C. Then DOM(y) ⟹ J_C ≤ a(y) by
   `cycleAtom_gfp_dom`, so DomRoute ⟹ CGA.
   - **On the branch J_C = ⊤ it collapses onto CGA.** There T_y = ⊤, and J_C ≤ a(y) ⟺ F(y,⊤) = ⊤, which makes DOM(y)
     trivially true. So DOM(y) ⟺ J_C ≤ a(y). The same holds for any certificate implied by J_C ≤ a(y).
   - It can carry content only where h(⊤) − h(J_C) ≥ 2. **72 and 96 have no such cycle** (vacuity below), so DomRoute's
     earlier support had no room.
   - **Refuted at 128 on that branch** (programme C).
5. **D2 = ARoute(2)** (`hingeTop_le_a_iff`, frontier §3): agreed, a restatement.
6. **New rungs, all ✔:**
   - CGS ⟸ HJ2 (`cgs_of_hingeCoverX`)
   - HJ2 ⟸ HC2: cycle edges are row-graph edges, their lines are ≤ J_C, and y ≤ F(y,y) ⟹ y ≤ F(y, J_C ⊔ y)
   - HC2 ⟹ CGS (`cgs_of_hingeCoverStage`)
   - HCA ⟹ CGA (`cga_of_hingeCover`)
   - GOA ⟹ HCA (`hcov_of_gapOne`)
   - GOA ⟹ CGA (`cga_of_gapOne`)
   - GOA ⟹ C1 (world) (`c1World_of_gapOneGfp`)
   - HC2 ⟹ C1 (world) (`c1World_of_hingeCoverStage`)
   - HJA ⟹ CGA (by `hingeCoverX_gfp` with y = a(z), because z ≤ a(z) gives y ≤ F(y,y) ≤ F(y, J_C ⊔ y))
7. **Refuted rungs** (GO2 = some y ∈ R_2 with y ≤ F(y,y) and gap ≤ 1):
   - GOA, HCA, HC2, GO2 and **HJA** at gl_U7_R5_s5 (every a(z)-form certificate tried);
   - DomRoute at gl_U8_R6_s7 on the J_C two-below-⊤ branch;
   - AJD (gap 0) at 72 and 96;
   - HCF and HJF (flat forms) at 72. These were expected: each implies CycleGfpFlat.
8. **Restatement risk for the lead.** Whether CGS ⟹ HJ2 is open. A SAT model of the HJ2 column is exactly a model of
   CGS ∧ ¬HJ2 (when its replay shows CGS); none has been found.

## Reuse

- **Lemmas:**
  - `hingeK_U`, `hingeTop` (HingeRegion.lean)
  - `cycleAtom_gfp_dom`, `cycleAtom_gfp_dist`, `c1World_of_cycleGfpStage`, `line_eq_succ_sup`, `per_mul'`,
    `edgeAtom_mem_one`, `someRow_mem_one` (CycleAtom.lean)
  - `le_a`, `row_a` (Derived.lean)
  - `mem_succ_of_a` (SideEntry.lean)
  - `eq_of_le_of_height_ge`, `le_a_of_upper` (LateParent.lean)
  - `height_strictMono` (GapPotential.lean)
  - `HU` (StageNB.lean), `Rk` (Orbit.lean)
- **New here** (`experiments/amalgamation/brief423/GapOne423.lean`, namespace `Mordor.OrbitHeight`, 13 declarations,
  no sorry): `sup_eq_of_atoms_out_in`, `gapOne_gfp`, `a_le_diag_of_le_a`, `cga_of_gapOne`, `c1World_of_gapOneGfp`,
  `hingeCover_gfp`, `hcov_of_gapOne`, `cga_of_hingeCover`, `cgs_of_hingeCoverStage`, `c1World_of_hingeCoverStage`,
  **`hingeCoverX_gfp`**, `cgs_of_hingeCoverX`, `jointAtom_gfp`.

## Lead programme: HingeCoverX at stage 2 (HJ2); its gfp form HJA is refuted

**Candidate lemma (conjectural), HingeCoverStage-X(2) = HJ2.** Let L be a finite lattice at level k = 2, and assume
HU_1. For every simple cycle C of rows there is y ∈ R_2 with
- (i) y ≤ F(y, J_C ⊔ y), and
- (ii) J_C ≤ cov_J(y) := y ⊔ ⋁{ b1 : b0 → b1 an edge of the **full** row graph, b0 ⊓ b1 an atom ≤ y,
  λ_{b0} ⊔ λ_{b1} ≤ J_C ⊔ y }.

**HJA** is the gfp form: some flat z with z ≤ a(z) and J_C ≤ cov_J(a(z)). HJA ⟹ HJ2, and HJA ⟹ CGA.
**HJA is refuted** at
gl_U7_R5_s5 (`cex/hja_refuted_hu1_k2_U7R5.json`: cycle length 8, J_C = ⊤; HJ2, CGA and CGS hold). The lead is therefore
the stage form only.

**Conditional payoff (proved, `hingeCoverX_gfp`, cycle-free).**
- Hypotheses: a row value y with y ≤ F(y, Jt ⊔ y), and any family of row pairs e : b0 e → b1 e with
  - atom s_e = b0 e ⊓ b1 e ≤ y;
  - lines L0 e ≥ b1 e (height 3) and L1 e ≥ b1 e (height ≤ 3), with ¬ L1 e ≤ L0 e;
  - both lines closed for F(s_e, ·) and both ≤ Jt ⊔ y.
- Conclusion: if every upper bound of y and of all b1 e is above Jt, then Jt ≤ a(y).
- Proof:
  1. Let T = least F(y,·)-prefixed point ≥ Jt ⊔ y, and G = F(y,T) ≥ F(y, Jt ⊔ y) ≥ y.
  2. For each e, F(s_e, T) ≤ G ≤ T, so T is F(s_e,·)-prefixed, and T ≥ L0 e ⊔ L1 e.
  3. `hingeK_U` gives b1 e ≤ F(s_e, T) ⊔ s_e ≤ G.
  4. So G ≥ Jt ⊔ y, and G is F(y,·)-prefixed. Hence T ≤ G = F(y,T), and Jt ≤ T ≤ a(y).

  There is no cycle, no join-prime start and no distributivity.
- With Jt = J_C and y ∈ R_2, `cgs_of_hingeCoverX` gives CGS, and `c1World_of_cycleGfpStage` gives C1 (world).
- The line-closure hypotheses are the same per-row hypothesis `cycleAtom_gfp` already carries, now for the rows of the
  edges used. See frontier correction 5.

**Placement.** HC2 ⟹ HJ2 ⟹ CGS ⟹ C1 (world). HCA ⟹ HJA ⟹ HJ2. HJA ⟹ CGA. GOA ⟹ HCA ⟹ HC2.

**Testability:** finitely refutable.

**Hypothesis world:** HU_1 with a simple cycle (the C1 counterexample branch with R_3 tightness dropped). It has models
on every corpus used here: AJD, HCF, HJF and GOA are SAT. It is not vacuous.

**Counterexample anatomy (what an HJ2 failure must contain).** Every y ∈ R_2 with y ≤ F(y, J_C ⊔ y) misses some
join-irreducible of J_C that lies under no hinge target of an atom below y. The known HC2 failure has the following
coordinates:
- cycle length 9;
- an edge atom repeated on 3 consecutive edges, so that atom escapes y on a run of three;
- J_C = ⊤ (H 7, width 35).

Room coordinates reached for HJ2:
- J_C = ⊤ and coatom at 72 and 96 (both with power);
- 84 and 92 (H 8; both host h(J_C) = 6 cycles): holds, silent (no mutant fails there);
- h(J_C) = H − 2 at 128 (gl_U8_R6_s7, flag JH6): holds with power;
- unrestricted at gl_U8_R6_s7 (128, H 8, width 30): holds with power;
- width 35, cycle lengths 8–9 at gl_U7_R5_s5: **undecided** (stopped at the stated 90-minute cap).

**Mode:** signature inversion (certificate by action; any edges; weaker diagonal).

**Limit:** HJ2 is stage-level. It names neither y nor the edges. A proof must produce y ∈ R_2 together with the covering
family.

**Decisive open step: an exchange/saturation lemma.** For y ∈ R_2 with y ≤ F(y, J_C ⊔ y) and J_C ≰ cov_J(y), there must
be y′ ∈ R_2 with the same diagonal property and cov_J(y′) > cov_J(y). Finiteness then gives HJ2. The natural candidates
are:
- y′ = y ⊔ (the missing atom's flat row);
- y′ = a(y ⊓ flat) via `mem_succ_of_a`;
- y′ through b⁻¹(R_1). On the five 128 counterexamples (samples only) every HJ2 witness is non-flat with height ≥ 3.
  In three of the five, most witnesses lie below no a(z) for flat z, only below a b-route point w (F(x,w) ≤ x for a
  flat x): 12/19, 10/13 and 7/11. So the exchange must use both routes of R_2, although the b-route alone is refuted
  for J_C ≤ a(y) (CycleGfpBRoute).

None of these is tested.

**Status (probe report lines below):** holds with power at 72, 96 and 128 gl_U8_R6_s7 (unrestricted, and on its room
branch h(J_C) = H − 2); holds, silent, at 84 and 92; **undecided at gl_U7_R5_s5**, the lattice where GOA, HCA, HC2 and
HJA fail. This is `provisional` in one encoding (bk423); the worker's second encoding and gl_U7_R5_s5 are owed.

## Other programmes

### B. GapOne / HingeCover on the cycle's own edges: conditional lemmas proved, statements refuted

- **Candidates:**
  - **GOA:** a flat z with z ≤ a(z) whose gfp misses no two cyclically consecutive edge atoms.
  - **HCA:** a flat z ≤ a(z) with J_C ≤ a(z) ⊔ ⋁{c_{i+1} : m_i ≤ a(z)}.
  - **HC2:** the same for y ∈ R_2 with y ≤ F(y,y).
- **Payoff:** proved as `gapOne_gfp` (no join-prime start, no distributivity: a split row is the join of its two edge
  atoms by height), `hingeCover_gfp`, and the C1 (world) wrappers.
- **Verdict:** conditional lemma (proved) + refuted. All three hold at 72 and GOA also at 96. All three **fail at
  gl_U7_R5_s5**, where CGS and CGA hold in every refuting model (replayed).
- **What fails:** a repeated edge atom (a carried run of length 3) escapes y, so no atom-entered cycle row reaches that
  atom.

### C. DomRoute audit: collapses onto CGA at J_C = ⊤; refuted where there is room above J_C

- DOM(y) as in ladder item 4. DMA := some flat z with DOM(z) or DOM(a(z)). DMZ := some flat z with DOM(z), the mutant;
  it implies CycleGfpFlat.
- **Room:** at 72 and 96 every HU_1 simple cycle has h(J_C) ≥ H − 1, so T_y ∈ {J_C, ⊤}.
- **Refuting model** (gl_U8_R6_s7, h(J_C) = 6, H = 8; `cex/dma_refuted_hu1_jh6_k2_U8R6.json`):
  - T_y = 122 sits strictly between J_C = 113 and ⊤;
  - the edge atom 4 has F(4, T) = 119, which escapes F(y, T) = 122;
  - every CGA witness fails domination;
  - CGA and CGS hold.
- **Verdict:** collapses onto CGA (J_C = ⊤ branch) + refuted (room branch). Domination is not the route. The NEXT
  section's "input: `cycleAtom_gfp_dom`" should be retired.

### D. Joint-atom row (normal form, proved)

- `jointAtom_gfp`: Φ_C(T) = ⨆_i F(m_i, T) has its least prefixed point T_ψ above the lines as a fixed point. Any s with
  F(m_i, T_ψ) ≤ F(s, T_ψ) for all i has T_ψ ≤ a(s).
- With s ≥ s_C this gives `cycleAtom_gfp` (since T_ψ ≥ J_C). So it is a common generalization: domination at one
  column T_ψ, which does not depend on s, rather than at T_s.
- In the DomRoute counterexample T_ψ = ⊤. That is why domination at T_y fails there.
- **Verdict:** normal form. It is not probed as a route: on the J_C = ⊤ branch it collapses onto CGA, as in item 4.

## Probe scripts

All are in `brief423/probes/`. `bk423.py` is a copy of `direct422/bk422b.py` (fast Birkhoff encoding, stages forced from
below, forced simple cycle) with new columns. Every new literal used under negation is forced TRUE whenever its property
really holds:
- `za`, `ina`, `inP`, `inx`: from post-fixed points;
- `pre(y)`: from the equality J_C ⊔ y = e and y ≤ F(y,e);
- `eg(b0,b1)` (real row-graph edge): from the landing variables, with escape literals eqR and eqL that **imply** their
  condition. This was a bug in the first version, caught by a REPLAY FAIL on gen28 and fixed.
- `li(b,y)` (λ_b ≤ J_C ⊔ y): via `w(b,q) → Lm(b,q) ∧ ¬Jb(q)`;
- `eqA(z,y)`: exactly y = a(z).

Each SAT result is replayed by `vrf423.py` (independent brute force on `lib423.py`: order-based meets and joins, so it
also works for non-distributive input; Kleene gfp; exact stages) and by brief420's `vrf420.py`.

| column | SAT means |
|---|---|
| GOA | every flat z with z ≤ a(z) has two consecutive edge atoms ≰ a(z) |
| AJD (mutant, gap 0) | every such z misses an edge atom |
| GO2 / GOF | y ∈ R_2 / flat y with y ≤ F(y,y), gap ≤ 1 fails |
| HCA / HC2 / HCF | the cycle-edge hinge cover fails for a(z) / for y ∈ R_2 diagonal / for flat y diagonal |
| HJ2 / HJA / HJF | cov_J fails for every y ∈ R_2 with y ≤ F(y, J_C ⊔ y) / for every a(z), z flat ≤ a(z) / for every flat y |
| DMA / DMZ | DomRoute fails / flat domination fails |
| SC0 + JHd | an HU_1 simple cycle with h(J_C) ≤ d exists (vacuity/room) |

Other scripts:
- `hc423.py`, `hc423b.py`, `hcj423.py`, `hct423.py`, `gap423.py`, `gap423b.py`, `anat423.py`, `anat423b.py` are SAMPLES
  ONLY: stored models in `runs/models_in.json`, simple cycles of length ≤ 8 or 9. Each asserts the relevant lemma on every
  y; no assert ever fired.
- `vrf423.py file…` checks any stored model.

Example: `cd brief423/runs && python3 ../probes/bk423.py gl_U7_R3_s4.json HJ2 HU1 out.json`, or with `FIX=model.json`
to fix F (bank replay).

### Report lines (exact unless marked)

```
HJ2 (lead) | gl_U7_R3_s4 72 exact | ∀C ∃y∈R_2 [y ≤ F(y,J⊔y) ∧ J ≤ cov_J(y)]; SAT = a cycle with no such y
  HU_1-cycle models: yes (HJF/AJD SAT) | candidate: UNSAT 45.1 s | mutant HJF (flat): SAT 5.8 s, replayed -> holds with power
HJ2 | gl_U7_R8_s8 96 exact | same
  candidate: UNSAT 514.7 s | mutant HJF fails on banked s420_atomjoinstage_hu1_k2_U7R8 (FIX SAT 0.9 s) -> holds with power
HJ2 | gl_U8_R3_s2 84 exact | same | candidate UNSAT 566.3 s | no mutant failure known at 84 (CycleGfpFlat holds there) -> silent
HJ2 | gl_U8_R5_s6 92 exact | same | candidate UNSAT 473.0 s | likewise -> silent
HJ2 | gl_U8_R6_s7 128, HU1+JH6 (h(J_C) ≤ H−2, the room branch) exact | same
  hypothesis models: SC0+JH6 SAT 51.8 s | candidate UNSAT 1414.2 s | mutants: DMA (refuted relative) SAT 980.2 s by search,
  DMZ SAT 360.0 s, HJF FIX SAT 2.1 s on the banked dma cex (h(J_C)=6) -> holds with power
HJ2 | gl_U8_R6_s7 128 exact (unrestricted) | same | candidate UNSAT 2763.9 s | mutant HJF FIX SAT 2.2 s on banked
  s420_cyclegfpflat_hu1_k2_U8R6 -> holds with power
HJ2 | gl_U7_R5_s5 128 exact | same | stopped unfinished at the stated 90-minute cap (no result) -> undecided
HJA | gl_U7_R5_s5 128 exact | ∀C ∃ flat z ≤ a(z) with J ≤ cov_J(a(z)) | SAT 821.5 s, replayed (HJA False; HJ2, CGA, CGS True) -> REFUTED
HJ2/HJA bank replay (FIX) | goa/hca/hc2 cex (U7R5), dma cex (U8R6), s420_atomjoinstage U7R8, s420_cyclegfpflat U8R6
  HJ2 / HJA UNSAT on every one (1.8–8.3 s); HJF SAT where brute force says HJF fails (ajd cex, hc2 cex, both s420 models)
GOA | 72 exact | candidate UNSAT 27.7 s | mutant AJD: FIX SAT 0.4 s on s420_atomjoinstage U7R3, search SAT 14.4 s -> holds with power
GOA | 96 exact | candidate UNSAT 400.8 s | mutant AJD: FIX SAT 1.2 s on s420_atomjoinstage U7R8 -> holds with power
GOA | gl_U7_R5_s5 128 exact | candidate SAT 283.2 s, replayed (GOA False, GO2 False, CGA/CGS True) -> REFUTED
GOA | gl_U8_R6_s7 128 | stopped unfinished after the U7R5 refutation (moot) -> no result
HCA | 72 exact | UNSAT 24.0 s | mutants AJD SAT 14.4 s, HCF SAT 3.8 s (search) -> holds with power
HCA | gl_U7_R5_s5 exact | SAT 265.0 s, replayed (HCA False, CGA True) -> REFUTED
HC2 | 72 exact | UNSAT 31.5 s | mutant HCF SAT 3.8 s -> holds with power
HC2 | gl_U7_R5_s5 exact | SAT 208.9 s, replayed (HC2 False, CGS True) -> REFUTED   (HCA, HC2 at 96: stopped, moot)
DMA (DomRoute) | 72 exact | UNSAT 103.2 s | mutant DMZ: FIX SAT on s420_cyclegfpflat U7R3 (1.4 s) -> holds with power, NO room (h(J) ≥ H−1)
DMA | gl_U8_R6_s7 HU1+JH6 exact | SAT 980.2 s, replayed (DOMA False, DOMZ False, CGA/CGS True, h(J)=6, H=8) -> REFUTED
DMZ | gl_U8_R6_s7 HU1+JH6 exact | SAT 360.0 s (mutant fails on the room branch)
vacuity/room (free) | SC0+HU1+JH5: 72 UNSAT 9.7 s, 96 UNSAT 53.0 s (no HU_1 simple cycle with h(J_C) ≤ 5 = H−2)
                    | SC0+HU1+JH6: gl_U8_R6_s7 SAT 51.8 s, gl_U8_R3_s2 (84) SAT 11.5 s, gl_U8_R5_s6 (92) SAT 25.7 s (h(J_C) = 6 = H−2)
gen28 (free) | GOA, AJD, GO2, HCA, HC2, HJ2, HJA, DMA, DMZ UNSAT; GOF, HCF SAT (replayed); HJF UNSAT after the fix
samples only | 88–92 stored HU_1 simple cycles: HJ2, HJA, HC2-on-short-cycles, DOMA hold on all; HJF fails 30/91; lemma asserts never fired
```

**Run accounting.** The budget was five exact runs on named lattices of ≥ 72 elements:
1. GOA at 72
2. GOA at 96
3. GOA at gl_U7_R5_s5
4. GOA at gl_U8_R6_s7 (stopped)
5. DMA at 72

The lead was refuted inside the budget, so I used **extra runs, all listed**:
- DMA on U8R6+JH6 and DMZ on U8R6+JH6;
- HCA at 72, AJD at 72, HCF at 72, HCA at U7R5, HCA at 96 (stopped);
- HC2 at 72, HC2 at U7R5, HC2 at 96 (stopped);
- HJ2 at 72, HJF at 72, HJ2 at 96, HJ2 at U7R5 (capped at 90 min, unfinished), HJA at U7R5, HJ2 on U8R6+JH6, HJ2 at 84,
  HJ2 at 92, HJ2 at U8R6 unrestricted.

These do not count against the budget: the vacuity runs, the gen28 runs and the FIX bank replays.

## Pushes owed (HJ2)

- 128 gl_U7_R5_s5 (width 35, cycle lengths 8–9): undecided after 90 min. This is the decisive push, because every
  sibling failed there. A cube split (bk423 takes `cube=`/`neg=` arguments, unused here) or the worker's encoding.
  UNSAT there would also decide CGS on gl_U7_R5_s5 (HJ2 ⟹ CGS);
- a mutant with power at 84 and 92 (the HJ2 runs there are silent);
- a non-distributive lattice: `bk423` is join-irreducible-bit based; `vrf423`/`lib423` are order based and usable for a
  brute-force check on gen410 models;
- an **independent second encoding** (the worker's): enc422b plus a cov_J column.

## Already failed (do not repeat)

- **Frontier list:** AtomJoinStage; CycleGfpFlat; CycleGfpBRoute; the named CGA witnesses (s422_*); the column-J
  cluster; the D2/ARoute family; the hinge-output localizations.
- **This brief:**
  - GOA (gap ≤ 1 at a(z)), GO2, HCA and HC2 (cycle-edge hinge cover), and HJA (full-graph cover at a(z)):
    `cex/goa_refuted…`, `cex/hca_refuted…`, `cex/hc2_refuted…`, `cex/hja_refuted…`, all at gl_U7_R5_s5;
  - DomRoute: `cex/dma_refuted…`, gl_U8_R6_s7;
  - AJD (gap 0), HCF, HJF (flat forms), DMZ: mutants, banked.
- Any certificate that uses only the cycle's own edges with the diagonal y ≤ F(y,y) is covered by the HC2 refutation.

## Hard constraints (sharpness and design rules)

- **CycleGfpFlat is false.** Every certificate at a flat y is refuted (HCF, HJF, GOF, DMZ). The witness must be in
  R_2 \ R_1, or be a(z).
- **s_C ∉ R_2 in general** (AtomJoinStage refuted). So no certificate may need every edge atom below y (AJD refuted).
- **Domination at T_y fails with room above J_C.** Statements must be checked on the h(J_C) = H − 2 branch, which only
  gl_U8_R6_s7 reaches among the corpora used here.
- **Cycles of length 9 with a carried atom run of 3 exist at width 35.** Cycle-local certificates fail there.
- **Every a(z)-form certificate tried fails at width 35** (GOA, HCA, HJA), while CGA holds in each refuting model. A
  certificate must be allowed to sit at any y ∈ R_2, including points reached only through the b-route.

## Formalization order

1. Audit lemmas, all done here and compiled: `hingeCoverX_gfp`, `cgs_of_hingeCoverX`, `jointAtom_gfp`, `hingeCover_gfp`,
   `hcov_of_gapOne`, `gapOne_gfp`, plus the `c1World_of_*` wrappers. The worker should port them into
   `lean/Mordor/CycleAtom.lean` or a new file, and add a `c1World_of_hingeCoverX` wrapper in the abstract-cycle form.
2. Discharge the line-closure hypotheses for arbitrary row pairs from the world (or name the lemma that does).
3. The exchange lemma (decisive step) on a finite lattice, then HJ2 ⟹ C1 (world).

## Expected report (one verdict per programme)

- **A HJ2:** proves | conditional lemma (payoff proved here) | new conjecture once pushed | refuted. (HJA: refuted.)
- **B GapOne/HingeCover:** conditional lemma + refuted (expected to stand).
- **C DomRoute:** collapses onto CGA (J_C = ⊤) + refuted (room branch).
- **D jointAtom_gfp:** normal form.

## Frontier corrections

1. **Missing room dimension: h(⊤) − h(J_C).** At 72 and 96 there is no HU_1 simple cycle with h(J_C) ≤ H − 2
   (UNSAT 9.7 s / 53.0 s). gl_U8_R6_s7 has one (SAT). DomRoute's support (brief run 66, 57/57 samples; DMA exact at 72)
   had no room. Add this dimension to the room vector and to the corpora table.
2. **Missing room dimensions: cycle length and carried-atom run length.** The gl_U7_R5_s5 refutations use simple cycles
   of length 9 with one edge atom on three consecutive edges. The sample enumerations used here stop at length 8, and the
   stored-model anatomy in §34.3z⁴²² does not record cycle length.
3. **gl_U7_R5_s5** is no longer only "owed". It hosts refutations of GOA, GO2, HCA, HC2 and HJA, and in each of those models
   CGS and CGA hold. CGS is still undecided there.
4. **DomRoute** is not "samples only". It holds at 72 (exact, no room), it collapses onto CGA on the J_C = ⊤ branch, and
   it is **refuted** at gl_U8_R6_s7 with h(J_C) = H − 2 (`cex/dma_refuted_hu1_jh6_k2_U8R6.json`). The NEXT section's
   "Inputs: `cycleAtom_gfp_dom` (domination form)" should be dropped.
5. **Line closure.** The frontier (§2 CycleAtomGfp row) says "under HU_1 and the line-closure hypothesis" but never
   states whether that hypothesis (`hcl` in CycleAtom.lean) holds for every row in the world, or which lemma supplies it.
   No tester checks it. On every stored model, `vrf423`'s lemma checks (`lemma_ok`, `hc_lemma_ok`, `hj_lemma_ok`) never
   failed; that is consistent with it holding there, but samples are not proof.
6. **Ladder §3:** mark RowGfp / FlatRowGfp / LineGfpRow as anatomy refinements of CGA, not rungs. No lemma consumes
   their extra conjunct (ladder audit item 3).
7. **Line 261 (CGS row):** its wording "mutant (y ∈ R_1) fails … on gl_U7_R5_s5" is consistent with the brief423 models.
   No change.

## Files written (all under `experiments/amalgamation/brief423/`)

- `brief.md` (this file).
- `GapOne423.lean` (13 declarations, compiled, axioms only propext / Classical.choice / Quot.sound).
- `probes/`:
  - `lib423.py`, `vrf423.py`, `bk423.py` (from direct422/bk422b.py);
  - `vrf405.py`, `vrf416.py` (copies from direct422);
  - samples scripts: `anat423.py`, `anat423b.py`, `gap423.py`, `gap423b.py`, `hc423.py`, `hc423b.py`, `hcj423.py`,
    `hct423.py`.
- `cex/`:
  - candidate refutations: `goa_refuted_hu1_k2_U7R5.json`, `hca_refuted_hu1_k2_U7R5.json`, `hja_refuted_hu1_k2_U7R5.json`,
    `hc2_refuted_hu1_k2_U7R5.json`, `dma_refuted_hu1_jh6_k2_U8R6.json`;
  - mutant refutations: `ajd_refuted_hu1_k2_U7R3.json`, `hcf_refuted_hu1_k2_U7R3.json`, `hjf_refuted_hu1_k2_U7R3.json`,
    `dmz_refuted_hu1_jh6_k2_U8R6.json`;
  - each contains sets, F, k, S and sigma, and each is checked by `probes/vrf423.py`.
- `runs/`: lattice copies, `r_*.txt` / `rx_*.txt` / `v_*.txt` run logs, `m_*.json` models, `fix_*.json`, `g28_*.json`.
