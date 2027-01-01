# Brief run 69 (brief428): canonical certificate columns fail off J_C = ⊤; TY and TopCore

## 1. Repository and pin

kaol/mordor at `/home/user/mordor`, commit **d99995e** ("§34.3z⁴²⁷ direct round on HDX: second encoding (bk427), HDX holds
72-128 in two encodings with power; HXM refuted; cga_of_hingeCoverD_rise"). Checked with `git log --oneline -1`; the working
tree was clean. Nothing outside `experiments/amalgamation/brief428/` was written.

## 2. Mission

Stop choosing a certificate before checking it. The z-choice was removed by making the predicate monotone, and both
canonical certificate columns still fail off J_C = ⊤. The remaining step is split in two: TopCore on J_C = ⊤, and TY, the
y-dependent column, on both branches.

## 3. Frontier (checked at source)

**Definitions (k = 2).**
- h is height.
- λ_q is the first point of height ≤ 3 on (F q)^i ⊤.
- Rows are the height-2 points q < λ_q.
- There is an edge b0 → b1 iff b1 ≠ b0, b1 ≤ λ_b0 and λ_b1 ≠ λ_b0.
- C = c_0 → … → c_{N−1} → c_0 is a simple cycle, with edge atoms m_i = c_i ⊓ c_{i+1}.
- J_C = ⋁ λ_{c_i}. This equals ⋁ c_i for every cycle (`line_eq_succ_sup`, CycleAtom.lean), not only on banked models.
- a(x) = gfp F(x,·).
- R_0 = ↓⊥ and R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j)) (`Rk`, Orbit.lean; `Rk_succ`).
- HU_1 = `HU F H 2 1` (StageNB.lean:103).
- T_y is the least F(y,·)-prefixed point ≥ J_C ⊔ y.
- m is dominated at y iff m ⊔ F(m,T_y) ≤ F(y,T_y).
- C1 world = HU_1 ∧ R_3 tight.

**New objects (this brief).**
- T* = `jointBound F c L` is the least w ≥ J_C with F(m_i,w) ≤ w for every i. This is the bound `jointAtom_gfp` constructs.
- G = F(·,⊤).

**Established results used.**
- `cga_of_hingeCoverD`, `cga_of_hingeCoverD_rise`, `hingeCoverD_gfp`, `hingeCoverT_gfp`, `diag_of_rise`, `dom_of_le`,
  `dom_of_le_rise`, `le_sInf_prefixed`, `c1World_of_hingeCoverD_land` (HingeDom.lean).
- `jointAtom_gfp`, `landing_closed`, `hingeCoverX_gfp`, `c1World_of_hingeCoverX_land` (HingeCover.lean).
- `c1World_of_cycleGfpStage`, `edgeAtom_mem_one`, `someRow_mem_one`, `line_eq_succ_sup`, `cycleAtom_gfp(_dom)`
  (CycleAtom.lean).
- `hingeK_U` (HingeRegion.lean:95), `mem_succ_of_a` (SideEntry.lean:30), `land_capture_row` (TightPoly.lean:32),
  `le_a` and `row_a` (Derived.lean).

**Open targets (unchanged).** HDX ⟹ HJDa ⟹ CycleGfpARoute(2) ⟹ CycleGfpStage(2) ⟹ C1 (world). HDX holds in two encodings
(enc426 and bk427) at 72, 84, 92, 96, gl_U7_R5_s5 and gl_U8_R6_s7. I checked the run times in §34.3z⁴²⁶–⁴²⁷ and the
`direct426/` and `direct427/` runs.txt files.

**Failure signature, recomputed.** I agree with the worker in part and disagree in part.
- Every rung since §420 fixes a certificate (z, then a column T) before checking a post-fixed inequality at that column:
  T_y for DomRoute, HJDa and HDX; J_C ⊔ y for HJ2; J_C for JBridge.
- Because the column moves with z, the predicate is not monotone in z. That is why every canonical z fails while the
  existential holds.
- **Inversion tried here:** make the column canonical. Then the predicate is monotone in z, so a witness exists iff one
  exists at a maximal flat point. This removes the z-choice entirely.
- **Result:** the z-choice was not the problem. Both canonical columns are refuted:
  - T* (JointDom) at 128;
  - J_C (JBridge-A) at 72, 96 and 128.
- Both refutations lie on the J_C ≠ ⊤ branch. A coatom J_C is enough.
- On J_C = ⊤ every column is ⊤ and all these rungs coincide (ladder audit).
- The sharpened signature: **the column, not the point, is what cannot be named canonically.** The only column that
  survives is the y-dependent T_y.

## 4. Ladder audit (placements re-derived from the cited lemmas)

- **A1. HDX ⟹ HJDa: confirmed.**
  - A cycle edge c_i → c_{i+1} is a full-graph edge with an atom meet.
  - Its lines are ≤ J_C ≤ T_y.
  - D1 comes from `diag_of_rise` with a(z) ≤ T_y (`le_sInf_prefixed`).
- **A2. The rest of the chain: confirmed.**
  - HJDa ⟹ CGA by `cga_of_hingeCoverD`.
  - CGA ⟹ CGS by `mem_succ_of_a`, since z ∈ R_1 gives a(z) ∈ R_2.
  - CGS ⟹ C1 (world) by `c1World_of_cycleGfpStage`, using two distinct height-3 lines (`hne`).
- **A3. New rung TY, strictly between HDX and CGA in placement.**
  - TY: some rising flat z, with y = a(z), has J_C ⊔ y ≤ F(y,T_y).
  - HDX ⟹ TY, by hand from cited lemmas:
    - y ≤ F(y,T_y) (`diag_of_rise`, `le_sInf_prefixed`).
    - For each dominated m_i, T_y is F(m_i,·)-prefixed, because F(m_i,T_y) ≤ F(y,T_y) ≤ T_y. The lines are ≤ J_C ≤ T_y,
      so `hingeK_U` gives c_{i+1} ≤ F(m_i,T_y) ⊔ m_i ≤ F(y,T_y). This is the same instantiation as in `jointAtom_gfp`'s
      `hcap`, with `hcl` from `landing_closed`.
    - So the HDX cover is ≤ F(y,T_y).
    - This is the step `hingeCoverD_gfp` performs. The Lean form `ty_of_hdx` is owed.
  - TY ⟹ CGA: `le_a_of_ty` (proved here, JointDom428.lean).
- **A4. Collapse at J_C = ⊤ (the main audit finding).**
  - If J_C = ⊤, then T_y = ⊤ = T*.
  - `top_le_a_iff` (proved here): ⊤ ≤ a(y) ⟺ ⊤ ≤ F(y,⊤).
  - Hence, on J_C = ⊤:
    - HDX ⟺ TY ⟺ some **rising maximal** flat z has F(a z,⊤) = ⊤.
    - HJDa ⟺ JointDom ⟺ JBridge-A ⟺ **TopCore**: some flat z has F(a(z),⊤) = ⊤.
  - Both directions hold: F(y,⊤) = ⊤ dominates every atom and makes the cover contain every c_{i+1}. Conversely, the cover
    gives ⊤ ≤ F(y,⊤) through the A3 argument.
  - So domination and the cover are idle on J_C = ⊤. The frontier states this collapse only for DomRoute (§3 ladder); it
    holds for HJDa and HDX too. 72 and 96 have J_C = ⊤ cycles; gen28 has none (vacuity run below).
- **A5. Pointless rungs.**
  - Exchange/union splits of an existential rung are restatement splits:
    - HDX ⟺ EX ∧ UnionCover.
    - TopCore ⟺ JUN⊤ ∧ DIR⊤, where JUN⊤ is ⋁_{z∈R_1} G(a z) = ⊤ and DIR⊤ says {G(a z)} has a greatest element.
  - Each half is implied by the rung, so searching a half cannot fail wherever the rung is UNSAT. The DIR⊤ run at 72
    (UNSAT) is an example: it carries no evidence.
  - Also pointless: every canonical-witness form (HDU/HDW refuted; JSW and JPW mutants fail on stored models) and every
    canonical-column form (refuted, §11).
- **A6. HJ2 branch unchanged.** CGS ⟹ HJ2 is still open.

## 5. Reuse

- `hingeK_U`, `line_eq_succ_sup`, `per_mul'`, `eq_of_le_of_height_ge`, `le_a`, `row_a`, `mem_succ_of_a`,
  `c1World_of_cycleGfpStage`, `diag_of_rise`, `le_sInf_prefixed`, `landing_closed`.
- **New, compiled, axioms only propext / Classical.choice / Quot.sound** (`experiments/amalgamation/brief428/JointDom428.lean`):

| Lemma | What it gives |
|---|---|
| `jointAtom_sInf` | `jointAtom_gfp` with its witness named `jointBound` |
| `jointDom_iff` | at a Φ-fixed column, T ≤ F s T ⟺ every F m_i T ≤ F s T |
| `cga_of_jointDom` | JointDom at a(z) ⟹ every line ≤ a(a z) |
| `jointDom_of_au_dir` | AU ∧ DIRU ⟹ JointDom (now dead: both halves refuted) |
| `c1World_of_jointPost` | ∃ z ∈ R_1, T ≥ two height-3 points, T ≤ F(a z,T) ⟹ C1 (world) |
| `le_a_of_ty` | TY payoff |
| `top_le_a_iff` | ⊤ ≤ a(y) ⟺ ⊤ ≤ F(y,⊤) |
| `c1World_of_topCore` | TopCore ⟹ C1 (world) |

- Compiled with `lake env lean experiments/amalgamation/brief428/JointDom428.lean`, with no errors.

## 6. Lead programme: TY, with its ⊤-face TopCore first

**Candidate lemma (conjectural).**
- **TY(2):** under HU_1, every simple cycle C has z ∈ R_1 with z ≤ a(z) such that, for y = a(z), J_C ⊔ y ≤ F(y, T_y).
- **TopCore(2)** is TY on J_C = ⊤ with the rising condition dropped: under HU_1, every simple cycle with J_C = ⊤ has
  z ∈ R_1 with F(a(z), ⊤) = ⊤.

**Conditional payoff (proved).**
- TY ⟹ J_C ≤ a(a z) (`le_a_of_ty`). Then a(z) ∈ R_2 (`mem_succ_of_a`) ⟹ CGS ⟹ C1 (world) (`c1World_of_cycleGfpStage`).
- TopCore ⟹ C1 (world) on J_C = ⊤ cycles (`c1World_of_topCore`).

**Placement.**
- HDX ⟹ TY ⟹ CGA (A3).
- On J_C = ⊤: TY ⟺ HDX ⟺ TopCore-rising-maximal (A4).
- TY is the certificate HDX builds, with the cover taken out of the target.

**Testability.** `needs direct proof`.
- TY and TopCore are implied by HDX, which is UNSAT in two encodings at 72–128. A search cannot fail there (silent by
  implication).
- The one informative run is a restatement test, TYS (owed): SAT = some rising flat z has J_C ≤ a(a z) but no rising flat z
  has TY.
  - UNSAT everywhere would make TY the rising-CGA target restated. Its only gain would then be the normal form.
  - SAT would place TY strictly between HDX and CGA.
- Samples only (57 stored models): TY holds on all; HDX-witnesses ⊆ TY-witnesses on all; the TY and CGA-rising witness
  sets differ on 2 (s426_hdw, b428_jpa_U7R3).

**Hypothesis world.** HU_1 plus a simple cycle, which has models on gen28, 72, 96 and 128. For TopCore, the J_C = ⊤ branch
has models at 72 (SAT 3.3 s) and none on gen28 (UNSAT 0.0 s).

**Counterexample anatomy.** A counterexample to TY or TopCore would refute HDX, so it must avoid every corpus already
decided. TopCore on the ⊤ branch needs J_C = ⊤, so it needs H ≤ N.

**Mode.** Signature inversion (canonical column), whose failure leaves TY; plus ladder audit (A4).

**Limit.** TY does not say which z. On the ⊤ branch it is the monotone existential "an up-set meets Max R_1", so the z-choice
survives there in its cleanest form.

**Decisive open step.** Prove TopCore:
- Under HU_1, a simple cycle with J_C = ⊤ forces a flat z with G(a(z)) = ⊤.
- `hingeK_U` at the prefixed column ⊤ gives ⊤ = ⋁_i (m_i ⊔ G(m_i)).
- The union of G-values over a(R_1) cannot come from the edge atoms: AU⊤ is refuted (b428_auat). It must come from rows or
  from the a-images themselves.
- In contradiction mode, assume every maximal flat z has G(a z) < ⊤. Because a∘a and G are monotone, this is a condition on
  the maximal flat points only. What it forces on rows is the question to answer.
- The room branch (J_C < ⊤) then needs TY with the column T_y. T* and J_C are both refuted there.

## 7. Other programmes

**P2. Exchange on the ⊤ branch (proof plan for TopCore).**
- *Candidate:* DIR⊤: the family {G(a z) : z ∈ R_1} has a greatest element. JUN⊤: ⋁_{z ∈ R_1} G(a z) = ⊤.
- *Payoff:* DIR⊤ ∧ JUN⊤ ⟹ TopCore. The max dominates the join. This is `jointDom_of_au_dir`-style and needs no
  distributivity.
- *Placement:* TopCore ⟹ both halves, so the pair is a restatement split (A5).
- *Probes:*
  - DIR⊤ at 72: UNSAT 19.3 s. This is implied by TopCore, so it is silent by implication.
  - The atom route to JUN⊤ (AU⊤) is refuted at 72 (SAT 11.4 s, `b428_auat_hu1_k2_U7R3`).
  - The room-branch DIRU is refuted at 128 (`b428_jsa_hu1_k2_U8R6`).
- *Open step:* a pairwise exchange. For flat z, z′, produce a flat z″ with G(a z) ⊔ G(a z′) ≤ G(a z″). Also a row-based
  union.
- *Status:* `restatement` as a search target; kept only as a proof plan.

**P3. Non-distributive test of HDX, HJDa and TY.**
- *Status:* `untestable here`. Both encoders and enc428 are JI-mask encoders.
- `lib428.py` already computes joins and meets as least bounds over arbitrary set families, with height as the longest
  chain. It can therefore replay any non-distributive model.
- *Encoding owed:*
  - v[x][y][u] ⟺ u ≤ F(x,y) for every element u. Down-closed, closed under pairwise joins, ⊥ in. Monotone along covers
    in x and y.
  - pf[x][w] = v[x][w][w], and ga[x][y] ⟺ ∨_{w ≥ y} pf[x][w]. This is valid in any complete lattice, since the gfp is
    post-fixed.
  - Stages as in enc417.
  - Lines by a one-hot descent.
  - T_y exact: as the meet of candidates, written with explicit meet tables.
- *Corpus:* gen410 lattices of size ≥ 40 whose height and width admit a 6-cycle.
- *Mutant:* HDF.

## 8. Probe scripts

- **`probes/enc428.py`**
  - A copy of `direct426/enc426.py`, with import paths moved to `brief428/probes`.
  - JI-mask order encoding, with every F exact by Birkhoff and stages exact. SC = one simple cycle.
  - New columns:
    - JointDom family. T* is encoded exactly: candS[w] ⟺ J ≤ w ∧ ∀ edge atoms F(m,w) ≤ w; ts[p] ⟺ p ≤ meet of the
      candidates; eqS[e] ⟺ T* = e.
    - `JSA`: SAT = no **rising** flat z has T* ≤ F(a z,T*). The encoding restricts to y = a(z) ≥ z, so UNSAT proves the
      rising form and hence the plain form. `JSR` (y ∈ R_2), `JSF` (flat-y mutant), `JSW` (some maximal rising flat z fails;
      mutant), `JUN` (union over rising flat z).
    - `AUR`, `AUA`, `AUM`: edge atoms below a rising flat z, below some a(z), below a(m) (mutant).
    - `DIRU`: the family F(a z,T*) has no greatest element.
    - JBridge-A family with J_C exact: `JPA` (no flat z has J_C ≤ F(a z,J_C)), `JPF` (= JBridge, mutant), `JPW`.
    - Flag `JTOP`: J_C = ⊤.
  - Every SAT model is replayed by vrf416/vrf405 and by lib428.
  - Two tester bugs were caught by replay and fixed before any counted run:
    - DIRU first restricted a(z) ≥ z (replay FAIL on gen28);
    - JSW's selector lacked the rising condition (replay FAIL).
  - The model from the first DIRU encoding is kept as `runs/g28_DIRU_firstencoding_replayFAIL.json`.
- **`probes/lib428.py`, `probes/vrf428.py`**
  - The brief's own brute force, written from the statements. It shares no code with the encoders or with vrf4xx, and it
    handles non-distributive lattices.
  - Columns: JSA/JSAR/JSR/JSF/JSW/JSWR/JDA/JUN/JUNR/AU/AUA/AUR/AUM/DIRU/DIRT/JPA/JPF/JPW/JPR2/HDX/CGS/PHI.
  - The landing map is computed only when the descent reaches height ≤ 3. Without that fix, stuck descents produced false
    2-cycles.
- **Bank replay** (free): lib428 over all of `bank/*.json`. It found 50 HU_1 simple-cycle models, plus the brief's new
  models.

**Report lines.** Hypothesis models are witnessed by the SAT runs named. Runs marked † count against the 5-run budget; runs
marked E are extra runs (§13).

```
JSA (JointDom, rising) | gen28, 72†, 96†, 128† (exact); bank replay | ∃ rising flat z: T* ≤ F(a z,T*); SAT = none
  gen28:  models yes | UNSAT 0.4 s | JSF UNSAT (silent), JSW SAT (replay ok)
  72:     models yes | UNSAT 18.4 s | JSF SAT 4.2 s (replay ok)                          -> held with power at 72
  96:     models yes | UNSAT 305.6 s | JPA SAT (E)                                        -> held
  128:    models yes | SAT 138.4 s: J_C coatom, T* = ⊤, no flat z has a(a z)=⊤           -> REFUTED (b428_jsa_hu1_k2_U8R6)
  bank:   50/50 hold; JSW fails 22, JSWR 7, JSF 20
JPA (JBridge-A) | gen28, 72E, 96E, 128E (exact) | ∃ flat z: J_C ≤ F(a z,J_C); SAT = none
  gen28 UNSAT 0.5 s (JPW SAT, JPF UNSAT); 72 SAT 14.5 s, 96 SAT 54.6 s, 128 SAT 51.8 s    -> REFUTED (b428_jpa_*)
  JPR2 (y ∈ R_2) also false in all three (stored-model check)
AUR | gen28, 72† (exact) | every edge atom ≤ a rising flat z; SAT = some atom not
  gen28 UNSAT 0.4 s (AUM SAT); 72 SAT 6.6 s                                              -> REFUTED (b428_aur_hu1_k2_U7R3)
AU (AUA) | gen28, 72E (exact) | every edge atom ≤ a(z), z flat; SAT = some atom not
  gen28 UNSAT 0.5 s; 72 SAT 7.6 s                                                        -> REFUTED (b428_aua_hu1_k2_U7R3)
AU⊤ | 72E (exact, JTOP) | as AU on J_C = ⊤
  72 SAT 11.4 s                                                                          -> REFUTED (b428_auat_hu1_k2_U7R3)
DIRU | gen28 (exact); 128 stored | greatest F(a z,T*); SAT = none
  gen28 UNSAT 0.6 s (no-world SAT); 128 false in b428_jsa                                 -> REFUTED (room branch)
DIR⊤ | 72E (exact, JTOP) | as DIRU on J_C = ⊤
  72 UNSAT 19.3 s; implied by TopCore ⟸ HDX                                              -> silent by implication
TY | samples only (57 stored models) | ∃ rising flat z: J_C ⊔ a z ≤ F(a z,T_{a z})
  57/57 hold; witness set ≠ CGA-rising on 2                                              -> silent (implied by HDX)
TopCore | 72 vacuity (exact) + stored | J_C = ⊤: ∃ flat z, F(a z,⊤) = ⊤
  J=⊤ models at 72 (SAT 3.3 s), none on gen28 (UNSAT 0.0 s); 18/18 stored J=⊤ hold;
  mutants on stored 72 models: flat form fails (s420_cyclegfpflat_hu1_k2_U7R3),
  canonical witness fails (s420_atomjoinstage_hu1_k2_U7R3)                               -> silent by implication (HDX)
no-world sanity (gen28, SC only): JSA, AUR, AUA, DIRU, JPA all SAT with replay ok, so the columns can fail.
```

Every refuting model is stored in `cex/` with fields sets, F, k, S, sigma, statement and source, and was checked with
`probes/vrf428.py`. All seven have HU_1 true and R_3 not tight, with HDX and CGS true.

## 9. Pushes owed

- TY:
  - the TYS restatement run at 72, 96 and 128;
  - a second encoding of TY: a bk427 copy with exact T_y, reusing its HJDX machinery;
  - Lean `ty_of_hdx`.
- TopCore: a proof only. Search is implied.
- P3: the element encoding, run on gen410 at size ≥ 40.

## 10. Hard constraints and design rules

- Aim at R_{k+1}, use an entry clause of `tight_succ_iff`, and run every rung on gl_U7_R3_s4 (frontier §4).
- Any certificate-column statement must be run off J_C = ⊤. At 72 and 96 JointDom held, and at 128 it fell, at the same
  room coordinate (J_C a coatom). Width or size matters here.
- Every column literal used in a universal clause must be exact. T*, J_C and T_y are exact in enc428 and enc426.
- The sharpness boundary is unchanged: without HU_1, every column fails on gen28.

## 11. Already failed (do not repeat)

- **From earlier rounds (frontier §2c and §3):** canonical witnesses; the every-(rising-)maximal forms HDU and HDW;
  every-atom domination; HXM; HJ2A/HJ2AT; DomRoute; the GOA, HCA and HC2 gap and cycle-edge covers; AtomJoinStage;
  CycleGfpFlat; CGBRoute; the named-position witnesses; the column-J cluster (JBridge, JoinPost, JoinStage₂, …) refuted at
  72 (§34.3z⁴¹⁵).
- **This brief:**
  - JointDom (T* column, rising or not): refuted at 128.
  - JBridge-A (J_C column on a(R_1)), and its R_2 form: refuted at 72, 96 and 128.
  - AUR: refuted at 72. AU: refuted at 72, on both branches.
  - DIRU on the room branch: refuted at 128.
  - The route AU ∧ DIRU ⟹ JointDom (`jointDom_of_au_dir`) is dead.
  - Samples only, not tested: JSA ∨ JPA held in every model seen.

## 12. Formalization order

1. `ty_of_hdx` (A3): HDX data ⟹ J_C ⊔ y ≤ F(y,T_y). Its pieces are already in HingeDom.lean.
2. The A4 collapse lemmas: HDX on J_C = ⊤ ⟺ TopCore-rising-maximal, using `top_le_a_iff`.
3. TopCore in the smallest cases: N = 2, N = 3, and R_1 with one maximal point. With one maximal flat point z₀, TopCore
   asks whether G(a z₀) = ⊤.
4. Then TY on the room branch.

No sorry, no new axioms.

## 13. Runs used

- **Budget runs (5):** JSA@72, JSF@72, AUR@72, JSA@96, JSA@128.
- **Extra runs (6), listed as required:** JPA@72, JPA@96, JPA@128, AUA@72, AUA+JTOP@72, DIRU+JTOP@72. Each took under 60 s.
- **Free:** gen28 runs, vacuity runs, bank and stored-model replays.
- No run is left in the background.

## 14. Expected report (one verdict per programme)

| Programme | Expected verdict |
|---|---|
| Lead TY / TopCore | `normal form` (ty_of_hdx, le_a_of_ty, A4 collapse); then `restatement` or `new conjecture` by TYS; TopCore `proves` / `conditional lemma` if the exchange is found |
| P2 ⊤-exchange | `restatement` unless a pairwise exchange lemma is proved |
| P3 non-distributive | `untestable here` until the element encoding exists |
| JointDom, JBridge-A, AU, AUR, DIRU | `refuted` (banked, coordinates in §8) |

## 15. Frontier corrections

1. **§3 ladder.** Annotate HJDa and HDX "collapse at J_C = ⊤ onto TopCore (F(a z,⊤) = ⊤)". At present this is said only for
   DomRoute. Add TY between HDX and CGA.
2. **§2b.** The table has no rows for HJDa and HDX. They appear only in the ladder (lines 648–650) and in §8. Add them.
3. **§3 line 828.** The "Current open rungs (§34.3z⁴⁰¹)" paragraph is stale: it lists only C1 (world), StageTight, EntryC1,
   AHC1 and EdgeJoinStage. Delete it (snapshot rule).
4. **§1 / commission.** J_C = ⋁ c_i is a theorem for every cycle (`line_eq_succ_sup`), not an observation on banked models.
5. **Room vector.** Add the J_C = ⊤ / J_C < ⊤ split and h(T_cert) − h(J_C) for certificate-column statements. JointDom
   survives J_C coatoms at 72 and 96 and fails on one at 128, so lattice size or width is a separate dimension there.
6. **Vacuity map.** gen28 has no HU_1 simple cycle with J_C = ⊤ (enc428 HU1+SC+JTOP UNSAT). 72 has one (SAT 3.3 s).
7. **§2c / bank.** Add `b428_jsa_hu1_k2_U8R6`, `b428_jpa_hu1_k2_U7R3`, `b428_jpa_hu1_k2_U7R8`, `b428_jpa_hu1_k2_U8R6`,
   `b428_aur_hu1_k2_U7R3`, `b428_aua_hu1_k2_U7R3` and `b428_auat_hu1_k2_U7R3`, from `brief428/cex/`.
8. **§4 signature.** Widen it from "pick z" to "pick the column". The monotone (canonical-column) versions have no
   z-choice and still fail off J_C = ⊤.
