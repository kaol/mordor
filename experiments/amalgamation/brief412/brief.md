# Brief run 63 (brief412): HingeAllLow(2) and HingePJ(2) are false; the hub is RowFloor(2)

## 1. Repository and pin

- Repository `/home/user/mordor`, pinned at commit 9789621 ("§34.3z⁴¹¹ direct round: HingeJOut(2) is not local; J = ⊤
  branch of HingeOut-BJ_closed in Lean"). No tracked file was changed. Everything new is under
  `experiments/amalgamation/brief412/`.
- Lean 4.28.0 (`/opt/lean/lean-4.28.0-linux/bin`). `Desc412.lean` compiles with
  `cd lean && lake env lean ../experiments/amalgamation/brief412/Desc412.lean`. It has no `sorry`, no new axioms and
  no native_decide. `#print axioms` on its five top theorems gives only `[propext, Classical.choice, Quot.sound]`.

## 2. Mission

Close the J ≠ ⊤ branch of HingeOut-BJ_closed(2) (J ≤ b(J) under HU_0 ∧ HO, S closed) along a route that is not
already refuted. Brief run 62 picked HingeAllLow(2) ∧ HingePJ(2) for this; this run found that **both are false**
(56 elements, closed S, distributive, OAF, BJ true). The replacement route is **HingeJOut(2) ∧ RowFloor(2)**. Its
payoff is proved in Lean. RowFloor holds with power on three corpora, and HingeJOut(2) still holds everywhere tested.

## 3. Frontier

### 3.1 Results used (each checked at source)

| item | where (checked) |
|---|---|
| `hingeTop` (def) | `lean/Mordor/HingeRegion.lean:35` |
| `hingeTop_le`, `hingeTop_spec` | `lean/Mordor/QDom.lean:26,30` |
| `hingeK_U` | `HingeRegion.lean:95` |
| `hingeOut_iff_top`, `jout_of_low` | `DarkCycle.lean:29,39` |
| `noClosedCycle_of_hingeOut` | `DarkCycle.lean:54` |
| `p_le_of_prefixed` | `DarkCycle.lean:101` |
| `rows_le_of_jout_closed`, `lines_le_of_jout_closed` | `DarkCycle.lean:113,170` |
| `exists_atom_le_of_ne_bot`, `lines_le_of_hingeOut_closed`, `top_le_bTop_of_hingeOut_closed`, `le_bJ_of_hingeOut_closed` | `DarkGlue.lean:26,…,99,120` |
| `le_bJ_iff` | `ColumnBJ.lean:37` |
| `edge_meets_p_of_prefixed`, `exists_closed_subcycle` | `ColumnBJ.lean:63,97` |
| `eq_of_le_of_height_ge` | `LateParent.lean:4095` |

Facts from the frontier that were used and confirmed:
- frontier.md line 266 (§2b): HingeJOut(2), HingeAllLow(2) and HingePJ(2) hold with power in two encodings on gen28,
  gl_U8_R4_s3 and gl_U8_R2_s1. My R5 run and the frontier runs agree on those corpora.
- Line 267: HingeJOut is not local.
- Line 268: JOutClosed-BJ(2) is open.
- Lines 585–590: the ladder below HingeOut-BJ_closed.

### 3.2 Definitions (k = 2)

- **Rows and lines.** Rows q have height 2. λ_q = (F q)^[ix q] ⊤ has height 3, and λ_q = q ⊔ e for an S-successor e.
- **Edges.** p → c iff c ≤ λ_p and λ_c ≠ λ_p. An edge inside S with λ_c ≰ λ_p carries **items** (p, c, t), one for
  each atom t ≤ p ⊓ c.
- **J and b(J).** J = ⋁_{c∈S} λ_c. b(J) is the least prefixed point of F(·, J).
- **HU_0.** F(⊥, B) ≠ ⊥ whenever h(B) ≥ 4.
- **HO.** At every item, c ≤ F(t, T) ⊔ t for every F_t-prefixed T ≥ A := λ_p ⊔ λ_c. Equivalently, c ≤ F(t, U) ⊔ t at
  U = hingeTop F t λ_p λ_c (`hingeOut_iff_top`).
- **The three statements of brief run 62.**
  - JOut: c ≤ F(t, J) ⊔ t at every item.
  - AllLow: U ≤ J at every item.
  - PJ: F(⊥, J) ≤ J.
- **New in this run.**
  - **Descent of q:** d_0 = ⊤ > d_1 > … > d_m = λ_q, with d_{i+1} = F(q, d_i).
  - **F♯:** F♯(x, y) = ⋀{d_{i+1}(q) : q ∈ S, i < m_q, x ≤ q, y ≤ d_i(q)}.
  - **PHub:** every row of S has an atom below F(⊥, J).
  - **RowFloor(2):** for every c ∈ S there is some y ≤ J with h(y) ≥ 4 such that every atom a ≤ m(y) := ⋀_{atoms t} F(t, y)
    lies below c.
  - **EdgeCross, RowCross, AtomPJ, JPre, AOut:** defined in §9.

### 3.3 Exact open targets after this run

1. **HingeJOut(2)** at J ≠ ⊤ under HU_0 ∧ HO with S closed. It is unrefuted and holds with power on sm_U7_R2_s13
   (jo56: one-hot, UNSAT 738.2 s). That is the lattice where AllLow and PJ fail. The target J ≤ b(J) also holds there
   (bj56: UNSAT 1020.8 s).
2. **RowFloor(2)** under HU_0 ∧ HO with S closed. This is the new lead.
3. HingeAllLow(2) and HingePJ(2) are **refuted**. They are no longer targets. See §13.

## 4. Ladder audit

Each rung placement was re-derived:

- **HingeOut-BJ_closed ⟸ HingeAllLow ∧ HingePJ** [P `le_bJ_of_hingeOut_closed`]. The placement is correct, but both
  hypotheses are false: AllLow by `cex/b412_alllow_hu0ho_closed_k2_g56.json`, PJ by
  `cex/b412_pj_hu0ho_closed_k2_g56.json`. **The rung is pointless.** The theorem stays true, but its hypotheses
  can fail in the world while BJ still holds there.
- **HingeJOut ⟸ HingeAllLow** [P `jout_of_low`]. Correct, but its source is false, so **this rung is pointless too**.
  HingeJOut must be argued at items where U ≰ J. Such items exist: (14→9, t = 4) in the AllLow counterexample, where
  U = 54 is a coatom ≠ J = 51.
- **HingeOut-BJ_closed ⟸ HingeJOut ∧ HingePJ ∧ OAF** (frontier line 585). PJ enters `rows_le_of_jout_closed` only
  through its hub hypothesis `hhub`: every row has an atom below every column-J prefixed x. The frontier gets that hub
  from PJ via `edge_meets_p_of_prefixed`. PJ is false, but the hub is not. **Replace the PJ rung by PHub ⟸ RowFloor
  ∧ HU_0** (proved here: `phub_of_rowFloor`, `le_bJ_of_jout_phub`, `le_bJ_of_jout_rowFloor`).
- **OAF ⟸ HO** [P `noClosedCycle_of_hingeOut`]. Correct and needed.
- **JOutClosed-BJ(2)** (line 268: HU_0 ∧ JOut ∧ closed ⟹ BJ). This is now **implied in distributive lattices by
  RowFloor**: `le_bJ_of_jout_rowFloor` with OAF from HO. The two distributive facts remain hypotheses. RowFloor is
  the missing x-free step, so this rung is useful only through it.
- **The descent-crossing rungs** (EdgeCross ⟹ AllLow, RowCross ⟹ PJ) proposed at the start of this run are proved in
  Lean (`hingeTop_le_of_descCross`, `botJ_le_of_descCross`, `le_bJ_of_descCross_closed`), but their hypotheses are
  refuted (§9). **They are pointless.**
- **Smallest size for the open step.** Every failure of AllLow or PJ found so far is on sm_U7_R2_s13: n = 56,
  height 7, width 14, 5 atoms, distributive. gl_U8_R4_s3 (n 48, h 8, w 10) and gl_U8_R2_s1 (n 53, h 8, w 14) have
  none: frontier line 266 and my R5.

  In every refuting model, J is a coatom, and the first descent step of every row goes to a different coatom. So
  F♯(⊥, J) is the meet of the other coatoms, and that meet is not below J. The open step therefore needs room: J at
  height H − 1 with at least three other coatoms, and rows over five atoms.

## 5. Reuse (real names)

- **Lean.**
  - Glue: `lines_le_of_jout_closed` and `p_le_of_prefixed` (DarkCycle); `le_bJ_iff` (ColumnBJ);
    `exists_atom_le_of_ne_bot` (DarkGlue).
  - OAF: `noClosedCycle_of_hingeOut`.
  - Hinge tops: `hingeTop_le`, `hingeTop_spec` (QDom); `hingeOut_iff_top`.
  - Equal heights: `eq_of_le_of_height_ge`.
- **New in `brief412/Desc412.lean`** (all compiled):
  - `iterate_top_succ_le`, `iterate_top_antitone`
  - `hingeTop_le_of_cross`, `hingeTop_le_of_descCross`, `botJ_le_of_cross`, `botJ_le_of_descCross`,
    `le_bJ_of_descCross_closed`
  - `fsharp` with `fsharp_apply`, `le_fsharp`, `fsharp_eq`, `descData`, `descData_val`, `fsharp_desc_eq`,
    `fsharp_iterate`, `hingeTop_mono_map`, `hingeOut_mono_map`, **`fsharp_reduction`**, `anti_of_height`
  - **`phub_of_rowFloor`**, **`rowFloor_of_le`**, **`le_bJ_of_jout_phub`**, **`le_bJ_of_jout_rowFloor`**
- **Python.**
  - Engines and evaluators: `probes/desc412.py` (fourth lineage, F♯ encoding), `probes/enc412.py` (enc410 one-hot
    plus columns), `probes/lm412.py` (independent brute-force evaluator), `probes/dd412.py` (statement checkers).
  - Checker: `probes/cexchk412.py`, which also re-runs brief run 62's `verdict410/vrf410.py` on every counterexample.

## 6. Lead programme: RowFloor(2), with HingeJOut(2), via the F♯ normal form

**Candidate lemma (RowFloor(2)).**

Setting:
- α is a finite distributive lattice; NoChain α (H+1).
- F : α →o α →o α.
- S is a finite set of height-2 rows. Each line λ_c = (F c)^[ix c] ⊤ has height 3 and equals c ⊔ e for some e ∈ S.
- S is closed: every c ∈ S has a p ∈ S with p → c.
- J = ⋁_{c∈S} λ_c and J ≠ ⊤.

Hypotheses: HU_0 (∀ B, h(B) ≥ 4 → F(⊥, B) ≠ ⊥) and HO (at every item).

Claim:

  ∀ c ∈ S, ∃ y ≤ J, h(y) ≥ 4 ∧ ∀ atom a, (∀ atom t, a ≤ F(t, y)) → a ≤ c.

**Conditional payoff (proved in Lean, `le_bJ_of_jout_rowFloor`).** RowFloor ∧ HU_0 ∧ JOut ∧ closed ∧ (meet atom on every
edge) ∧ (≤ 2 atoms per row) ∧ OAF ⟹ J ≤ b(J). The proof:
1. Fix a row c. The witness y has F(⊥, y) ≠ ⊥ by HU_0, so it has an atom a (`exists_atom_le_of_ne_bot`).
2. a ≤ F(⊥, y) ≤ F(t, y) for every t, so a ≤ c by RowFloor.
3. Also a ≤ F(⊥, y) ≤ F(⊥, J) ≤ x for every column-J prefixed x (`p_le_of_prefixed`). This is the hub of
   `lines_le_of_jout_closed`.
4. That lemma gives every line ≤ x, so J ≤ x, so J ≤ b(J) (`le_bJ_iff`).

With HingeJOut(2) and OAF ⟸ HO, this gives HingeOut-BJ_closed(2) at J ≠ ⊤ in distributive lattices.

**Placement.** HingeOut-BJ_closed(2) [J ≠ ⊤] ⟸ HingeJOut(2) ∧ RowFloor(2) [P]. RowFloor replaces the refuted HingePJ.
RowFloor ∧ HU_0 ⟹ PHub [P `phub_of_rowFloor`].

**Testability class: descent-only, so one F♯ encoding is exact for every F.**
- RowFloor(F♯) ⟹ RowFloor(F) whenever F ≤ F♯ (`rowFloor_of_le`).
- F♯ ≥ F has the same S-descents and lines, so the same J, edges and items. HU_0 and HO hold for F♯ when they hold for
  F (`fsharp_reduction`).
- So a counterexample F gives a counterexample F♯, and desc412, which searches only over S-descents, decides
  RowFloor exactly on each lattice.
- Under F♯, m(y) = F♯(⊥, y), because every row lies above an atom.
- In a distributive lattice, RowFloor is equivalent to "PHub for every F with the same values at the atoms". By hand:
  F(⊥, ·) can be lowered freely subject to HU_0, and HO, the descents and J do not depend on F(⊥, ·).

**Hypothesis world and vacuity.**
- The world HU_0 ∧ HO ∧ J ≠ ⊤ has models on gen28 (28), gl_U8_R4_s3 (48), gl_U8_R2_s1 (53), gl_U7_R3_s4 (72, closed),
  gl_U8_R3_s2 (84), gl_U8_R5_s6 (92) and gl_U7_R8_s8 (96). Source: desc412 NONE, `runs/vac/vac.log`.
- Closed models exist on sm_U7_R2_s13 (the counterexample files) and on gl_U8_R4_s3 (`cex/b412_rowcross_*`).
- The world is not vacuous, so no relaxation is needed.

**Mode:** proof. The search side is done on three corpora; a fourth needs a lattice of more than 56 elements with J
a coatom.

**Limit.** RowFloor says nothing about JOut. The payoff still needs HingeJOut(2), meet atoms on edges and ≤ 2 atoms per
row (the two distributive facts are still hypotheses in Lean).

**Decisive open step.** Prove RowFloor for descent-determined maps:
- Under F♯, m(y) = ⋀{d_{i+1}(q) : q ∈ S, y ≤ d_i(q)}.
- For each c ∈ S, find y ≤ J of height ≥ 4 such that the descent steps of the rows above y cut away every atom not
  below c.
- HU_0 makes this meet nonzero at every high y, and HO constrains the steps through the items.

What is known about the witness y (samples only: per-row witness lists printed for `b412_rowcross`,
`b412_pj_hu0ho_closed` and `b412_alllow_hu0ho_closed`):
- Every row has a witness of height 4 in all three. Some rows also have witnesses of height 5.
- Often the witness is the last height-4 point of c's own descent, so that m(y) ≤ λ_c (rows 8, 9, 10, 12 in
  `b412_rowcross`). Then the second atom of λ_c = c ⊔ e must be cut by another row's step.
- The edge join λ_p ⊔ λ_c of a predecessor edge is a witness for every row in R7, R8 and `b412_pj_hu0ho_closed`, but
  not always:
  - in `b412_rowcross`, row 10 (A = 24) fails;
  - in `b412_alllow_hu0ho_closed`, row 9 (A = 37) and row 14 (A = 32) fail.
- Closure is essential. Without it, RowFloor fails at a source row (row 13 in `cex/b412_rowfloor_hu0ho_open_k2_g56.json`,
  row 16 in `..._U8R2.json`).
- First thing to try: "PredFloor or OwnFloor", i.e. y = λ_p ⊔ λ_c for some predecessor p, or y = the last high point of
  c's descent. Then show that the other atom of λ_c is cut using HO at the item into c.

## 7. Other programmes

**P2. The F♯ normal form as proof engine and search engine** (status: proved in Lean; engine built and cross-checked).
- `fsharp_reduction`: for S of pairwise incomparable rows (`anti_of_height`), F♯ lies above F, has the same descents up
  to ix, carries HU_0 and HO, and bounds F's hinge tops and F(⊥, J).
- So every statement whose failure is preserved upward needs proof only for descent-determined maps. This covers AllLow,
  PJ, AtomPJ, EdgeCross, RowCross and RowFloor.
- The search (desc412) is much smaller than one-hot F: 50,546 vs 267,598 variables and 261,462 vs 4,876,987 clauses
  on gl_U8_R4_s3; 145k vs 486k variables and 650k vs 8.7M clauses on sm_U7_R2_s13.
- The two SAT models of the other lineage (enc412: R1, R3) replay as SAT, replay OK, when their descents are fixed in
  desc412 (`runs/fix`).
- Next uses: (a) RowFloor and AllLow/PJ-type statements at more than 56 elements, including non-distributive lattices
  (closure 7 22 11 20 #18: the vacuity run was stopped unfinished, owed); (b) HingeJOut does **not** transfer, so it
  needs one-hot F.

**P3. HingeJOut(2) without AllLow** (status: open, the other half of the target).
- In the AllLow counterexample, JOut holds at (14→9, t = 4) because F(t, J) ≥ F(t, A) = F(t, U) = 41. The output at U is
  inherited by J since A ≤ J.
- The natural sharpening AOut (c ≤ F(t, A) ⊔ t) is **refuted** by banked HO models:
  - `s401_topbandw_k2_U8R4`, item (8→7, 1)
  - `s407_closedcover_hu0_k2_U8R4`, item (8→7, 1)
  - `s407_jointprefixp_hu0_k2_U8R4`, item (11→10, 2)
- MeetOut (c ≤ F(t, U ⊓ J) ⊔ t, which implies JOut) holds in all 40 stored HO model files (some are duplicates). That is **samples only, not
  evidence.** It is the candidate to encode next as an enc412 column. It is not F♯-reducible.
- Exact runs at 56 elements: jo56 (HingeJOut, UNSAT 738.2 s) and bj56 (BJ, UNSAT 1020.8 s), both one-hot. So on
  this lattice JOut ∧ RowFloor (both UNSAT-checked) is exactly the route that survives.

**P4. Formalize the two distributive facts** (status: not attempted here; owed from the frontier). In a distributive
lattice:
- the meet of two distinct height-2 elements whose join has height 3 is an atom;
- a height-2 element has at most two atoms below it.

With these, `le_bJ_of_jout_rowFloor` and `top_le_bTop_of_hingeOut_closed` need only distributivity.

## 8. Probe scripts, runs and report lines

**Encodings.**
- **desc412** (fourth lineage): the solver chooses S and, for each candidate row, a strictly decreasing descent from ⊤
  ending at a height-3 line. Each next point is an exactly-one choice.
  - F♯ bits come from "kill" literals: q ∈ S, w on q's descent, and bit u missing from the next point. These are
    propagated down the cover graph.
  - Prefixedness, HU_0 and HO are clauses on those bits.
  - Columns select one witness each: an item, a row, or one exactly-selected J.
  - On SAT, the replay builds F♯ by brute force from the descents. It checks monotonicity, equal descents and every
    flag and column with lm412/dd412, which share no code with the clauses.
- **enc412**: brief410's one-hot F encoding plus the new columns, with the same replay through lat410 and lm412.

**Run table.**
- R1–R5 were the five budgeted runs.
- **The budget was exceeded.** After R6 exposed the PJ failure, I ran R7–R8, rf48/rf53/rf56/rf56o/rf53o, jo56 and bj56.
  The smoke runs on gl401 lattices (n 29–56) were also exact runs on named lattices.
- All are listed. A SAT result means the stated column has a model in the world.

| run | engine | lattice | world | column | result |
|---|---|---|---|---|---|
| R1 | enc412 | gl_U8_R4_s3 | HU0,HO | NDC | SAT 123.5 s: RowCross fails, closed (`cex/b412_rowcross_*`) |
| R2 | desc412 | gl_U8_R2_s1 | HU0,HO | NDC | UNSAT 362.0 s |
| R3 | enc412 | gl_U8_R4_s3 | HU0,HO | NEP | SAT 39.9 s: EdgeCross fails at (7→8, 1), closed (`cex/b412_edgecross_*`) |
| R4 | desc412 | gl_U8_R4_s3 | HU0,HO | NEP | SAT 14.8 s: EdgeCross fails at (7→8, 1), open |
| R5 | desc412 | gl_U8_R4_s3 | HU0,HO | NAP | UNSAT 30.4 s |
| R6 | desc412 | sm_U7_R2_s13 | HU0,HO | NAP | SAT 20.2 s: AtomPJ and PJ fail, open (`cex/b412_pj_hu0ho_open_*`) |
| R7 | desc412 | sm_U7_R2_s13 | HU0,HO,CLOSED | NPJ | **SAT 23.6 s: HingePJ refuted, closed** (`cex/b412_pj_hu0ho_closed_*`) |
| R8 | desc412 | sm_U7_R2_s13 | HU0,HO,CLOSED | NAP | SAT 61.6 s (`cex/b412_atompj_*`) |
| smoke | desc412 | sm_U7_R2_s13 | HU0,HO,CLOSED | NLOWA | **SAT 78.9 s: HingeAllLow refuted, closed** (`cex/b412_alllow_hu0ho_closed_*`) |
| smoke | desc412 | sm_U7_R2_s13 | HU0,HOd | NLP | SAT 64.7 s: AllLow fails, open (`cex/b412_alllow_hu0ho_open_*`; HO holds) |
| rf56 | desc412 | sm_U7_R2_s13 | HU0,HO,CLOSED | NRF | UNSAT 180.5 s |
| rf48 | desc412 | gl_U8_R4_s3 | HU0,HO,CLOSED | NRF | UNSAT 64.4 s |
| rf53 | desc412 | gl_U8_R2_s1 | HU0,HO,CLOSED | NRF | UNSAT 189.5 s |
| rf56o | desc412 | sm_U7_R2_s13 | HU0,HO (S open) | NRF | SAT 41.7 s: mutant fails at row 13 |
| rf53o | desc412 | gl_U8_R2_s1 | HU0,HO (S open) | NRF | SAT 23.3 s: mutant fails at row 16 |
| jo56 | enc412 | sm_U7_R2_s13 | HU0,HO,CLOSED | NJOUT | **UNSAT 738.2 s** (HingeJOut holds at 56) |
| bj56 | enc412 | sm_U7_R2_s13 | HU0,HO,CLOSED | NBJ | **UNSAT 1020.8 s** (the target BJ holds at 56) |

**Smoke runs (encoding checks).**
- sm_U7_R1_s21 (n 37), both engines:
  - HU0,HO with NEC, NRC, NDC, NLP, NRF, and CLOSED NRF: all UNSAT.
  - HOtop worlds: SAT, replay OK.
  - NECJ: UNSAT after a bug fix (NECJ had not forced its selector).
- g_U7_R1_s31…s34 (n 29–37), desc412:
  - HU0,HOd with NDC and NLP: UNSAT.
  - HU0,HOtop NLP: SAT.
- FIX replays on gl_U8_R4_s3 with banked descents: s407_jointprefixp and s401_stagec1p give NDC UNSAT, NLP UNSAT and
  NECJ SAT; the descents of R1 and R3 give SAT.

**Vacuity checks** (desc412 HU0,HO,JNT NONE). These are not budgeted and not counted. SAT means the world has a model
on that lattice:
- lat_gen28: 0.1 s
- gl_U8_R4_s3: 7.4 s
- gl_U8_R2_s1: 10.2 s
- gl_U7_R3_s4: 15.2 s, closed
- gl_U8_R3_s2: 71.0 s
- gl_U8_R5_s6: 70.3 s
- gl_U7_R8_s8: 130.7 s
- Non-distributive closure 7 22 11 20 #18 (n 69, `runs/nm/c722_18.json`): stopped unfinished after about 4 min.
  **Owed.**

**Report lines.** "Hypothesis models" means the world had a model on that lattice (desc412 NONE or a stored model):
existence, not a count. A mutant is a deliberately false variant checked on the same corpus. Everything is exact
unless marked.

```
RowFloor(2) | sm_U7_R2_s13, gl_U8_R4_s3, gl_U8_R2_s1 (exact) | ∃ S-descents (⟺ ∃ F, by fsharp_reduction + rowFloor_of_le), SAT refutes
  closed: models on all three | 0 failures (rf56 180.5 s, rf48 64.4 s, rf53 189.5 s UNSAT) | mutant "S not closed" SAT on s13 (rf56o) and U8R2 (rf53o); mutant "HOtop" fails on U8R4 (stored brief410 r4/m_lowmut, closed) -> holds with power
HingePJ(2) | sm_U7_R2_s13 (exact) | ∃ S-descents (PJ failure transfers to F♯), SAT refutes
  closed: models | R7 SAT | – -> refuted (cex/b412_pj_hu0ho_closed_k2_g56.json; vrf410 agrees)
HingeAllLow(2) | sm_U7_R2_s13 (exact) | ∃ S-descents, SAT refutes
  closed: models | SAT 78.9 s | – -> refuted (cex/b412_alllow_hu0ho_closed_k2_g56.json; vrf410 agrees)
AtomPJ(2) (some item atom t: F(t,J) ≤ J) | gl_U8_R4_s3, sm_U7_R2_s13 (exact) | ∃ S-descents, SAT refutes
  U8R4: models | R5 UNSAT 30.4 s | HOtop mutant fails on U8R4 (m_lowmut) -> holds with power on U8R4
  s13 closed: models | R8 SAT | – -> refuted (cex/b412_atompj_hu0ho_closed_k2_g56.json)
RowCross(2) | gl_U8_R4_s3 (exact) | ∃ F one-hot, SAT refutes -> refuted, closed (R1; cex/b412_rowcross_*)
EdgeCross(2) | gl_U8_R4_s3 (exact, two engines) | SAT refutes -> refuted, closed (R3 enc412, R4 desc412; cex/b412_edgecross_*)
DescCross(2) = EdgeCross ∧ RowCross | gl_U8_R2_s1 | R2 UNSAT 362.0 s, silent there; refuted on U8R4 (R1, R3)
HingeJOut(2) | sm_U7_R2_s13 (exact, one-hot) | ∃ F, S, the item, SAT refutes
  closed: models | jo56 UNSAT 738.2 s | mutant HU0 ∧ HOtop (S open) fails JOut on s13 (stored runs/smoke/d_sm_U7_R2_s13_HU0,HOtop_NLP.json) -> holds with power (one encoding at 56; two encodings on U8R4/U8R2 per frontier)
HingeOut-BJ_closed(2) (J ≤ b(J)) | sm_U7_R2_s13 (exact, one-hot) | ∃ F, S, x with F(x,J) ≤ x, J ≰ x, SAT refutes
  closed: models | bj56 UNSAT 1020.8 s | same stored mutant fails BJ -> holds with power (one encoding)
MeetOut (c ≤ F(t, U ⊓ J) ⊔ t) | 40 stored HO models (samples only) | not evidence; to be encoded
```

Every refuting model is in `cex/` and was re-checked by `probes/cexchk412.py`, which runs lm412 and dd412 plus brief run
62's `vrf410.check`. Output: `cex/cexchk412.out`. All rows have height 2, all lines height 3, F is monotone, and all
models are distributive.

## 9. Already failed (do not retry)

- **JPre**: F(t, J) ≤ J at every item atom. Refuted by banked `s407_jointprefixp_hu0_k2_U8R4` and
  `s407_jointprefix_hu0_k2_U8R4` at item (6→12, t = 3): F(3, J) = 35 ≰ J = 39, closed, with HO. JSelf (F(J, J) ≤ J)
  fails with it.
- **DescIn**: a descent point of p or c lies in [A, J]. Refuted by `s401_stagec1p_k2_U8R4` at (7→8, 1).
- **EdgeCross(2)**: p's or c's descent has a step w₀ → w with A ≤ w₀ and w ≤ J. Refuted at closed S by R3/R4.
- **RowCross(2)**: some row steps from above J to below J. Refuted at closed S by R1.
- **EdgeCrossJ**: statement mutant of EdgeCross; it implies JPre, so it is refuted by the same banked models.
- **AtomPJ(2)**: refuted at 56 elements (R8). It holds on U8R4.
- **HingeAllLow(2), HingePJ(2)**: refuted at 56 elements, closed S.
- **AOut**: c ≤ F(t, A) ⊔ t. Refuted by banked HO models (§7, P3).
- **"A is F_t-prefixed"**: U has height 5 at (11→10, 2) in `s407_jointprefixp`.
- The shared shape of these failures: each asks a single descent (or a single atom's column) to cross J. The refuting
  models have every row step from ⊤ straight to a coatom ≠ J. Only the **meet over rows**, as in RowFloor and F♯(⊥, ·),
  survives.

## 10. Hard constraints

Never invent file paths, theorem names or results. Never report samples as evidence. No time estimates. Do not modify
anything outside brief412/. Additional constraints for this programme:
- A column that says "exists for some row" does not put that row on a cycle. desc412 selects witness rows with s(c).
- Selectors must be exactly-one when meant (J is exactly one).
- desc412 needs the rows of S pairwise incomparable. This holds because rows have height 2.

## 11. Formalization order

1. Done: `fsharp_reduction`, `rowFloor_of_le`, `phub_of_rowFloor`, `le_bJ_of_jout_phub`, `le_bJ_of_jout_rowFloor`.
2. Next: a DarkGlue-style wrapper `le_bJ_of_jout_rowFloor_closed`. It derives `hline`, `hmeet` edges and OAF from the
   iterate form, as in `lines_le_of_hingeOut_closed`. The proof is the same as there, with `hallow` and `hpj` replaced.
3. P4: the two distributive facts.
4. RowFloor itself for F♯ (the decisive step), first under the extra hypothesis that every row's last high descent
   point is ≤ J.

## 12. Expected report (verdict taxonomy)

The worker should return one verdict for each of the following:
- RowFloor(2): **proves**, **conditional lemma** (name the extra hypothesis), **normal form**, **collapses onto X**,
  **refuted** (give the model), **untestable here**, or **vacuous here**.
- HingeJOut(2) on sm_U7_R2_s13 and larger lattices.
- MeetOut, as a new conjecture or refuted.
- The wrapper of §11.2: proves or not.

Brief run 63's own verdicts:
- HingeAllLow(2): refuted.
- HingePJ(2): refuted.
- DescCross, EdgeCross, RowCross, AtomPJ: refuted.
- F♯: normal form (proved).
- RowFloor(2): new conjecture, holding with power on three corpora, with a proved payoff.

## 13. Frontier corrections

1. **§2b line 266 and ladder line 588**: "HingeAllLow(2), HingePJ(2) under HU_0 ∧ HO [O …]" should read
   **[R b412_alllow_hu0ho_closed_k2_g56, b412_pj_hu0ho_closed_k2_g56]** (sm_U7_R2_s13: 56 elements, closed S,
   distributive, OAF, J ≠ ⊤, BJ and JOut true). The earlier "holds with power" was a corpus effect: on gl_U8_R4_s3 and
   gl_U8_R2_s1 J is not a coatom with three other coatoms.
2. **Ladder lines 585–590**:
   - `le_bJ_of_hingeOut_closed` stays proved but is a **dead route**.
   - "HingeOut-BJ_closed ⟸ HingeJOut ∧ HingePJ ∧ OAF" should become "⟸ HingeJOut ∧ RowFloor ∧ OAF [P
     le_bJ_of_jout_rowFloor, brief412/Desc412.lean]".
   - The hub comes from PHub (`phub_of_rowFloor`), not from PJ.
   - The DarkCycle docstring of `rows_le_of_jout_closed` says the hub comes "from PJ". It should add "or from PHub".
3. **Not in the frontier**:
   - JPre is refuted by banked `s407_jointprefixp_hu0_k2_U8R4` and `s407_jointprefix_hu0_k2_U8R4`, with HO.
   - AOut is refuted by banked `s401_topbandw_k2_U8R4`, `s407_closedcover_hu0_k2_U8R4` and `s407_jointprefixp_hu0_k2_U8R4`.
4. **Line 268 (JOutClosed-BJ)**: in distributive lattices it is now implied by RowFloor, together with OAF from HO, the
   two distributive facts, and the JOut hypothesis it already carries.
5. **Size note for §8 "Owed: a non-distributive corpus with room"**: new room is distributive at 56 elements
   (sm_U7_R2_s13, gl401 U=7 R=2 seed=13). The HU_0 ∧ HO ∧ J ≠ ⊤ world also has models at 72, 84, 92 and 96 elements
   (gl_U7_R3_s4 closed; gl_U8_R3_s2, gl_U8_R5_s6, gl_U7_R8_s8).
6. **Placement detail**: `hingeTop` is defined in HingeRegion.lean:35, and `hingeTop_le`/`hingeTop_spec` are in QDom.lean.
   The frontier line 233 citation is correct.
