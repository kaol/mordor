# Brief run 31: NoTriangle is a theorem (Lean), and so is Helly for landings; the skeleton is now CertAtom ⟸ hint ∧ PLS

**Repository:** /home/user/mordor at ef5083e, read only. Nothing in the checkout was changed, no state-changing git
command was run, nothing was built there.
**Work dir:** `/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run31/brief/`
- `brief.md` (this file);
- `NoTriangle.lean`, `AxCheck_NoTriangle.lean`, `lean_build.txt`, `lean_build_base.txt`, `lean_notriangle_axioms.txt`;
- `leanw/` (the scratch Lean copy; `Mordor/NoTriangle.lean` is the same file);
- `probes/` (`tri_gamma.py`, `tri_free.py`, `lam_census.py`, `gamma_check.py`, `hint_census.py`, `show_tri.py`,
  `cg_copy.py`);
- `runs/` (`run1.sh`–`run5.sh`, `run*.out`, `r1`–`r5` with every SAT model as JSON, `smoke/`);
- `free/` (outputs of the free analyses); `cex/` (minimal models of the refuted variants).

**Mission.** Stop treating "the landings share a colour" as a fact about colour rows. It is a fact about the
lattice of **closed** elements of y ↦ φ(y) ⊔ p, plus one zero-free point of φ. Argue from the **least prefixed point
of φ above the configuration**, not from a named row or a walk from ⊥.

---

## 0. Results first

**Lean: `NoTriangle.lean`** (imports `Mordor.KSelf`).
- It compiles in the scratch copy: `lake build Mordor.NoTriangle` gives 1290 jobs, OK. `lake env lean` on the file
  prints nothing (no warnings).
- There is no `sorry`. `#print axioms` reports only propext, Classical.choice and Quot.sound for all five
  declarations (`lean_notriangle_axioms.txt`).

| name | statement |
|---|---|
| **`noTriangle_core`** | Let L₁, L₂, L₃ have height ≤ 2 and be *closed* (A ≤ φ(A) ⊔ L_k ⟹ A ≤ L_k). Let x, y, z be atoms with x ≤ L₁, L₂; y ≤ L₁, L₃; z ≤ L₂, L₃; and x ≰ L₃, y ≰ L₂, z ≰ L₁. Suppose φ(B) ≠ ⊥ for every B of height > 2 **above L₁**. Then False |
| **`noTriangle`** | The same for three landings (F rₖ)^[iₖ] ⊤ of **arbitrary** rows rₖ and indices iₖ, with height ≤ 2. Conclusion: x ≤ L₃ ∨ y ≤ L₂ ∨ z ≤ L₁ (one of the three witnesses is common). Closedness comes from `land_capture` |
| **`helly_landings`** | Assume ZT (`hne`). Take a nonempty family of landings of height ≤ 2 (any rows, any indices) and a set C of atoms. If any two landings of the family share a member of C, some member of C lies below all of them |
| **`sharedAtom`** | Let L₁ ≠ L₂ be closed, with height L₁ = 2, height L₂ ≤ 2 and L₂ ≰ L₁. If they share an atom x and ZT holds above L₁, then x = φ(w) for a high w ≥ L₁. So a shared atom of two distinct landings is a high-column φ-value (in C′(L₁) ∩ C′(L₂)) |
| **`certAtom_of_hint_pls`** (W0, every branch) | hint (any two colour rows' landings share a colour) and PLS (`hPLS`, as in `certAtom_of_colourUniv`) give CertAtom |

**The proof of `noTriangle_core`** (Lean follows it line by line):
1. Let T be the least prefixed point of φ above L₁ ⊔ L₂ ⊔ L₃. It is the meet of all T′ ≥ L₁ ⊔ L₂ ⊔ L₃ with
   φ(T′) ≤ T′, and it is one of them. Let g = φ(T).
2. **Step 1.** For k ≤ 3, E := g ⊔ L_k is ≤ T and prefixed (φ(E) ≤ φ(T) = g ≤ E). So if E lies above all three
   L's, then T ≤ E = φ(T) ⊔ L_k. Closedness gives T ≤ L_k. That is false: L₁ ⊔ L₂ ⊔ L₃ ≤ T would
   put the witness opposite L_k (z, y or x) below L_k.
3. T is high: L₁ < T, because L₂ ≤ T and L₂ ≰ L₁ (else z ≤ L₁).
4. **Step 2.** Among the high w with L₁ ≤ w ≤ T and φ(w) ⊔ L₁ ≤ w (T is one), take one of least height.
   v := φ(w) ⊔ L₁ is low. Otherwise either v = w, and closedness gives w ≤ L₁; or v < w, and v is a smaller such
   element. So v = L₁ and φ(w) ≤ L₁. ZT at w (w is high and above L₁) gives an atom t ≤ φ(w) ≤ g with t ≤ L₁.
5. **Case t = y.** g ⊔ L₂ contains L₁ = x ⊔ y and L₃ = y ⊔ z. Step 1 fails.
6. **Case t ≠ y.** Then L₁ = t ⊔ y, so g ⊔ L₃ contains L₁, hence x, hence L₂ = x ⊔ z. Step 1 fails.

**What the theorem uses:**
- finite height and monotonicity of φ = F ⊥;
- closedness of the three landings. Every landing of every row is closed (`land_capture` with c = the landing);
- ZT above one landing.

**What it does not use:** a(⊥) = ⊥, Z, colours, n1, the pair-join, the landing of any other row, Tb, NoFix,
ColourGain, unboundedness.
- a(⊥) = ⊥ is in fact implied by any triangle. Closed elements are meet-closed and L₁ ⊓ L₂ ⊓ L₃ = ⊥, so
  gfp φ = ⊥.

**Exact runs (5, the budget).** Every SAT model was replayed from the definitions.

| statement | result | calibrated mutant |
|---|---|---|
| **NoTriangle-min / TriGamma** (two encodings) | **0 SAT** on every corpus, H 4–14, level width ≤ 17, \|C(m)\| 3–5 | path (one pairwise meeting dropped): SAT on every corpus with room |
| TriGamma, ZT only above **one** landing (ZTP1) | 0 SAT (the theorem's sharp form) | — |
| TriGamma, ZT only at elements ≥ J = x ⊔ y ⊔ z | **fails**: 17/33, 1/9, 1/8 (`cex/tri_ZTJ_min.json`) | — |
| hint-min (hint in NoTriangle's minimal world) | **fails** (free census 429/1273 φ; run 1: 38/39, 8/10, 10/13) | — |
| hint in W (= UnivCol-in-W, now ⟺ by `helly_landings`) | fails 28/33; also with D_p at self-landing pair-joins (DpS) 28/33, and at colour-row landings (DpL) 28/33 | — |
| PLS without Tb at colour rows | **fails** 12/15; without NoFix 0/15; without ColourGain 0/15 | PairLocal SAT 15/15 in the minimal world |
| **PLS-Tb** (PLS without NoFix, ColourGain, unboundedness) | **0 SAT**: 0/15, 0/15, 0/20, 0/10 (H 6–10, \|C(m)\| 3–4) | PairLocal 15/15, 15/15 |

---

## 1. Frontier used (checked at source, ef5083e)

**Definitions** (as in source):
- φ = F ⊥ and Z = φ⁻¹(⊥). A **colour** is F ⊥ w with height 1 and F ⊥ (F ⊥ w) = ⊥ (ThinColour.lean header).
- λ(x) is the first element of height ≤ 2 of the descent (F x)^[j] ⊤, and K(x) = colours ≤ λ(x).
- **ZT**: φ(B) ≠ ⊥ for every B of height > 2 (`hne` in SelfLand/KSelf; in W0 it follows from `hk2` and `mem_one_iff`).
- **Closed**: p is closed iff every A with A ≤ φ(A) ⊔ p satisfies A ≤ p. New name for the hypothesis of
  `land_capture` with c = p.

**Read at source and used:**
- ThinColour.lean: `land_capture`, `join_of_two_atoms`, `shadow_start`, `colourStair`;
- SelfLand.lean: `selfLand`, `selfPair`, `certAtom_of_closed`, `crossAtom`, `certAtom_of_caseB`;
- KSelf.lean: `kSelf`, `certAtom_of_colourUniv`, `exitColour_univ_of_meet`;
- PairTrap.lean: `pairStair`, `colourGain`;
- LateParent.lean `Landing`: `land_not_le`, `land_index_pos`, `exit_atom`, `tb_of_tight`, `ta_iff_lands`;
- StairB1.lean: `exists_first_low`. Normalize.lean: `mem_one_iff`;
- log §34.3z³⁰²–³⁰⁵ (lines 19752–19961); brief303/brief.md in full; `cgall_probe.py`, `planted_lat.py`.

**Open target.** CertAtom in W0 at N ≥ 2, with 𝒜 unbounded and non-thin.

---

## 2. Ladder audit

1. **NoTriangle is proved, in a much smaller world than §305's "minimal" one** [P `noTriangle`].
   - It holds for any three rows, not only colour rows. It needs ZT only above one of the three landings.
   - So §305's list "a(⊥) = ⊥, ZT, n1, pair-join, landing" over-states what is used. Four of the five are unused;
     ZT is used at one point.
   - Run 1 shows the boundary: ZT only at elements ≥ J = x ⊔ y ⊔ z is **not** enough (17/33). ZT is needed on the
     φ ⊔ L₁ descent between L₁ and T.
2. **Helly2 is proved** [P `helly_landings`], for arbitrary families of rows. The "paper, 5 lines" step is
   formalized, and so is "NoTriangle over R\*", a push brief 303 still owed.
3. **The skeleton loses NoTriangle and the case split** [P `certAtom_of_hint_pls`]. CertAtom ⟸ hint ∧ PLS, in W0,
   in every branch. Case B (`certAtom_of_caseB`) is no longer needed for the composition.
4. **hint is UnivCol in other words.**
   - hint (pairwise) ⟺ some colour lies below every colour-row landing. ⟸ is trivial; ⟹ is `helly_landings`
     under ZT.
   - So the frontier records one fact twice:
     - "hint fails in 81 of 602 stored W-models" (brief 303 §2.4);
     - "UnivCol-in-W refuted" (brief 303 §8; `cgall_probe nouniv` is literally ¬hint).
   - The tri mutant `nouniv` was a test of ¬hint all along.
5. **hint has no structural proof of the NoTriangle kind.**
   - In NoTriangle's minimal world the colour rows are free (FreeRow, §3), and hint fails for 429 of the 1273
     stored φ that have a pair-join (`free/lam_census.out`, row HINTFAIL_col).
   - In W it fails too (run 4: 28/33).
   - It holds vacuously wherever D_p holds at every pair-join (PairSelf: W ∧ D_p has no model; run 4 `vacw Dp`).
     Tb at height-2 rows implies D_p by the argument of `land_not_le`, so "W + TbM ⟹ hint" (0/33) is vacuous, not
     evidence (run 4: `vacw Dp` 0/33).
   - D_p at the self-landing pair-joins (DpS) or at the pair-joins that are colour-row landings (DpL) leaves the
     world nonempty (28/33) and hint failing (28/33).
   - Free anatomy (302 hint-failing pairs in stored W-like models): 188 pairs are **atom–atom** landings, 67
     Z2–atom, 15 Z2–Z2, 32 involve exits. In 295/302 some pair-join self-lands (samples).
6. **PLS uses Tb at the colour rows and nothing of NoFix or ColourGain** (run 3, worker-encoding copy). So PLS is a
   direct statement in a world without NoFix, not a contradiction-mode lemma. Its atom leaf (λ(t₁) = c₀) is where
   Tb at t₁ must enter.
7. **Normal forms on the way** (paper, proofs below; checked free):
   - **FreeRow.** In a world with no Tb, ColourGain or NoFix, the colour rows are independent. A row G ≥ φ lands at
     p iff there is a decreasing chain ⊤ = a₀ ≥ … ≥ a_J of high elements with φ(aⱼ) ≤ aⱼ₊₁ and φ(a_J) ≤ p ≤ a_J.
     (⟸: G(y) = φ(y) ⊔ ⋁{aⱼ₊₁ : aⱼ ≤ y} realizes the chain.)
   - **GammaLand.** For p of height 2: p is such a landing ⟺ p = Γ(p) := gfp(φ ⊔ p) ⟺ p is closed. Γ is a closure
     operator. `probes/gamma_check.py`: 13 217/13 217 agreements over 2168 stored φ.

---

## 3. Lead programme P1: NoTriangle (verdict sought: `proves`)

**Candidate lemma (now a theorem).**
- `noTriangle` as stated in §0.
- Colour form: in any world with ZT, three landings whose colour sets pairwise meet have a common colour. Take
  x, y, z to be the pairwise colours. The theorem returns one of them as common.

**Conditional payoff, proved.**
- `helly_landings` turns hint into a colour c₀ universal over the colour rows.
- `certAtom_of_colourUniv` closes the proof with PLS.
- Together: **CertAtom ⟸ hint ∧ PLS** [P `certAtom_of_hint_pls`].
- Paper corollary: **CertAtom ⟸ hint\***, where hint\* is hint over the colour rows plus the rows of colour-row
  landings in Z.
  - `helly_landings` gives c₀ universal over that family. `certAtom_of_closed` applies (its hZc branch is
    contradictory by `selfPair`, so hint\* forces λ(c₀) ∉ Z).
  - hint\* is strictly stronger than hint. Use it only if a proof of hint gives it for free.

**Placement.**
- NoTriangle and Helly2 are theorems under ZT, so they are off the ladder as hypotheses.
- The ladder becomes: CertAtom ⟸ hint ∧ PLS [P]; hint ⟺ UnivCol [P]; hint ⟸ D1 at colour-row staircases
  [P colourStair + shadow_start].

**Testability:** a theorem. The runs are a theorem check, two encodings.

**Hypothesis world:** any monotone F with ZT above one landing.

**Counterexample anatomy** (for the variants that fail):
- With ZT dropped (`cex/tri_noZT_min.json`, |L| 16, H 4), a high w ≥ L₁ has φ(w) = ⊥. Typically w = J, or the last
  high element of the φ ⊔ L_k descent (`free/` model `bare_kl3_par_min18.json`: φ(J) = ⊥).
- With ZT only at ↑J (`cex/tri_ZTJ_min.json`, |L| 21, H 5): φ(⊤) is an atom outside J, and each φ ⊔ L_k descent is
  ⊤ → uₖ → Lₖ with φ(uₖ) = ⊥ and uₖ ≱ J.

**Mode:** signature inversion. The certificate is a least fixed point of the configuration (T), not a row, a walk
from ⊥ or a named colour.

**Limit:** it gives nothing about pairs. Two closed landings with no common atom are consistent with everything
used (hint-min fails).

**Decisive open step:** none for P1. For the skeleton: hint (P2) and PLS's atom leaf (P3).

**Mechanism to reuse.** "Least prefixed point of φ above the configuration, plus closedness of landings, plus ZT
at one minimal point." A two-landing version gives, free:

> **Shared-atom lemma [P `sharedAtom`].** Let L₁ ≠ L₂ be closed and of height 2, sharing an atom x, with ZT above L₁.
> Then x = φ(w) for a high w with L₁ ≤ w ≤ T. In particular x is a high-column φ-value (x ∈ C′(L₁)).

Proof: steps 1–4 of §0 with two landings. An atom t ≤ φ(w) ⊓ L₁ with t ≠ x gives L₁ = t ⊔ x ≤ g ⊔ L₂, against
step 1. And φ(w) = L₁ would give the same. So φ(w) = x. Formalized as `sharedAtom`.

Use in P3: if λ(m) = M ≠ m shares an atom with m, that atom is in C′(m). PLS's universality then puts c₀ below its
landing.

---

## 4. Programme P2: hint = UnivCol (verdict sought: `restatement` of D1 plus `normal form`)

**Candidate lemma (conjectural, contradiction mode).** In W0 ∧ NoFix, any two colour-row landings share a colour.

**Conditional payoff:** with PLS, CertAtom [P `certAtom_of_hint_pls`].

**Placement.** hint ⟺ UnivCol over colour rows [P `helly_landings`]. hint ⟸ D1 [P `colourStair`]. hint ⟸ PairSelf,
vacuously (PairSelf empties the world).

**Testability:** `vacuous here` in every world that has D_p at all pair-joins.
- Relaxations tried, each with models:
  - W: fails 28/33;
  - W + DpS: fails 28/33;
  - W + DpL: fails 28/33;
  - W + Zland (every row of Z lands): fails 28/33.
- So the dropped hypothesis that a proof must use is **D_p (or Tb) at pair-joins that are neither self-landings nor
  colour-row landings**.
- The free anatomy points at the join m = t ⊔ t′ of two atom landings. But the located form "m self-lands" fails on
  11 of 188 stored atom–atom pairs (samples). Do not propose it.

**Counterexample anatomy (in W):**
- two colour rows landing at distinct atoms t, t′ (62 %), or atom vs. pair-join;
- a pair-join elsewhere with λ(m) ≤ m.

**Mode:** ladder audit. **Limit:** no new mechanism for pairs.

**Decisive open step: AtomLand.** In W0 ∧ NoFix, exclude two colour rows landing at distinct atoms whose join lies
in Z, or show such a pair shares a colour with every other landing.
- Tools: closedness of the atom landings (an atom landing t is closed: A ≤ φ(A) ⊔ t ⟹ A ≤ t), `selfLand` at t,
  Tb at t ⊔ t′ (W0).
- The two-landing version of T is useless here. T = t ⊔ t′ when that join is in Z, and φ(T) = ⊥.

---

## 5. Programme P3: PLS's minimal world (verdict sought: `provisional` in a sharper world)

**Candidate lemma (conjectural, finitely refutable).** **PLS-Tb.** PLS holds in W without NoFix, ColourGain and
unboundedness. The kept hypotheses are: a(⊥) = ⊥, ZT, n1, a pair-join, colour rows land with Tb, and pair-join rows
land.

**Evidence:**
- Run 3: dropping NoFix alone gives 0/15; dropping ColourGain alone gives 0/15; dropping Tb alone gives
  **12/15 SAT**; dropping all four gives 15/15 SAT (H 6) and 15/15 (H 8).
- Run 5 (all three dropped together, Tb kept): **0/15 (H 6), 0/15 (H 8), 0/20 (|C(m)| ≥ 4), 0/10 (H 10)**. The
  PairLocal mutant in the same world: 15/15 and 15/15.

**Conditional payoff:** as PLS, through `certAtom_of_hint_pls`.

**Placement:** PLS-Tb ⟹ PLS (larger world). Not implied by anything on file.

**Hypothesis world:** has models; the mutant PairLocal is SAT in the minimal world (15/15).

**Anatomy:** |C′(m)| ≥ 2 with a non-self atom t₁ of C′(m) whose landing is the atom c₀ (brief 303 §4).

**Mode:** sharpness, the §305 method.

**Status:** `provisional`, one encoding (a copy of the worker's, with flags), so a second encoding is owed. Heights
≤ 10.

**Limit:** a located conclusion (λ(m) ≤ m at a named m). It carries the signature risk, as brief 303 said.

**Decisive open step: the atom leaf with Tb.**
- At λ(t₁) = c₀, the last high element r of row t₁ has F(t₁, r) = c₀. By ZT, φ(r) = c₀, so c₀ is a high-column
  φ-value. Tb at t₁ says F(t₁, B) ≠ t₁ at high B.
- Combine with the closedness of c₀ (A ≤ φ(A) ⊔ c₀ ⟹ A ≤ c₀) and of m. The step where row m leaves ↑m
  (`crossAtom` from c₀ gives t₁) should be contradicted by the closedness of c₀.

---

## 6. Probe scripts and report lines

**Testers** (all print the quantifier and the SAT meaning, one line per lattice, and replay every SAT model):
- **`probes/tri_gamma.py`** (closure encoding, written from the statement).
  - φ is encoded as principal down-sets D[y][u] ⟺ u ≤ φ(y), monotone and join-closed.
  - Closedness of p: clauses ¬sel ∨ ¬D[y][u] for y ≰ p, y ≤ u ⊔ p.
  - The replay iterates φ ⊔ p from ⊤ and checks that the first low element is p.
  - Modes: `tri`, `path` (mutant), `hint`. ZT flags: `ZT`, `ZTP`, `ZTP1`, `ZTJ`, `ZTJ1`, `ZTnJ`, `noZT`.
- **`probes/tri_free.py`** (chain encoding, the minimal world with colours and Z).
  - φ as down-sets, plus one decreasing φ-chain per landing.
  - The replay builds each colour row G = φ ⊔ ⋁… from its chain and simulates its descent.
  - Modes: `tri`, `path`, `nouniv`, `hint`.
- **`probes/cg_copy.py`**: a copy of the worker's `cgall_probe.py` @ ef5083e, with flags `DpL`, `DpS`, `Dp`,
  `Zland` and mode `vacw` added. Not an independent encoding.
- **Free:** `lam_census.py` (Λ(φ) for every stored φ), `gamma_check.py`, `hint_census.py`.

**Width.** The `w` printed by the testers is the size of the largest rank level, a lower bound for the width.

**Budget.** Five runs, each under `timeout 1500`, at most two at a time. Runs 1–4 finished; for run 5 see its line.
`runs/smoke` (two `cg_copy` calls on 3 lattices, under 10 s) is calibration only.

```
NoTriangle-min / TriGamma | runs 1,2 | EXISTS phi; SAT = three closed height-2 elements on an atom triangle
  tri_gamma (closure)                   tri ZT   | tri ZTP1 | path (mutant: one pairwise meeting dropped)
  closure 6 12 1 40 (H4-6, w5-12)      0/33     |   --     | 36/36     (tri room: 33 lattices, 7 none; path room 36)
  planted 6 5 1 15 3 (H6, |C(m)| 3)    0/9      |   --     | 3/9
  planted 8 4 2 15 3 (H8)              0/8      |   --     | 3/9
  planted 10 4 3 10 3 (H10, w6-8)      0/3      |  0/3     | 2/5
  planted 12 4 4 6 3 (H12, w6-8)       0/3      |  0/3     | 2/4
  planted 12 5 7 6 4 (H12, |C(m)| 4, w8-13)   0/4 | 0/4    | 4/5
  planted 7 8 6 12 5 (H7, |C(m)| 5, w8-17)    0/11 | 0/11  | 11/11
  tall 10 6 1 8 (M6, w7-17)            0/7      |  0/7     | 8/8
  tall 10 7 1 5 (M7, w9-17, |L| <= 75) 0/5      |  0/5     | 5/5
  tall 13 4 1 8 (H13)                  0/4      |  0/4     | 3/3
  tall 14 4 2 20 maxn 45 (H14)         0/1      |  0/1     | 2/2
  tri_free (chains, colours, Z)        tri: closure 6 12 1 40 0/40; planted 10 4 3 10 3 0/10; planted 12 4 4 6 3 0/6;
                                       planted 6 5 1 15 3 (noZ) 0/15 | path: 39/40, 8/10
  room reached: H 4-14, level width up to 17, |C(m)| 3-5, |L| up to 75 | anatomy needs an atom triangle of
  height-2 elements (counted per lattice; "no room" lines print it)
  -> theorem (Lean); runs are a theorem check in two encodings
Sharpness of ZT (run 1) | tri_gamma tri with ZT restricted
  noZT: 33/33, 9/9, 8/8 SAT | ZTJ (only >= J): 17/33, 1/9, 1/8 SAT | ZTJ1 (only at J): same | ZTnJ: 32/33, 9/9, 6/8 SAT
  ZTP (only above some p_k): 0/33, 0/9, 0/8 | ZTP1 (only above p1; run 2): 0 everywhere
  -> matches the Lean hypothesis (ZT above one landing); ZT at J alone refuted (cex/tri_ZTJ_min.json)
hint-min (P2) | run 1 + free | EXISTS phi; SAT = two closed height-2 elements with no common atom
  closure 6 12 1 40: 38/39; planted 6 5 1 15 3: 8/10; planted 8 4 2 15 3: 10/13 | free: 429 of 1273 stored phi
  -> refuted (cex/hintmin_min.json, |L| 15, H 5)
hint in W and relaxations (P2) | run 4 | cg_copy nouniv (SAT = no colour below every colour-row landing = hint fails)
  closure 6 12 1 40 maxn 30: W 28/33 | Zland 28/33 | DpS 28/33 | DpL 28/33 | TbM 0/33 | TbM Zland 0/33
  world vacuity (vacw): DpS 28/33 | DpL 28/33 | Dp 0/33 (PairSelf's world: empty)
  -> hint refuted in W, W+Zland, W+DpS, W+DpL; TbM is inside D_p (vacuous)
PLS minimal world (P3) | run 3 | cg_copy pls (SAT = PLS fails), planted 6 5 1 15 3
  min (noCGc noTbc noNF noUnb): 15/15 SAT; H8 (planted 8 4 2 15 3): 15/15 SAT | mutant plocal (min): 15/15
  noTbc alone: 12/15 SAT | noNF alone: 0/15 | noCGc alone: 0/15
  -> PLS needs Tb at colour rows; NoFix and ColourGain unused (provisional, one encoding)
```

**Run 5 report:**

```
PLS-Tb (P3) | run 5, exact | EXISTS F in W - NoFix - ColourGain - unboundedness (Tb at colour rows, landings kept);
              SAT = PLS fails | mutant plocal (PairLocal, refuted relative, bank s302) in the same world
  planted 6 5 1 15 3 (H6, |C(m)| 3):     0/15 | mutant 15/15
  planted 8 4 2 15 3 (H8):               0/15 | mutant 15/15
  planted 6 5 4 20 4 (|C(m)| >= 4):      0/20 | mutant not co-run; PairLocal 12/20 in W (brief 303), and W is inside this world
  planted 10 4 3 10 3 (H10):             0/10 | mutant not co-run; PairLocal 6/10 in W (brief 303, sec. 304)
  room: H 6-10, |C(m)| 3-4 | anatomy needs |C'(m)| >= 2 with a non-self atom of C'(m)
  -> provisional (one encoding: a copy of the worker's; the second encoding is owed)
```
Run 5 finished inside the cap (EXIT 0).

**Free analyses (no budget):**
- `free/lam_census*.out` checks NoTriangle-min on Λ(φ) for 2090 stored φ:
  - 0 triangles with K = colours, with K = atoms of Z, and with K = all atoms. Room: 702 / 1134 / 1177 φ have a
    pairwise-meeting triple.
  - With ZT dropped: 2 φ with triangles. They are `bare_kl3_par_min18.json` (φ(J) = ⊥) and
    `i0_icok_A2_plt_xlt_min13.json`.
- `free/hint_census*.out`: the anatomy in §4.

---

## 7. Pushes owed

- **NoTriangle:** none. The worker installs `NoTriangle.lean` and recompiles. Optional: formalize
  `certAtom_of_hintStar` (§3, paper).
- **PLS-Tb:** a second encoding; H 10–12; |C(m)| 4–5; width M 6–7; exact N.
- **hint:** no testable world between W + DpL (fails) and D_p everywhere (empty). A new relaxation is needed, e.g.
  D_p only at joins of two colour-row landings. Its vacuity must be checked first.

## 8. Already failed (do not repeat)

| statement | reason |
|---|---|
| NoTriangle with ZT only at ↑J or at J | run 1, `cex/tri_ZTJ_min.json` (\|L\| 21, H 5) |
| hint in NoTriangle's minimal world | free census 429 φ; `cex/hintmin_min.json` |
| hint in W, W + Zland, W + DpS, W + DpL | run 4 (28/33 each) |
| PLS without Tb at colour rows | run 3 (12/15) |
| "the join of two atom landings self-lands" (located form of hint's anatomy) | 11 of 188 stored atom–atom pairs (samples); signature |
| everything in brief 303 §8 and the frontier §4 | as on file |

## 9. Hard constraints and design rules

- **Closedness is the right invariant for landings.**
  - Every landing of every row is closed (`land_capture`), and closed elements form a Moore family.
  - Statements about several landings at once can drop the rows altogether. Only the closed elements matter (FreeRow
    / GammaLand).
- **ZT is used at one point.** It is the minimal high element of [L₁, T] that φ ⊔ L₁ maps into itself. A proof that
  needs ZT at J is looking at the wrong element.
- **Pairs are not triangles.** Any statement about two landings (hint, PairLocal, NSL) needs the rows: Tb, or D_p at
  some pair-join. Triple statements did not.
- **TbM ⊆ D_p.** Tb at a pair-join row gives λ(m) ≰ m (the argument of `land_not_le`). A world with Tb at every
  height-2 row lies inside PairSelf's world, which is empty on every corpus on file (PairSelf, pushed; run 4 `vacw Dp`
  0/33). UNSAT there is not evidence.

## 10. Formalization order

1. Install `NoTriangle.lean` (`noTriangle_core`, `noTriangle`, `helly_landings`, `sharedAtom`,
   `certAtom_of_hint_pls`); recompile; standard axioms.
2. Optional: `certAtom_of_hintStar` (Helly over colour rows plus landing rows in Z, then
   `certAtom_of_closed`).
3. PLS-Tb's atom leaf, if a proof is found (§5).
4. No `sorry`, no new axioms.

## 11. Expected report

| programme | expected verdict |
|---|---|
| P1 `noTriangle`, `helly_landings`, `sharedAtom` | `proves` (NoTriangle, Helly2, shared atoms are high-column values) |
| P1 `certAtom_of_hint_pls` | `conditional lemma` / `normal form`: CertAtom ⟸ hint ∧ PLS, every branch |
| §2.4 hint ⟺ UnivCol | `restatement` (ladder audit) |
| P2 hint | `vacuous here` with relaxations refuted (W, DpS, DpL, Zland); open step AtomLand |
| P3 PLS-Tb | `provisional` (one encoding; the worker's re-run in an independent encoding is owed), or `refuted` |

## 12. Frontier corrections

1. **§305 NoTriangle-min is proved**, not provisional [P `noTriangle`, `noTriangle_core`].
   - The proof needs ZT above one landing and nothing else of the minimal world. a(⊥) = ⊥, n1, the pair-join,
     colours, Z and the landing of other rows are unused.
   - Remove "expected short proof from monotonicity, a(⊥) = ⊥, ZT". The proof uses neither a(⊥) = ⊥ nor any
     colour.
2. **Helly2 is proved** [P `helly_landings`]. Replace "Helly2 ⟸ NoTriangle [paper]" and "Helly2 provisional,
   1 encoding".
3. **Skeleton.** Replace "CertAtom ⟸ hint ∧ NoTriangle ∧ PLS [P lemmas + paper Helly step] (non-thin branch, W0)" by
   "CertAtom ⟸ hint ∧ PLS [P `certAtom_of_hint_pls`] (W0, every branch)".
4. **hint ⟺ UnivCol over colour rows** [P]. "hint fails in 81 stored W-models" and "UnivCol-in-W refuted" are one
   fact. `cgall_probe nouniv` is the test of ¬hint.
5. **Open steps.** "Open step TriZ" and "D3" are obsolete. "NoTriangle pushed to H 12 … width M 6–7 and exact N
   still owed" is obsolete. "the case where some colour row exits is closed (`exitColour_univ_of_meet`)" is no
   longer needed for Helly.
6. **"NoTriangle over R\*" (brief 303 push) is a theorem** (`noTriangle` takes arbitrary rows).
   Add **CertAtom ⟸ hint\*** (paper: `helly_landings` + `certAtom_of_closed`).
7. **PLS's world.** PLS uses Tb at colour rows; NoFix, ColourGain and unboundedness are unused (runs 3 and 5, one
   encoding). Record PLS as a direct statement in W − NoFix − ColourGain − unboundedness (PLS-Tb).
8. **TbM ⊆ D_p.** Any probe of "W + Tb at height-2 rows" is inside PairSelf's empty world. Mark such UNSAT results
   vacuous.
9. **Definitions §1** should define *closed* (A ≤ φ(A) ⊔ p ⟹ A ≤ p) and Γ(p) = gfp(φ ⊔ p).
   - Add FreeRow and GammaLand as paper normal forms; `gamma_check.py` agrees on 13 217 checks.
   - Room vector: add "atom triangles of height-2 elements per lattice" (`tri_gamma` prints "no room" when there are
     none). Reached: H 14 with 1 lattice, level width 17.
10. **Failure signature, widened.** Single-member and located forms fail; set forms over three landings hold
    unconditionally. Pairwise set forms (hint) fail without D_p. hint's located anatomy ("the join of two atom
    landings self-lands") fails on 11 stored pairs.
11. **§303 "the exit case is closed by `exitColour_univ_of_meet`; TriZ needs three pair-joins in Z"**: the
    distinction is unnecessary. Exits are closed elements like the rest.
