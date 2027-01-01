import Mordor.HingeDom
import Mordor.CycleAtom

/-!
# JointDom (brief run 69, §34.3z⁴²⁸): the joint bound as a canonical certificate

`jointBound F c L` is the least column `T` above every line `L (c i)` that is `F m_i`-prefixed at every edge atom
`m_i = c i ⊓ c (i+1)` (the bound `jointAtom_gfp` constructs, named here so that statements can mention it).

* `jointAtom_sInf`: `jointAtom_gfp` with its witness named: under the hypotheses of `jointAtom_gfp`, the joint bound is
  above the lines, is a fixed point of `Φ T = ⨆ i, F m_i T`, and lies below `a F s` for every `s` dominating the
  edge-atom rows at it. (Proof copied from `jointAtom_gfp`, `HingeCover.lean`.)
* `jointDom_iff`: at the joint bound, "`T ≤ F s T`" and "`F m_i T ≤ F s T` for every `i`" are the same condition
  (uses `Φ T = T`). So JointDom is monotone in `s` and needs no diagonal.
* `cga_of_jointDom`: JointDom at `s = a F z` ⟹ every line lies below `a F (a F z)` (CycleGfpARoute form).
* `jointDom_of_au_dir`: (AU) every edge atom lies below `a F z_i` for some `z_i ∈ Z`, and (DIRU) the family
  `F (a F z) T`, `z ∈ Z`, has a greatest member at `z* ∈ Z` ⟹ JointDom at `a F z*`. No cycle hypothesis needed.
* `le_a_of_ty`: TY payoff: `Jt ⊔ y ≤ F y T_y` (T_y the least `F y`-prefixed bound of `Jt ⊔ y`) ⟹ `Jt ≤ a F y`.
* `top_le_a_iff`, `c1World_of_topCore`: on `J_C = ⊤` the gfp certificate is `⊤ ≤ F y ⊤`; TopCore ⟹ C1 (world).
* `c1World_of_jointPost`: if under `HU_1` every cycle has two distinct height-3 points below some `T` with
  `T ≤ F (a F z) T`, `z ∈ R_1`, there is no cycle when `R_3` is tight (via `c1World_of_cycleGfpStage`).
-/

namespace Mordor.OrbitHeight

open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- The joint bound: the least `T` above every line that is prefixed for every edge-atom row. -/
noncomputable def jointBound (F : α →o α →o α) (c : ℕ → α) (L : α → α) : α :=
  sInf {T | (∀ i, L (c i) ≤ T) ∧ ∀ i, F (c i ⊓ c (i + 1)) T ≤ T}

/-- Payoff in one line: a post-fixed column of `F s` lies below `a F s`. -/
theorem le_a_of_post {s T : α} (h : T ≤ F s T) : T ≤ a F s := le_a h

/-- **`jointAtom_gfp` with its witness named.** -/
theorem jointAtom_sInf {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu : HU F H 2 1)
    (hstart : ∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x) :
    (∀ i, L (c i) ≤ jointBound F c L) ∧
      (⨆ i, F (c i ⊓ c (i + 1)) (jointBound F c L)) = jointBound F c L ∧
      ∀ s, (∀ i, F (c i ⊓ c (i + 1)) (jointBound F c L) ≤ F s (jointBound F c L)) →
        jointBound F c L ≤ a F s := by
  classical
  let P : Set α := {T | (∀ i, L (c i) ≤ T) ∧ ∀ i, F (c i ⊓ c (i + 1)) T ≤ T}
  have hTP : ∀ E ∈ P, sInf P ≤ E := fun E hE => sInf_le hE
  have hLT : ∀ i, L (c i) ≤ sInf P := fun i => le_sInf fun E hE => hE.1 i
  have hmT : ∀ i, F (c i ⊓ c (i + 1)) (sInf P) ≤ sInf P := fun i =>
    le_sInf fun E hE => ((F (c i ⊓ c (i + 1))).mono (hTP E hE)).trans (hE.2 i)
  have hJB : jointBound F c L = sInf P := rfl
  rw [hJB]
  set T := sInf P with hTdef
  set Φ := ⨆ i, F (c i ⊓ c (i + 1)) T with hΦ
  have hΦT : Φ ≤ T := iSup_le hmT
  have hle : ∀ i, F (c i ⊓ c (i + 1)) T ≤ Φ := fun i => le_iSup (fun i => F (c i ⊓ c (i + 1)) T) i
  have hcap : ∀ i, c (i + 1) ≤ Φ ⊔ (c i ⊓ c (i + 1)) := by
    intro i
    set m := c i ⊓ c (i + 1) with hm
    have hmB : ∀ B, L (c i) ≤ B → m ≤ B := fun B hB => inf_le_left.trans ((hself i).trans hB)
    have hnle : ¬ L (c (i + 1)) ≤ L (c i) := fun h =>
      hne i (eq_of_le_of_height_ge hn h (by rw [hL, hL]))
    have h := hingeK_U (k := 2) hn (s := m) (L₀ := L (c i)) (L₁ := L (c (i + 1))) (b := c (i + 1))
      (by rw [hat i])
      (fun B hB hLB _ => hu m (by rw [hat i]) B (hmB B hLB) hB)
      (hcl i m inf_le_left) (hcl (i + 1) m inf_le_right) (hL i) (le_of_eq (hL (i + 1))) (hk (i + 1))
      inf_le_right (hedge i) (hself (i + 1)) hnle (hLT i) (hLT (i + 1)) (hmT i)
    exact h.trans (sup_le_sup_right (hle i) m)
  have hprop : ∀ i, c i ⊓ c (i + 1) ≤ Φ → c (i + 1) ≤ Φ := fun i hi => (hcap i).trans (sup_le le_rfl hi)
  obtain ⟨i₀, hi₀⟩ := hstart
  have hP1 : c (i₀ + 1) ⊓ c (i₀ + 2) ≤ Φ := hi₀ _ (inf_le_left.trans (hcap i₀))
  have hall : ∀ d, c (i₀ + 2 + d) ≤ Φ ∧ c (i₀ + 2 + d) ⊓ c (i₀ + 2 + d + 1) ≤ Φ := by
    intro d
    induction d with
    | zero =>
      have h0 : c (i₀ + 2) ≤ Φ := hprop (i₀ + 1) hP1
      exact ⟨by simpa using h0, by simpa using inf_le_left.trans h0⟩
    | succ d ih =>
      have h1 : c (i₀ + 2 + d + 1) ≤ Φ := hprop (i₀ + 2 + d) ih.2
      have e : i₀ + 2 + (d + 1) = i₀ + 2 + d + 1 := by ring
      rw [e]
      exact ⟨h1, inf_le_left.trans h1⟩
  have hrow : ∀ j, c j ≤ Φ := by
    intro j
    rw [← per_mul' hper j (i₀ + 2)]
    have hge : i₀ + 2 ≤ j + n * (i₀ + 2) := by
      have := Nat.le_mul_of_pos_left (i₀ + 2) hn0; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
    rw [hd]; exact (hall d).1
  have hline : ∀ j, L (c j) ≤ Φ := fun j => by
    rw [line_eq_succ_sup hn hk hL hself hedge hne j]; exact sup_le (hrow j) (hrow (j + 1))
  have hG : Φ ∈ P := ⟨hline, fun i => ((F (c i ⊓ c (i + 1))).mono hΦT).trans (hle i)⟩
  have hTΦ : T ≤ Φ := hTP _ hG
  refine ⟨hLT, le_antisymm hΦT hTΦ, fun s hdom => ?_⟩
  exact le_a (hTΦ.trans (iSup_le hdom))

/-- **JointDom, two forms.** Given `Φ T = T` at a column `T`, `T ≤ F s T` iff every edge-atom row is dominated by
`F s` at `T`. -/
theorem jointDom_iff {c : ℕ → α} {T s : α} (hfix : (⨆ i, F (c i ⊓ c (i + 1)) T) = T) :
    T ≤ F s T ↔ ∀ i, F (c i ⊓ c (i + 1)) T ≤ F s T := by
  constructor
  · intro h i
    exact (le_iSup (fun i => F (c i ⊓ c (i + 1)) T) i).trans (hfix.le.trans h)
  · intro h
    calc T = ⨆ i, F (c i ⊓ c (i + 1)) T := hfix.symm
      _ ≤ F s T := iSup_le h

/-- **JointDom ⟹ CycleGfpARoute form.** -/
theorem cga_of_jointDom {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu : HU F H 2 1)
    (hstart : ∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x)
    (z : α) (hz : ∀ i, F (c i ⊓ c (i + 1)) (jointBound F c L) ≤ F (a F z) (jointBound F c L)) :
    ∀ i, L (c i) ≤ a F (a F z) := by
  obtain ⟨hLT, -, hdom⟩ :=
    jointAtom_sInf hn c L n hn0 hper hk hL hself hedge hne hat hcl hu hstart
  exact fun i => (hLT i).trans (hdom (a F z) hz)

/-- **AU ∧ DIRU ⟹ JointDom** (no cycle hypothesis; `T` any column). If every edge atom lies below `a F z_i` for some
`z_i ∈ Z`, and `F (a F z) T ≤ F (a F z*) T` for every `z ∈ Z`, then `a F z*` dominates every edge-atom row at `T`. -/
theorem jointDom_of_au_dir (c : ℕ → α) (T : α) (Z : Set α)
    (hau : ∀ i, ∃ z ∈ Z, c i ⊓ c (i + 1) ≤ a F z)
    (zs : α) (hdir : ∀ z ∈ Z, F (a F z) T ≤ F (a F zs) T) :
    ∀ i, F (c i ⊓ c (i + 1)) T ≤ F (a F zs) T := by
  intro i
  obtain ⟨z, hz, hle⟩ := hau i
  exact (F.mono hle T).trans (hdir z hz)

/-- **JointDom with a post-fixed column ⟹ C1 (world)** (through `c1World_of_cycleGfpStage`). -/
theorem c1World_of_jointPost {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hJD : HU F H 2 1 → Cyc → ∃ x y : α, height H x = 3 ∧ height H y = 3 ∧ y ≠ x ∧
      ∃ z ∈ Rk F 1, ∃ T : α, x ⊔ y ≤ T ∧ T ≤ F (a F z) T)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_cycleGfpStage IH hn Cyc (fun hu hc => by
    obtain ⟨x, y, hx, hy, hne, z, hz, T, hxyT, hT⟩ := hJD hu hc
    exact ⟨x, y, hx, hy, hne, a F z, mem_succ_of_a hz le_rfl, hxyT.trans (le_a hT)⟩) hk1

/-- **TY payoff** (domination-free certificate). Let `T` be the least `F y`-prefixed bound of `Jt ⊔ y`. If
`Jt ⊔ y ≤ F y T`, then `F y T` is itself such a bound, so `T` is post-fixed and `Jt ≤ a F y`. -/
theorem le_a_of_ty (Jt y : α) (h : Jt ⊔ y ≤ F y (sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T})) : Jt ≤ a F y := by
  set T := sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T} with hT
  have hpre : F y T ≤ T := le_sInf fun E hE => ((F y).mono (sInf_le hE)).trans hE.2
  have hmem : F y T ∈ {T | Jt ⊔ y ≤ T ∧ F y T ≤ T} := ⟨h, (F y).mono hpre⟩
  have hTle : T ≤ F y T := sInf_le hmem
  have hJT : Jt ≤ T := le_sInf fun E hE => le_sup_left.trans hE.1
  exact hJT.trans (le_a hTle)

/-- **On `J_C = ⊤` the certificate is `F y ⊤ = ⊤`** (ladder audit): `⊤ ≤ a F y` iff `⊤ ≤ F y ⊤`. -/
theorem top_le_a_iff (y : α) : (⊤ : α) ≤ a F y ↔ (⊤ : α) ≤ F y ⊤ := by
  constructor
  · intro h
    have h1 : a F y = ⊤ := top_le_iff.mp h
    have h2 := row_a (F := F) y
    rw [h1] at h2
    exact h2.ge
  · intro h; exact le_a h

/-- **TopCore ⟹ C1 (world)** on cycles whose lines join to `⊤`. -/
theorem c1World_of_topCore {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hTC : HU F H 2 1 → Cyc → ∃ x y : α, height H x = 3 ∧ height H y = 3 ∧ y ≠ x ∧
      ∃ z ∈ Rk F 1, (⊤ : α) ≤ F (a F z) ⊤)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_jointPost IH hn Cyc (fun hu hc => by
    obtain ⟨x, y, hx, hy, hne, z, hz, htop⟩ := hTC hu hc
    exact ⟨x, y, hx, hy, hne, z, hz, ⊤, le_top, htop⟩) hk1


/-- **HJDa's data give TY** (§34.3z⁴²⁸, worker): the hypotheses of `hingeCoverD_gfp` already put `Jt ⊔ y` below
`F y T_y` (its internal step), so HJDa at `y` (hence HDX, at a rising `z`, `y = a z`) implies TY at `y`. -/
theorem ty_of_hingeCoverD {H : ℕ} (hn : NoChain α (H + 1)) {ι : Sort*} (b0 b1 L0 L1 : ι → α) (Jt y : α)
    (hu : HU F H 2 1)
    (hs : ∀ e, height H (b0 e ⊓ b1 e) = 1)
    (hL0 : ∀ e, height H (L0 e) = 3) (hL1 : ∀ e, height H (L1 e) ≤ 3) (hb : ∀ e, height H (b1 e) = 2)
    (hbL0 : ∀ e, b1 e ≤ L0 e) (hbL1 : ∀ e, b1 e ≤ L1 e) (hnle : ∀ e, ¬ L1 e ≤ L0 e)
    (hcl0 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L0 e → A ≤ L0 e)
    (hcl1 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L1 e → A ≤ L1 e)
    (hLT : ∀ e, L0 e ⊔ L1 e ≤ sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T})
    (hdom : ∀ e, b0 e ⊓ b1 e ⊔ F (b0 e ⊓ b1 e) (sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}) ≤
      F y (sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}))
    (hpre : y ≤ F y (sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}))
    (hcov : ∀ x, y ≤ x → (∀ e, b1 e ≤ x) → Jt ≤ x) :
    Jt ⊔ y ≤ F y (sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}) := by
  classical
  let P : Set α := {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}
  have hTP : ∀ E ∈ P, sInf P ≤ E := fun E hE => sInf_le hE
  have hφT : F y (sInf P) ≤ sInf P := le_sInf fun E hE => ((F y).mono (hTP E hE)).trans hE.2
  have hrow : ∀ e, b1 e ≤ F y (sInf P) := by
    intro e
    have hmb : b0 e ⊓ b1 e ≤ b1 e := inf_le_right
    have hmT : F (b0 e ⊓ b1 e) (sInf P) ≤ F y (sInf P) := le_sup_right.trans (hdom e)
    have h := hingeK_U (k := 2) hn (s := b0 e ⊓ b1 e) (L₀ := L0 e) (L₁ := L1 e) (b := b1 e)
      (by rw [hs e])
      (fun B hB hLB _ => hu (b0 e ⊓ b1 e) (by rw [hs e]) B (hmb.trans ((hbL0 e).trans hLB)) hB)
      (hcl0 e) (hcl1 e) (hL0 e) (hL1 e) (hb e)
      hmb (hbL0 e) (hbL1 e) (hnle e) (le_sup_left.trans (hLT e)) (le_sup_right.trans (hLT e)) (hmT.trans hφT)
    exact h.trans (sup_le hmT (le_sup_left.trans (hdom e)))
  exact sup_le (hcov (F y (sInf P)) hpre hrow) hpre

/-- TY is exactly "the least `F y`-prefixed bound of `Jt ⊔ y` is a fixed point" (§34.3z⁴²⁸, worker). -/
theorem ty_iff_fixed (Jt y : α) :
    Jt ⊔ y ≤ F y (sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}) ↔
      F y (sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}) = sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T} := by
  set T := sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T} with hT
  have hpre : F y T ≤ T := le_sInf fun E hE => ((F y).mono (sInf_le hE)).trans hE.2
  have hJT : Jt ⊔ y ≤ T := le_sInf fun E hE => hE.1
  constructor
  · intro h; exact le_antisymm hpre (sInf_le ⟨h, (F y).mono hpre⟩)
  · intro h; rw [h]; exact hJT

/-- **TopCore in post-fixed form** (§34.3z⁴²⁹, worker): `⊤ ≤ F (a z) ⊤` iff some `w` post-fixed in row `z`
(`w ≤ F z w`) has `⊤ ≤ F w ⊤`.  `F` is monotone in its row and `w ≤ a z` for post-fixed `w`; conversely `a z` is
post-fixed in its own row.  This is the form the brief's encoder (`bk429`, column `TCX`) uses, so its stage literal
occurs only negatively. -/
theorem topCore_iff_post (z : α) : (⊤ : α) ≤ F (a F z) ⊤ ↔ ∃ w, w ≤ F z w ∧ (⊤ : α) ≤ F w ⊤ := by
  constructor
  · intro h; exact ⟨a F z, (row_a (F := F) z).ge, h⟩
  · rintro ⟨w, hw, ht⟩
    exact ht.trans (F.mono (le_a hw) ⊤)

/-- **UF reduction** (§34.3z⁴³⁰, worker): if the hub `u = F ⊥ ⊤` fixes `⊤` in its row (`⊤ ≤ F u ⊤`, UF) and `u ≤ a z`,
then `z` is a TopCore witness.  UF holds in two encodings on the branch `J_C = ⊤` (72–128); the second hypothesis (AU)
is refuted on stored 128-element models, so this covers only part of TopCore. -/
theorem topCore_of_hub (z : α) (huf : (⊤ : α) ≤ F (F ⊥ ⊤) ⊤) (hz : F ⊥ ⊤ ≤ a F z) : (⊤ : α) ≤ F (a F z) ⊤ :=
  huf.trans (F.mono hz ⊤)

end Mordor.OrbitHeight

