import Mordor

/-!
# Hinge436 (brief run 72): the hinge without the second line's closure and without `b`

Reading of `hingeK_gen_U` (HingeRegion.lean) at source:
* `hc₁` (closure of `L₁` under `F s`) is used in exactly one step (`step1`): to show `¬ L₀ ≤ F s U ⊔ L₁`, `U = hingeTop`;
* the height of `b` is used in exactly one step: to turn `ψ ⊔ b` (when `ψ ≰ b`) into `L₀`;
* `L₁` itself enters only through `U` (it makes `U` strictly above `L₀`, so that `U` is a high column).

Dropping both gives the **hinge point**: for ANY `F s`-prefixed `U > L₀` and HT at `s` only on the high columns of
`[L₀, U]`, with `L₀` closed for `F s`, some `ψ` with `s < ψ ≤ L₀` has `ψ ≤ F s U ⊔ s`. No second line, no `b`.

* `hingePoint`: the hinge point (and its witness column).
* `pin_of_noHingePoint`: contradiction form — if `L₀ ⊓ (F s U ⊔ s) ≤ s`, there is a pin `F s w ≤ s` at a high column
  `w ∈ [L₀, U]` (NO HT needed).
* `hingePoint_iff`: `(∃ ψ, s < ψ ∧ ψ ≤ L₀ ∧ ψ ≤ X ⊔ s) ↔ s < L₀ ⊓ (X ⊔ s)` (any lattice).
* `hingeK_sepb`: the `b`-form with `hc₁` replaced by the weaker separation `¬ L₀ ≤ F s U ⊔ b`.
* `sepb_of_closed`: `hc₁` gives the separation at `U = hingeTop F s L₀ L₁` (so `hingeK_U` is a corollary).
* `hingeK_U'`: `hingeK_U` re-derived from `hingeK_sepb` + `sepb_of_closed` (audit of the reading).
* `hingeOut_row`: case (i) and (ii) of the §34.3z⁴³⁵ obstruction at once. For `s ≤ x` and the landing
  `L₀ = (F x)^[i] ⊤` (closed by `landing_closed`) and ANY second point `L₁ ≰ L₀` (the predecessor's line `λ_p` with
  `s ≰ p`, or a second row's line `λ_{c'}` with `λ_c ⊓ λ_{c'} = s` of height 1): HT at `s` on `[L₀, hingeTop s L₀ L₁]`
  gives `s < L₀ ⊓ (F s (hingeTop s L₀ L₁) ⊔ s)`. This is the output **HO** used by the lead of brief run 72.
* `pin_of_noOut_row`: contradiction form at a row (no HT): output fails ⟹ a pin of `s` in the hinge region.
* `hingeOut_cycle`: `hingeOut_row` in the abstract-cycle form of `c1World_of_uStage2top` (closure from `hcl`).
* `c1World_of_hubStageHO`: HubStage_HO (hub in `R_2` from the hinge OUTPUT at the rows through `d`) ⟹ C1 (world),
  through `c1World_of_uStage2top`; `HU_1` discharges the output by `hingeOut_cycle`.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **Hinge point with witness column.** `L₀` closed for `F s`, of height `k + 1`, `s ≤ L₀`, `U` an `F s`-prefixed point
strictly above `L₀`: some high column `w ∈ [L₀, U]` has `F s w ≤ L₀`; and HT at `s` on the high columns of `[L₀, U]`
makes `ψ = F s w ⊔ s` a hinge point: `s < ψ ≤ L₀`, `ψ ≤ F s U ⊔ s`. -/
theorem hingeColumn {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ U : α}
    (hc₀ : ∀ A, A ≤ F s A ⊔ L₀ → A ≤ L₀) (h₀ : height H L₀ = k + 1)
    (hL₀U : L₀ < U) (hUp : F s U ≤ U) :
    ∃ w, L₀ ≤ w ∧ w ≤ U ∧ k + 1 < height H w ∧ F s w ≤ L₀ := by
  classical
  have hUh : k + 1 < height H U := by have := height_strictMono hn hL₀U; omega
  have hex : ∃ n, ∃ w, L₀ ≤ w ∧ w ≤ U ∧ F s w ⊔ L₀ ≤ w ∧ k + 1 < height H w ∧ height H w = n :=
    ⟨_, U, hL₀U.le, le_rfl, sup_le hUp hL₀U.le, hUh, rfl⟩
  obtain ⟨w, hw1, hwU, hwp, hwh, hwn⟩ := Nat.find_spec hex
  have hvlow : height H (F s w ⊔ L₀) ≤ k + 1 := by
    by_contra hvh
    push_neg at hvh
    by_cases heq : F s w ⊔ L₀ = w
    · have := hc₀ w (le_of_eq heq.symm)
      have := (height_strictMono hn).monotone this; omega
    · have hlt := height_strictMono hn (lt_of_le_of_ne hwp heq)
      have hvp : F s (F s w ⊔ L₀) ⊔ L₀ ≤ F s w ⊔ L₀ :=
        sup_le (((F s).mono hwp).trans le_sup_left) le_sup_right
      have := Nat.find_min' hex ⟨F s w ⊔ L₀, le_sup_right, hwp.trans hwU, hvp, hvh, rfl⟩
      omega
  have hvL : L₀ = F s w ⊔ L₀ := eq_of_le_of_height_ge hn le_sup_right (by rw [h₀]; exact hvlow)
  exact ⟨w, hw1, hwU, hwh, hvL ▸ le_sup_left⟩

/-- **Hinge point.** HT at `s` only on the high columns of `[L₀, U]` (any `F s`-prefixed `U > L₀`), `L₀` closed for
`F s`: some `ψ` with `s < ψ ≤ L₀` lies below `F s U ⊔ s`. No second line is closed, no `b` of height `k`. -/
theorem hingePoint {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ U : α}
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → B ≤ U → ¬ F s B ≤ s)
    (hc₀ : ∀ A, A ≤ F s A ⊔ L₀ → A ≤ L₀) (h₀ : height H L₀ = k + 1) (hsL : s ≤ L₀)
    (hL₀U : L₀ < U) (hUp : F s U ≤ U) :
    ∃ ψ, s < ψ ∧ ψ ≤ L₀ ∧ ψ ≤ F s U ⊔ s := by
  obtain ⟨w, hw1, hwU, hwh, hφw⟩ := hingeColumn hn hc₀ h₀ hL₀U hUp
  have hφws : ¬ F s w ≤ s := hne w hwh hw1 hwU
  refine ⟨F s w ⊔ s, lt_of_le_of_ne le_sup_right (fun e => hφws (le_sup_left.trans e.symm.le)),
    sup_le hφw hsL, sup_le_sup_right ((F s).mono hwU) s⟩

/-- `∃ ψ, s < ψ ≤ L ∧ ψ ≤ X ⊔ s` is `s < L ⊓ (X ⊔ s)` (any lattice). -/
theorem hingePoint_iff {s L X : α} :
    (∃ ψ, s < ψ ∧ ψ ≤ L ∧ ψ ≤ X ⊔ s) ↔ s < L ⊓ (X ⊔ s) := by
  constructor
  · rintro ⟨ψ, h1, h2, h3⟩
    exact lt_of_lt_of_le h1 (le_inf h2 h3)
  · intro h
    exact ⟨L ⊓ (X ⊔ s), h, inf_le_left, inf_le_right⟩

/-- **Contradiction form: no hinge point ⟹ a pin in the region** (no HT hypothesis). If `L₀ ⊓ (F s U ⊔ s) ≤ s`, the
hinge column `w ∈ [L₀, U]` is a pin of `s`: `F s w ≤ s`, `w` high. -/
theorem pin_of_noHingePoint {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ U : α}
    (hc₀ : ∀ A, A ≤ F s A ⊔ L₀ → A ≤ L₀) (h₀ : height H L₀ = k + 1)
    (hL₀U : L₀ < U) (hUp : F s U ≤ U) (hno : L₀ ⊓ (F s U ⊔ s) ≤ s) :
    ∃ w, L₀ ≤ w ∧ w ≤ U ∧ k + 1 < height H w ∧ F s w ≤ s := by
  obtain ⟨w, hw1, hwU, hwh, hφw⟩ := hingeColumn hn hc₀ h₀ hL₀U hUp
  exact ⟨w, hw1, hwU, hwh, (le_inf hφw (((F s).mono hwU).trans le_sup_left)).trans hno⟩

/-- **The `b`-form with the separation in place of `hc₁`.** If `¬ L₀ ≤ F s U ⊔ b` then `b ≤ F s U ⊔ s`. -/
theorem hingeK_sepb {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ U b : α} (hs : height H s + 1 = k)
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → B ≤ U → ¬ F s B ≤ s)
    (hc₀ : ∀ A, A ≤ F s A ⊔ L₀ → A ≤ L₀) (h₀ : height H L₀ = k + 1)
    (hb : height H b = k) (hsb : s ≤ b) (hb₀ : b ≤ L₀)
    (hL₀U : L₀ < U) (hUp : F s U ≤ U) (hsep : ¬ L₀ ≤ F s U ⊔ b) : b ≤ F s U ⊔ s := by
  obtain ⟨ψ, hsψ, hψL, hψU⟩ := hingePoint hn hne hc₀ h₀ (hsb.trans hb₀) hL₀U hUp
  by_cases hψb : ψ ≤ b
  · have := height_strictMono hn hsψ
    have e : ψ = b := eq_of_le_of_height_ge hn hψb (by omega)
    exact e ▸ hψU
  · exfalso
    have hblt : b < ψ ⊔ b := lt_of_le_of_ne le_sup_right (fun e => hψb (e ▸ le_sup_left))
    have hle : ψ ⊔ b ≤ L₀ := sup_le hψL hb₀
    have e : ψ ⊔ b = L₀ := eq_of_le_of_height_ge hn hle (by have := height_strictMono hn hblt; omega)
    exact hsep (e ▸ sup_le (hψU.trans (sup_le le_sup_left (hsb.trans le_sup_right))) le_sup_right)

/-- **`hc₁` gives the separation** at `U = hingeTop F s L₀ L₁` (this is `step1` of `hingeK_gen_U`). -/
theorem sepb_of_closed {s L₀ L₁ b : α} (hc₁ : ∀ A, A ≤ F s A ⊔ L₁ → A ≤ L₁) (hb₁ : b ≤ L₁) (h01 : ¬ L₀ ≤ L₁) :
    ¬ L₀ ≤ F s (hingeTop F s L₀ L₁) ⊔ b := by
  intro h
  obtain ⟨hL₀U, hL₁U, hφU⟩ := hingeTop_spec (F := F) s L₀ L₁
  set U := hingeTop F s L₀ L₁
  have hle : F s U ⊔ L₁ ≤ U := sup_le hφU hL₁U
  have hE : U ≤ F s U ⊔ L₁ :=
    hingeTop_le (h.trans (sup_le_sup_left hb₁ _)) le_sup_right (((F s).mono hle).trans le_sup_left)
  exact h01 (hL₀U.trans (hc₁ U hE))

/-- **Audit: `hingeK_U` re-derived** from `hingeK_sepb` and `sepb_of_closed`. -/
theorem hingeK_U' {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ L₁ b : α} (hs : height H s + 1 = k)
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → B ≤ hingeTop F s L₀ L₁ → ¬ F s B ≤ s)
    (hc₀ : ∀ A, A ≤ F s A ⊔ L₀ → A ≤ L₀) (hc₁ : ∀ A, A ≤ F s A ⊔ L₁ → A ≤ L₁)
    (h₀ : height H L₀ = k + 1) (h₁ : height H L₁ ≤ k + 1) (hb : height H b = k) (hsb : s ≤ b)
    (hb₀ : b ≤ L₀) (hb₁ : b ≤ L₁) (h10 : ¬ L₁ ≤ L₀)
    {T : α} (hT₀ : L₀ ≤ T) (hT₁ : L₁ ≤ T) (hTp : F s T ≤ T) : b ≤ F s T ⊔ s := by
  have h01 : ¬ L₀ ≤ L₁ := fun h => h10 (le_of_eq (eq_of_le_of_height_ge hn h (by omega)).symm)
  obtain ⟨hL₀U, hL₁U, hφU⟩ := hingeTop_spec (F := F) s L₀ L₁
  have hlt : L₀ < hingeTop F s L₀ L₁ := lt_of_le_of_ne hL₀U (fun e => h10 (e ▸ hL₁U))
  have h := hingeK_sepb hn hs hne hc₀ h₀ hb hsb hb₀ hlt hφU (sepb_of_closed hc₁ hb₁ h01)
  exact h.trans (sup_le_sup_right ((F s).mono (hingeTop_le hT₀ hT₁ hTp)) s)

/-- **Hinge output at a row through `s`, any second point** (both §34.3z⁴³⁵ obstructions). `s ≤ x`, `L₀ = (F x)^[i] ⊤`
of height `k + 1` (closed for `F s` by `landing_closed`), `L₁ ≰ L₀` arbitrary (no closure, no common point of height
`k`): HT at `s` on the high columns of `[L₀, hingeTop F s L₀ L₁]` gives `s < L₀ ⊓ (F s (hingeTop F s L₀ L₁) ⊔ s)`. -/
theorem hingeOut_row {H k : ℕ} (hn : NoChain α (H + 1)) {s x L₁ : α} {i : ℕ} (hsx : s ≤ x)
    (h₀ : height H ((F x)^[i] (⊤ : α)) = k + 1) (hxL : x ≤ (F x)^[i] (⊤ : α))
    (h10 : ¬ L₁ ≤ (F x)^[i] (⊤ : α))
    (hne : ∀ B, k + 1 < height H B → (F x)^[i] (⊤ : α) ≤ B → B ≤ hingeTop F s ((F x)^[i] (⊤ : α)) L₁ →
      ¬ F s B ≤ s) :
    s < (F x)^[i] (⊤ : α) ⊓ (F s (hingeTop F s ((F x)^[i] (⊤ : α)) L₁) ⊔ s) := by
  obtain ⟨hL₀U, hL₁U, hφU⟩ := hingeTop_spec (F := F) s ((F x)^[i] (⊤ : α)) L₁
  have hlt : (F x)^[i] (⊤ : α) < hingeTop F s ((F x)^[i] (⊤ : α)) L₁ :=
    lt_of_le_of_ne hL₀U (fun e => h10 (e ▸ hL₁U))
  have hc₀ : ∀ A, A ≤ F s A ⊔ (F x)^[i] (⊤ : α) → A ≤ (F x)^[i] (⊤ : α) := fun _ hA => landing_closed hsx hA
  exact hingePoint_iff.mp (hingePoint hn hne hc₀ h₀ (hsx.trans hxL) hlt hφU)

/-- **Contradiction form at a row** (no HT): if the output fails, `s` has a pin in the hinge region. -/
theorem pin_of_noOut_row {H k : ℕ} (hn : NoChain α (H + 1)) {s x L₁ : α} {i : ℕ} (hsx : s ≤ x)
    (h₀ : height H ((F x)^[i] (⊤ : α)) = k + 1) (h10 : ¬ L₁ ≤ (F x)^[i] (⊤ : α))
    (hno : (F x)^[i] (⊤ : α) ⊓ (F s (hingeTop F s ((F x)^[i] (⊤ : α)) L₁) ⊔ s) ≤ s) :
    ∃ w, (F x)^[i] (⊤ : α) ≤ w ∧ w ≤ hingeTop F s ((F x)^[i] (⊤ : α)) L₁ ∧ k + 1 < height H w ∧ F s w ≤ s := by
  obtain ⟨hL₀U, hL₁U, hφU⟩ := hingeTop_spec (F := F) s ((F x)^[i] (⊤ : α)) L₁
  have hlt : (F x)^[i] (⊤ : α) < hingeTop F s ((F x)^[i] (⊤ : α)) L₁ :=
    lt_of_le_of_ne hL₀U (fun e => h10 (e ▸ hL₁U))
  exact pin_of_noHingePoint hn (fun _ hA => landing_closed hsx hA) h₀ hlt hφU hno

/-- **XH2 ⟹ HO at a cycle row, in the repository's abstract-cycle form.** For the cycle data of
`c1World_of_uStage2top` (lines `L (c i)` of height 3, closed for every `F t` with `t ≤ c i`, consecutive lines distinct),
and `s ≤ c (i+1)`, HT at `s` on the high columns of the hinge region `[L (c (i+1)), hingeTop F s (L (c (i+1))) (L (c i))]`
gives the hinge output `s < L (c (i+1)) ⊓ (F s U ⊔ s)`. No closure of the predecessor's line, no height-2 point. -/
theorem hingeOut_cycle {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α)
    (hL : ∀ i, height H (L (c i)) = 3) (hself : ∀ i, c i ≤ L (c i)) (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i)) {s : α} (i : ℕ) (hs : s ≤ c (i + 1))
    (hreg : ∀ B, 3 < height H B → L (c (i + 1)) ≤ B → B ≤ hingeTop F s (L (c (i + 1))) (L (c i)) → ¬ F s B ≤ s) :
    s < L (c (i + 1)) ⊓ (F s (hingeTop F s (L (c (i + 1))) (L (c i))) ⊔ s) := by
  obtain ⟨hL₀U, hL₁U, hφU⟩ := hingeTop_spec (F := F) s (L (c (i + 1))) (L (c i))
  have h10 : ¬ L (c i) ≤ L (c (i + 1)) := fun h =>
    hne i (eq_of_le_of_height_ge hn h (by rw [hL i, hL (i + 1)])).symm
  have hlt : L (c (i + 1)) < hingeTop F s (L (c (i + 1))) (L (c i)) :=
    lt_of_le_of_ne hL₀U (fun e => h10 (e ▸ hL₁U))
  exact hingePoint_iff.mp (hingePoint (k := 2) hn hreg (hcl (i + 1) s hs) (hL (i + 1)) (hs.trans (hself (i + 1)))
    hlt hφU)

/-- **HubStage_HO ⟹ C1 (world) on `J_C = ⊤`** (conditional payoff of brief run 72's lead). If under `HU_1` every cycle
gives the abstract cycle data of `c1World_of_uStage2top` and the hub `u = F ⊥ ⊤` enters `R_2` as soon as the hinge
OUTPUT holds at every row through `d = F ⊥ u` (when `d` has height `≤ 1`), then there is no cycle when `R_3` is tight.
The hypothesis asks `u ∈ R_2` from the output only; the HT at `d` that `HU_1` supplies is consumed by `hingeOut_cycle`. -/
theorem c1World_of_hubStageHO {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hcyc : HU F H 2 1 → Cyc → ∃ (c : ℕ → α) (L : α → α) (n : ℕ), 0 < n ∧ (∀ i, c (i + n) = c i) ∧
      (∀ i, height H (c i) = 2) ∧ (∀ i, height H (L (c i)) = 3) ∧ (∀ i, c i ≤ L (c i)) ∧
      (∀ i, c (i + 1) ≤ L (c i)) ∧ (∀ i, L (c (i + 1)) ≠ L (c i)) ∧
      (∀ i, height H (c i ⊓ c (i + 1)) = 1) ∧
      (∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i)) ∧
      (∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x) ∧
      (∀ x, (∀ i, c i ≤ x) → (⊤ : α) ≤ x) ∧
      ((∀ i, F ⊥ (F ⊥ ⊤) ≤ c (i + 1) → height H (F ⊥ (F ⊥ ⊤)) ≤ 1 →
          F ⊥ (F ⊥ ⊤) < L (c (i + 1)) ⊓ (F (F ⊥ (F ⊥ ⊤)) (hingeTop F (F ⊥ (F ⊥ ⊤)) (L (c (i + 1))) (L (c i)))
            ⊔ F ⊥ (F ⊥ ⊤))) → F ⊥ ⊤ ∈ Rk F 2))
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_uStage2top IH hn Cyc (fun hu hc => by
    obtain ⟨c, L, n, hn0, hper, hk, hL, hself, hedge, hne, hat, hcl, hstart, htop, hHO⟩ := hcyc hu hc
    refine ⟨c, L, n, hn0, hper, hk, hL, hself, hedge, hne, hat, hcl, hstart, htop, hHO fun i hd hdh => ?_⟩
    exact hingeOut_cycle hn c L hL hself hne hcl i hd fun B hB h0 _ =>
      hu _ hdh B (hd.trans ((hself (i + 1)).trans h0)) hB) hk1

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.hingeColumn
#print axioms Mordor.OrbitHeight.hingePoint
#print axioms Mordor.OrbitHeight.hingePoint_iff
#print axioms Mordor.OrbitHeight.pin_of_noHingePoint
#print axioms Mordor.OrbitHeight.hingeK_sepb
#print axioms Mordor.OrbitHeight.sepb_of_closed
#print axioms Mordor.OrbitHeight.hingeK_U'
#print axioms Mordor.OrbitHeight.hingeOut_row
#print axioms Mordor.OrbitHeight.pin_of_noOut_row
#print axioms Mordor.OrbitHeight.hingeOut_cycle
#print axioms Mordor.OrbitHeight.c1World_of_hubStageHO
