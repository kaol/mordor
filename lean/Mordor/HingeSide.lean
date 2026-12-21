import Mordor.EdgeJoin

/-!
# HingeSide: the hinge lemma in both orientations (§34.3z³⁸¹)

At an edge `c → e` of a cycle of height-`k` rows, both lines `λ_c`, `λ_e` have height `k + 1` and lie above `e`. So
`hingeK_gen_w` applies with either line as `L₀`: it gives a hinge column `w₀ ∈ [λ_e, T]` and a hinge column
`w₁ ∈ [λ_c, T]`, each with `s < F s w ⊔ s ≤ e`. TargetPin(2) used only the first; the §34.3z³⁸¹ counterexample
`s381_targetpin_hu0_k2_c722_18` carries its pin at a hinge column of the second orientation.

* `hinge_both`: the two hinge columns.
* `sidePin_contra`: under `HU_1` no pin (`F a B ≤ a`, `h a ≤ 1`, `a ≤ B`, `h B ≥ k + 2`) exists at any column, so
  SidePin(2) and HingeSide(2) (an all-bare cycle under `HU_0` with no depth-1 cycle has an edge with a pin at a column
  `B ≤ J` above `λ_c` or `λ_e`, resp. at a hinge column of either orientation) imply EdgeJoinBridge(2).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **The hinge lemma in both orientations.** Two distinct closed lines of height `k + 1` above a height-`k` element
`b ≥ s`, both with the `HT`-type nonfixedness of `F s` above them, and a common `F s`-prefixed upper bound `T`: each line
carries a hinge column below `T` whose `F s`-value lands in `(s, b]`. -/
theorem hinge_both {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ L₁ b : α}
    (hne₀ : ∀ B, k + 1 < height H B → L₀ ≤ B → ¬ F s B ≤ s)
    (hne₁ : ∀ B, k + 1 < height H B → L₁ ≤ B → ¬ F s B ≤ s)
    (hc₀ : ∀ A, A ≤ F s A ⊔ L₀ → A ≤ L₀) (hc₁ : ∀ A, A ≤ F s A ⊔ L₁ → A ≤ L₁)
    (h₀ : height H L₀ = k + 1) (h₁ : height H L₁ = k + 1) (hb : height H b = k) (hsb : s ≤ b)
    (hb₀ : b ≤ L₀) (hb₁ : b ≤ L₁) (hne : L₀ ≠ L₁)
    {T : α} (hT₀ : L₀ ≤ T) (hT₁ : L₁ ≤ T) (hTp : F s T ≤ T) :
    (∃ w, L₀ ≤ w ∧ w ≤ T ∧ k + 1 < height H w ∧ F s w ≤ L₀ ∧ s < F s w ⊔ s ∧ F s w ⊔ s ≤ b) ∧
    (∃ w, L₁ ≤ w ∧ w ≤ T ∧ k + 1 < height H w ∧ F s w ≤ L₁ ∧ s < F s w ⊔ s ∧ F s w ⊔ s ≤ b) := by
  have h10 : ¬ L₁ ≤ L₀ := fun h => hne (eq_of_le_of_height_ge hn h (by omega)).symm
  have h01 : ¬ L₀ ≤ L₁ := fun h => hne (eq_of_le_of_height_ge hn h (by omega))
  exact ⟨hingeK_gen_w hn hne₀ hc₀ hc₁ h₀ (le_of_eq h₁) hb hsb hb₀ hb₁ h10 hT₀ hT₁ hTp,
    hingeK_gen_w hn hne₁ hc₁ hc₀ h₁ (le_of_eq h₀) hb hsb hb₁ hb₀ h01 hT₁ hT₀ hTp⟩

/-- **No pin under `HU_1`, at any high column.** The payoff of SidePin(2) and HingeSide(2): the pin they produce at a
column of height `≥ k + 2` contradicts `HU_1` directly. -/
theorem sidePin_contra {H k : ℕ} (hu : HU F H k 1) {a B : α} (ha : height H a ≤ 1) (haB : a ≤ B)
    (hB : k + 1 < height H B) (hfix : F a B ≤ a) : False :=
  hu a ha B haB hB hfix

end Mordor.OrbitHeight
