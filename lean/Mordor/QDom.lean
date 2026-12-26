import Mordor.ExitCapture

/-!
# QDom: the next atom's output from an order comparison of least prefixed points (§34.3z³⁹⁸)

`hingeK_U` (HingeRegion.lean) asks for an `F s`-prefixed `T` above both lines, but its proof only reads `hingeTop ≤ T`.
So the hinge output holds at every `T` above SOME `F s`-prefixed point above the two lines. On the 6-cycle triangle the
next atom `t₂`'s least prefixed bound `Q_{t₂}` is such a point for its carried edge `b → j₂₃`; hence NextOutQ(t₁) follows
from `Q_{t₂} ≤ Q_{t₁}` (QDom at `t₁`), and the payoff `jointPrefixTop_of_nextOutQ` applies.

* `hingeTop_le`, `hingeTop_spec`: `hingeTop` is the least `F s`-prefixed bound of the two lines.
* `output_of_hingeTop_le`: region HT ⟹ `b ≤ F s T ⊔ s` for every `T ≥ hingeTop` (no prefixedness of `T`).
* `output_of_dom`: the same for every `T` above an `F s`-prefixed `P` above both lines.
* `nextOutQ_of_dom`: NextOutQ(t₁) in the `sInf` form of `jointPrefixTop_of_nextOutQ`, from `P ≤ Q_{t₁}`.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

theorem hingeTop_le {s L₀ L₁ T : α} (h₀ : L₀ ≤ T) (h₁ : L₁ ≤ T) (hp : F s T ≤ T) :
    hingeTop F s L₀ L₁ ≤ T :=
  sInf_le ⟨h₀, h₁, hp⟩

theorem hingeTop_spec (s L₀ L₁ : α) :
    L₀ ≤ hingeTop F s L₀ L₁ ∧ L₁ ≤ hingeTop F s L₀ L₁ ∧ F s (hingeTop F s L₀ L₁) ≤ hingeTop F s L₀ L₁ := by
  refine ⟨le_sInf fun E hE => hE.1, le_sInf fun E hE => hE.2.1, le_sInf fun E hE => ?_⟩
  exact ((F s).mono (sInf_le hE)).trans hE.2.2

/-- **Hinge output above the hinge top.** Region HT gives `b ≤ F s T ⊔ s` at every `T ≥ hingeTop`. -/
theorem output_of_hingeTop_le {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ L₁ b : α} (hs : height H s + 1 = k)
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → B ≤ hingeTop F s L₀ L₁ → ¬ F s B ≤ s)
    (hc₀ : ∀ A, A ≤ F s A ⊔ L₀ → A ≤ L₀) (hc₁ : ∀ A, A ≤ F s A ⊔ L₁ → A ≤ L₁)
    (h₀ : height H L₀ = k + 1) (h₁ : height H L₁ ≤ k + 1) (hb : height H b = k) (hsb : s ≤ b)
    (hb₀ : b ≤ L₀) (hb₁ : b ≤ L₁) (h10 : ¬ L₁ ≤ L₀) {T : α} (hT : hingeTop F s L₀ L₁ ≤ T) :
    b ≤ F s T ⊔ s := by
  obtain ⟨hU₀, hU₁, hUp⟩ := hingeTop_spec (F := F) s L₀ L₁
  exact (hingeK_U hn hs hne hc₀ hc₁ h₀ h₁ hb hsb hb₀ hb₁ h10 hU₀ hU₁ hUp).trans
    (sup_le_sup_right ((F s).mono hT) s)

/-- **Hinge output above a prefixed point.** -/
theorem output_of_dom {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ L₁ b P T : α} (hs : height H s + 1 = k)
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → B ≤ hingeTop F s L₀ L₁ → ¬ F s B ≤ s)
    (hc₀ : ∀ A, A ≤ F s A ⊔ L₀ → A ≤ L₀) (hc₁ : ∀ A, A ≤ F s A ⊔ L₁ → A ≤ L₁)
    (h₀ : height H L₀ = k + 1) (h₁ : height H L₁ ≤ k + 1) (hb : height H b = k) (hsb : s ≤ b)
    (hb₀ : b ≤ L₀) (hb₁ : b ≤ L₁) (h10 : ¬ L₁ ≤ L₀)
    (hP₀ : L₀ ≤ P) (hP₁ : L₁ ≤ P) (hPp : F s P ≤ P) (hPT : P ≤ T) :
    b ≤ F s T ⊔ s :=
  output_of_hingeTop_le hn hs hne hc₀ hc₁ h₀ h₁ hb hsb hb₀ hb₁ h10 ((hingeTop_le hP₀ hP₁ hPp).trans hPT)

/-- **NextOutQ from QDom.** With `Q₁ = sInf {T | ∀ q ∈ R, ℓ q ≤ T ∧ …}` the least `F t₁`-prefixed bound of the lines over
`t₁`, region HT at the next atom's carried edge (lines `L₀ = λ_b`, `L₁ = λ_{j₂₃}`, target `j₂₃`) and an `F t₂`-prefixed
`P` above both lines with `P ≤ Q₁` (e.g. `P = Q_{t₂}`) give the next atom's output at `Q₁`: the hypothesis `hout` of
`jointPrefixTop_of_nextOutQ`. -/
theorem nextOutQ_of_dom {H k : ℕ} (hn : NoChain α (H + 1)) {t₁ t₂ j₂₃ L₀ L₁ P : α} (ℓ : α → α) (R : Set α)
    (hs : height H t₂ + 1 = k)
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → B ≤ hingeTop F t₂ L₀ L₁ → ¬ F t₂ B ≤ t₂)
    (hc₀ : ∀ A, A ≤ F t₂ A ⊔ L₀ → A ≤ L₀) (hc₁ : ∀ A, A ≤ F t₂ A ⊔ L₁ → A ≤ L₁)
    (h₀ : height H L₀ = k + 1) (h₁ : height H L₁ ≤ k + 1) (hb : height H j₂₃ = k) (hsb : t₂ ≤ j₂₃)
    (hb₀ : j₂₃ ≤ L₀) (hb₁ : j₂₃ ≤ L₁) (h10 : ¬ L₁ ≤ L₀)
    (hP₀ : L₀ ≤ P) (hP₁ : L₁ ≤ P) (hPp : F t₂ P ≤ P)
    (hPQ : P ≤ sInf {T | (∀ q ∈ R, ℓ q ≤ T) ∧ F t₁ T ≤ T}) :
    sInf {T | (∀ q ∈ R, ℓ q ≤ T) ∧ F t₁ T ≤ T} ≠ ⊤ →
      j₂₃ ≤ F t₂ (sInf {T | (∀ q ∈ R, ℓ q ≤ T) ∧ F t₁ T ≤ T}) ⊔ t₂ :=
  fun _ => output_of_dom hn hs hne hc₀ hc₁ h₀ h₁ hb hsb hb₀ hb₁ h10 hP₀ hP₁ hPp hPQ

end Mordor.OrbitHeight
