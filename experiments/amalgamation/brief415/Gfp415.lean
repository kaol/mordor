import Mordor.JoinBridge

/-!
# Gfp415 (brief run 64, outside briefer): the gfp form of JBridge

JBridge(2) asks for a flat `y` (`F ⊥ y = ⊥`) with `J ≤ F y J`. Its only use is `le_a` followed by
`mem_two_of_flatLine_gfp`, so the weaker statement with `J ≤ a F y` (the gfp of row `y`) already gives `J ∈ R_2` and the
C1 payoff. With `a ⊥ = ⊥` (the bi-fixed world) and HU_0 at the column `J`, `J ∈ R_2` is exactly this gfp bridge or
`b J` flat (`mem_two_iff_of_aBot`).

* `gfpBridge_of_joinBridge`: JBridge ⟹ GfpBridge.
* `c1World_of_gfpBridge`: GfpBridge(2) ⟹ C1 (world).
* `mem_two_iff_gfpBridge`: with `a ⊥ = ⊥` and `F ⊥ J ≠ ⊥`, `J ∈ R_2 ↔ GfpBridge ∨ F ⊥ (b J) = ⊥`.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- JBridge ⟹ GfpBridge. -/
theorem gfpBridge_of_joinBridge {J y : α} (hJ : J ≤ F y J) : J ≤ a F y := le_a hJ

/-- **GfpBridge(2) ⟹ C1 (world).** -/
theorem c1World_of_gfpBridge {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hGB : HU F H 2 1 → Cyc →
      ∃ x y J w : α, height H x = 3 ∧ height H y = 3 ∧ y ≠ x ∧ x ⊔ y ≤ J ∧ F ⊥ w = ⊥ ∧ J ≤ a F w)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_joinStage3 IH hn Cyc
    (fun hu hc => by
      obtain ⟨x, y, J, w, hx, hy, hne, hxy, hw, hJ⟩ := hGB hu hc
      exact ⟨x, y, J, hx, hy, hne, hxy, Rk_mono (show 2 ≤ 3 by decide) (mem_two_of_flatLine_gfp hw hJ)⟩) hk1

/-- With `a ⊥ = ⊥` and `F ⊥ J ≠ ⊥` (HU_0 at a high `J`), `J ∈ R_2` is the gfp bridge or `b J` flat. -/
theorem mem_two_iff_gfpBridge (haB : a F ⊥ = ⊥) {J : α} (hJ : F ⊥ J ≠ ⊥) :
    J ∈ Rk F 2 ↔ (∃ y, F ⊥ y = ⊥ ∧ J ≤ a F y) ∨ F ⊥ (b F J) = ⊥ := by
  rw [mem_two_iff_of_aBot haB]
  constructor
  · rintro (h | h | h)
    · exact absurd h hJ
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.gfpBridge_of_joinBridge
#print axioms Mordor.OrbitHeight.c1World_of_gfpBridge
#print axioms Mordor.OrbitHeight.mem_two_iff_gfpBridge
