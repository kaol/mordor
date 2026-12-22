import Mordor.Hub

/-!
# HubSplit: the bridge case split at the hub `u = F(⊥, ⊤)` (§34.3z³⁸³)

BridgeAny(2) splits on whether the hub is flat.
* `u` flat (`F ⊥ u = ⊥`): FullU(2) (`F u ⊤ = ⊤`, exact runs) makes `u` itself a bridge.
* `u` not flat: ResLine(2) (some cycle line is a bridge, exact runs) supplies the bridge.

`topBandA2_of_fullU_resLine`: the two statements together give TopBandA(2), hence C1 in the world at `k = 2`
(`c1World_of_fullU_resLine`). Both hypotheses are conjectures (`docs/frontier.md`).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **FullU(2) ∧ ResLine(2) ⟹ TopBandA(2).** `IsCyc` is any cycle predicate and `L` any line map. If under `HU_1` every
cycle forces `F u ⊤ = ⊤` (`u = F ⊥ ⊤`), and, when `u` is not flat, has a row whose line is a bridge, then `HU_1` with no
full row in `R_1` excludes every cycle. -/
theorem topBandA2_of_fullU_resLine {H : ℕ} (IsCyc : Set α → Prop) (L : α → α)
    (hFU : HU F H 2 1 → ∀ S, IsCyc S → F (F ⊥ (⊤ : α)) ⊤ = ⊤)
    (hRL : HU F H 2 1 → ∀ S, IsCyc S → F ⊥ (F ⊥ (⊤ : α)) ≠ ⊥ →
      ∃ c ∈ S, F ⊥ (L c) = ⊥ ∧ F (L c) (⊤ : α) = ⊤) :
    HU F H 2 1 → (∀ r ∈ Rk F 1, F r (⊤ : α) ≠ ⊤) → ¬ ∃ S, IsCyc S := by
  rintro hu hnf ⟨S, hS⟩
  by_cases hp : F ⊥ (F ⊥ (⊤ : α)) = ⊥
  · exact hnf _ (flat_bot_mem_one (le_of_eq hp)) (hFU hu S hS)
  · obtain ⟨c, -, hfl, hfu⟩ := hRL hu S hS hp
    exact hnf _ (flat_bot_mem_one (le_of_eq hfl)) hfu

/-- **C1 in the world at `k = 2` from FullU(2) and ResLine(2)**: C1(world) ⟸ TopBandA(2) ⟸ FullU(2) ∧ ResLine(2). -/
theorem c1World_of_fullU_resLine {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1))
    (IsCyc : Set α → Prop) (L : α → α)
    (hFU : HU F H 2 1 → ∀ S, IsCyc S → F (F ⊥ (⊤ : α)) ⊤ = ⊤)
    (hRL : HU F H 2 1 → ∀ S, IsCyc S → F ⊥ (F ⊥ (⊤ : α)) ≠ ⊥ →
      ∃ c ∈ S, F ⊥ (L c) = ⊥ ∧ F (L c) (⊤ : α) = ⊤)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) (htop : (⊤ : α) ∉ Rk F 3) : ¬ ∃ S, IsCyc S :=
  c1World_of_topBandA (k := 2) IH hn (by norm_num) _ (topBandA2_of_fullU_resLine IsCyc L hFU hRL) hk1 htop

end Mordor.OrbitHeight
