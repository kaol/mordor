import Mordor.PLSTrap

/-!
# PairMeet: hint is "colour-row landings pairwise share an atom of Z" (brief run 25, ladder audit)

Setting as in `PLSTrap.lean`.  `hint` (the hypothesis of `certAtom_of_hint`) asks for a shared *colour* (an atom of `Z`
that is a value of `φ = F ⊥`).  `PairMeetZ` asks only for a shared atom of `Z`.

* `certAtom_of_pairMeet` (W0, every branch): PairMeetZ gives CertAtom.
  Proof (contradiction mode, NoFix available): for colours `c, c'` with landings `L, L'` sharing the atom `x ∈ Z`:
  `L = L'`: `colourGain` at row `c` gives a colour below `L`;
  `L` (or `L'`) of height `≤ 1`: it is `x`, and `colourGain` at that row makes `x` a `φ`-value;
  both of height 2 and distinct: `sharedAtom` makes `x` a `φ`-value.  Then `certAtom_of_hint`.
The converse (hint ⟹ PairMeetZ) is immediate, so in W0 ∧ NoFix the two statements are the same rung.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

theorem certAtom_of_pairMeet {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    (hpm : ∀ c c' : α, height H c = 1 → F ⊥ c = ⊥ → (∃ w, F ⊥ w = c) →
      height H c' = 1 → F ⊥ c' = ⊥ → (∃ w, F ⊥ w = c') → ∀ k k',
      height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      height H ((F c')^[k'] (⊤ : α)) ≤ 2 → (∀ j < k', 2 < height H ((F c')^[j] (⊤ : α))) →
      ∃ x, height H x = 1 ∧ F ⊥ x = ⊥ ∧ x ≤ (F c)^[k] (⊤ : α) ∧ x ≤ (F c')^[k'] (⊤ : α)) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 ∧
      (∀ j < k, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[k] (⊤ : α)) = q := by
  classical
  by_contra hno
  apply hno
  have hR12 : Rk F 1 ⊆ Rk F 2 := Rk_mono (F := F) (by norm_num)
  have hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2 := fun z hz => hk2 z (hR12 ((mem_one_iff ha).2 hz))
  have hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥ := fun B hB h => by have := hZT B h; omega
  refine certAtom_of_hint hn ha hk2 htop ?_
  intro c c' hc1 hc0 hcw hc'1 hc'0 hc'w k k' hk hmk hk' hmk'
  obtain ⟨x, hx1, hx0, hxL, hxL'⟩ := hpm c c' hc1 hc0 hcw hc'1 hc'0 hc'w k k' hk hmk hk' hmk'
  -- a row landing exactly at the atom `x` makes `x` a `φ`-value (ColourGain)
  have cgAt : ∀ (r : α) (i : ℕ), height H ((F r)^[i] (⊤ : α)) ≤ 2 → (∀ j < i, 2 < height H ((F r)^[j] (⊤ : α))) →
      (F r)^[i] (⊤ : α) = x → ∃ w, F ⊥ w = x := by
    intro r i hi hmi he
    obtain ⟨w, hw1, -, hwL, -⟩ := colourGain hn ha hk2 htop hno hi hmi
    rw [he] at hwL
    exact ⟨w, eq_of_le_of_height_ge hn hwL (by omega)⟩
  by_cases hEq : (F c)^[k] (⊤ : α) = (F c')^[k'] (⊤ : α)
  · obtain ⟨w, hw1, hw0, hwL, -⟩ := colourGain hn ha hk2 htop hno hk hmk
    exact ⟨F ⊥ w, hw1, hw0, ⟨w, rfl⟩, hwL, hEq ▸ hwL⟩
  by_cases hL1 : height H ((F c)^[k] (⊤ : α)) ≤ 1
  · have e : x = (F c)^[k] (⊤ : α) := eq_of_le_of_height_ge hn hxL (by omega)
    exact ⟨x, hx1, hx0, cgAt c k hk hmk e.symm, hxL, hxL'⟩
  by_cases hL1' : height H ((F c')^[k'] (⊤ : α)) ≤ 1
  · have e : x = (F c')^[k'] (⊤ : α) := eq_of_le_of_height_ge hn hxL' (by omega)
    exact ⟨x, hx1, hx0, cgAt c' k' hk' hmk' e.symm, hxL, hxL'⟩
  have h21 : ¬ (F c')^[k'] (⊤ : α) ≤ (F c)^[k] (⊤ : α) := fun h =>
    hEq (eq_of_le_of_height_ge hn h (by omega)).symm
  obtain ⟨w, -, -, hwx⟩ := sharedAtom hn (fun B hB _ => hne B hB) (fun A hA => land_capture le_rfl hA)
    (fun A hA => land_capture le_rfl hA) (by omega) hk' hx1 hxL hxL' h21
  exact ⟨x, hx1, hx0, ⟨w, hwx⟩, hxL, hxL'⟩

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.certAtom_of_pairMeet
