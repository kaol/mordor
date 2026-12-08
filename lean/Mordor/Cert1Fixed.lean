import Mordor.SinkKHint

/-!
# Cert1Fixed: a Cert1 row gives a μ-fixed atom (§34.3z³²⁸)

Setting W0 (`a(⊥) = ⊥`, `R_2` tight, `2 < h(⊤)`).  A **Cert1 row** is `x ∈ Z` whose landing `L = λ(x)` leaves `Z` with exit
colour below `x` (`F(⊥, L) ≤ x`).

* `fixed_of_cert1`: the exit colour `q = F(⊥, L)` of a Cert1 row is μ-fixed: row `q` first lands at `L` and `F(⊥, L) = q`.
  (`exit_atom` + `exitFixed_of_dom`.)  This formalizes the paper step "Cert1 ⟹ CertAtom" of §34.3z²⁷³.
* `certAtom_of_cert1Row`: the same in the form of CertAtom's conclusion.

Use (§34.3z³²⁸): TCX — every 2-cycle of atom landings has a frontier pair-join that self-lands, lands at a self-landing
pair-join, or is a Cert1 row — together with NoFix gives the 2-cycle base TCB of SKUL.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

theorem fixed_of_cert1 {H : ℕ} (hn : NoChain α (H + 1)) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (ha : a F ⊥ = ⊥)
    (htop : 2 < height H (⊤ : α)) {x : α} (hx : F ⊥ x = ⊥) {i : ℕ}
    (hi : height H ((F x)^[i] (⊤ : α)) ≤ 2) (hmin : ∀ j < i, 2 < height H ((F x)^[j] (⊤ : α)))
    (hex : F ⊥ ((F x)^[i] (⊤ : α)) ≠ ⊥) (hdom : F ⊥ ((F x)^[i] (⊤ : α)) ≤ x) :
    height H (F ⊥ ((F x)^[i] (⊤ : α))) = 1 ∧ F ⊥ (F ⊥ ((F x)^[i] (⊤ : α))) = ⊥ ∧
    ∃ k, (F (F ⊥ ((F x)^[i] (⊤ : α))))^[k] (⊤ : α) = (F x)^[i] (⊤ : α) ∧
      (∀ j < k, 2 < height H ((F (F ⊥ ((F x)^[i] (⊤ : α))))^[j] (⊤ : α))) ∧
      F ⊥ ((F (F ⊥ ((F x)^[i] (⊤ : α))))^[k] (⊤ : α)) = F ⊥ ((F x)^[i] (⊤ : α)) := by
  have hxR : x ∈ Rk F 1 := (mem_one_iff ha).2 hx
  obtain ⟨h2, h1, h0⟩ := exit_atom hn hk2 ha hxR htop hi hmin hex
  exact ⟨h1, h0, exitFixed_of_dom hn hk2 rfl h2 h1 ((mem_one_iff ha).2 h0) hdom rfl⟩

/-- **Cert1 ⟹ CertAtom** (W0): a Cert1 row gives a μ-fixed atom of `R_1`. -/
theorem certAtom_of_cert1Row {H : ℕ} (hn : NoChain α (H + 1)) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (ha : a F ⊥ = ⊥)
    (htop : 2 < height H (⊤ : α)) {x : α} (hx : F ⊥ x = ⊥) {i : ℕ}
    (hi : height H ((F x)^[i] (⊤ : α)) ≤ 2) (hmin : ∀ j < i, 2 < height H ((F x)^[j] (⊤ : α)))
    (hex : F ⊥ ((F x)^[i] (⊤ : α)) ≠ ⊥) (hdom : F ⊥ ((F x)^[i] (⊤ : α)) ≤ x) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 ∧
      (∀ j < k, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[k] (⊤ : α)) = q := by
  obtain ⟨h1, h0, k, hk, hmink, hfix⟩ := fixed_of_cert1 hn hk2 ha htop hx hi hmin hex hdom
  exact ⟨_, (mem_one_iff ha).2 h0, h1, k, by rw [hk]; exact hi, hmink, hfix⟩

end Mordor.OrbitHeight
