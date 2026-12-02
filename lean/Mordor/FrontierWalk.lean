import Mordor.PairMeet

/-!
# FrontierWalk: the link step of the frontier walk of a colour pair (§34.3z³¹⁰)

Setting as in `PLSTrap.lean`.  For rows `c, c'` write `u_j = (F c)^[j] ⊤`, `v_k = (F c')^[k] ⊤` and
`D j k = u_j ⊓ v_k` (the staircase).  The high corners form a down-set of index pairs; its *frontier* is the set of
minimal low corners, running from `(i, 0)` (`= λ(c)`) to `(0, i')` (`= λ(c')`).  Between two consecutive frontier
corners sits an inner high corner `Y = D p q` whose right and upper neighbours are low.

* `frontier_link`: for every high corner `Y = D p q`, `φ(Y) ≠ ⊥` (ZT) and `φ(Y) ≤ D (p+1) (q+1)`, which lies below
  both frontier corners adjacent to `Y`.  So consecutive frontier corners share a nonzero `φ`-value of a high element.
* `frontier_link_le`: the same value lies below every corner `D j k` with `j ≤ p + 1`, `k ≤ q + 1`.
* `frontier_link_Z`: if such a corner lies in `Z`, the link value lies in `Z` (so an atom link is a colour).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

theorem frontier_link {H : ℕ} (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥) {c c' : α} {p q : ℕ}
    (hY : 2 < height H ((F c)^[p] (⊤ : α) ⊓ (F c')^[q] (⊤ : α))) :
    F ⊥ ((F c)^[p] (⊤ : α) ⊓ (F c')^[q] (⊤ : α)) ≠ ⊥ ∧
      F ⊥ ((F c)^[p] (⊤ : α) ⊓ (F c')^[q] (⊤ : α)) ≤ (F c)^[p + 1] (⊤ : α) ⊓ (F c')^[q + 1] (⊤ : α) := by
  refine ⟨hne _ hY, le_inf ?_ ?_⟩
  · rw [Function.iterate_succ_apply']
    exact ((F.mono bot_le) _).trans ((F c).monotone inf_le_left)
  · rw [Function.iterate_succ_apply']
    exact ((F.mono bot_le) _).trans ((F c').monotone inf_le_right)

theorem frontier_link_le {H : ℕ} (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥) {c c' : α} {p q j k : ℕ}
    (hY : 2 < height H ((F c)^[p] (⊤ : α) ⊓ (F c')^[q] (⊤ : α))) (hj : j ≤ p + 1) (hk : k ≤ q + 1) :
    F ⊥ ((F c)^[p] (⊤ : α) ⊓ (F c')^[q] (⊤ : α)) ≤ (F c)^[j] (⊤ : α) ⊓ (F c')^[k] (⊤ : α) :=
  (frontier_link hne hY).2.trans (inf_le_inf
    (iter_antitone_of_le (F c).monotone (le_top : F c ⊤ ≤ ⊤) hj)
    (iter_antitone_of_le (F c').monotone (le_top : F c' ⊤ ≤ ⊤) hk))

theorem frontier_link_Z {H : ℕ} (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥) {c c' : α} {p q j k : ℕ}
    (hY : 2 < height H ((F c)^[p] (⊤ : α) ⊓ (F c')^[q] (⊤ : α))) (hj : j ≤ p + 1) (hk : k ≤ q + 1)
    (hz : F ⊥ ((F c)^[j] (⊤ : α) ⊓ (F c')^[k] (⊤ : α)) = ⊥) :
    F ⊥ (F ⊥ ((F c)^[p] (⊤ : α) ⊓ (F c')^[q] (⊤ : α))) = ⊥ :=
  le_bot_iff.1 (((F ⊥).monotone (frontier_link_le hne hY hj hk)).trans hz.le)

end Mordor.OrbitHeight
