import Mordor.SelfWalk

/-!
# WalkAcyclic: SelfStarLand from an acyclic self-colour walk (§34.3z³²²)

* `wellFounded_of_acyclic`: on a finite type, a relation whose transitive closure is irreflexive (no directed cycle)
  is well-founded.
* `walkRel`: the self-colour walk relation of `selfStarLand_of_wf` (SelfWalk.lean), named.
* `selfStarLand_of_acyclic` ([Finite α]): if the walk has no directed cycle, some self-colour landing in `Z` is a star
  (in the sense of `selfStarLand_of_wf`).  With `selfZExist` this is **KEdge ⟸ WalkAcyclic** on finite lattices.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

theorem wellFounded_of_acyclic {β : Type*} [Finite β] (r : β → β → Prop)
    (hac : ∀ x, ¬ Relation.TransGen r x x) : WellFounded r := by
  haveI : IsTrans β (Relation.TransGen r) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  haveI : IsIrrefl β (Relation.TransGen r) := ⟨hac⟩
  exact Subrelation.wf (fun hxy => Relation.TransGen.single hxy) (Finite.wellFounded_of_trans_of_irrefl _)

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- The self-colour walk relation (`e` is a walk successor of `c`), as in `selfStarLand_of_wf`. -/
def walkRel (F : α →o α →o α) (H : ℕ) (Col : α → Prop) (k : α → ℕ) (Sm : α → Set α) : α → α → Prop :=
  fun e c =>
    (Col c ∧ c ≤ (F c)^[k c] (⊤ : α) ∧ F ⊥ ((F c)^[k c] (⊤ : α)) = ⊥) ∧
    (Col e ∧ e ≤ (F e)^[k e] (⊤ : α) ∧ F ⊥ ((F e)^[k e] (⊤ : α)) = ⊥) ∧
    e ≤ (F c)^[k c] (⊤ : α) ∧ (F e)^[k e] (⊤ : α) ≠ (F c)^[k c] (⊤ : α) ∧
    (∀ q ∈ Sm ((F c)^[k c] (⊤ : α)), ¬ q ≤ (F e)^[k e] (⊤ : α)) ∧ ∃ w, 2 < height H w ∧ F ⊥ w = e

/-- **SelfStarLand ⟸ WalkAcyclic** (finite lattices). -/
theorem selfStarLand_of_acyclic [Finite α] {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    (Col : α → Prop) (hCol1 : ∀ x, Col x → height H x = 1) (k : α → ℕ)
    (hlow : ∀ x, Col x → height H ((F x)^[k x] (⊤ : α)) ≤ 2)
    (hCG : ∀ x, Col x → ∃ d, Col d ∧ d ≠ x ∧ d ≤ (F x)^[k x] (⊤ : α))
    (hkb : ∀ x y, Col x → Col y → y ≤ (F x)^[k x] (⊤ : α) →
      ∃ e, Col e ∧ e ≤ (F x)^[k x] (⊤ : α) ∧ e ≤ (F y)^[k y] (⊤ : α))
    (hNF : ∀ x, Col x → F ⊥ ((F x)^[k x] (⊤ : α)) ≠ x)
    (Sm : α → Set α) (hSm : ∀ m, ∀ q ∈ Sm m, height H q = 1 ∧ q ≤ m)
    (hSdef : ∀ q m, Col q → q ≤ m → (F q)^[k q] (⊤ : α) = m → q ∈ Sm m)
    (hac : ∀ x, ¬ Relation.TransGen (walkRel F H Col k Sm) x x)
    (hnode : ∃ x, Col x ∧ x ≤ (F x)^[k x] (⊤ : α) ∧ F ⊥ ((F x)^[k x] (⊤ : α)) = ⊥) :
    ∃ c, (Col c ∧ c ≤ (F c)^[k c] (⊤ : α) ∧ F ⊥ ((F c)^[k c] (⊤ : α)) = ⊥) ∧
      ∀ τ, Col τ → τ ≤ (F c)^[k c] (⊤ : α) → (∃ X, 2 < height H X ∧ F ⊥ X = τ) →
        τ ∉ Sm ((F c)^[k c] (⊤ : α)) → ∃ q ∈ Sm ((F c)^[k c] (⊤ : α)), q ≤ (F τ)^[k τ] (⊤ : α) :=
  selfStarLand_of_wf hn ha hne Col hCol1 k hlow hCG hkb hNF Sm hSm hSdef
    (wellFounded_of_acyclic (walkRel F H Col k Sm) hac) hnode

end Mordor.OrbitHeight
