import Mordor.FrontierWalk

/-!
# SinkHint: hint is only needed inside one forward-closed set of colours (brief run 26, ladder audit)

Setting as in `PLSTrap.lean` (W0: `a(⊥) = ⊥`, `R_2` tight, `2 < h(⊤)`).  A *colour* is an atom `c` with `F(⊥, c) = ⊥`
that is a value of `φ = F ⊥`.  The *colour digraph* `K` has an edge `c → e` when the colour `e` lies below the landing
`λ(c)` of row `c`.  A set `S` of colours is *forward-closed* when `c ∈ S` and `c → e` give `e ∈ S`.

* `certAtom_of_closedUniv`: `certAtom_of_colourUniv` (KSelf.lean) asks for a colour `c₀` below the landing of EVERY
  colour row.  Its proof (with `pls_W0` for PLS) only uses universality at `c₀`, at the high-column `φ`-atoms below
  `λ(c₀)`, and at the exit atom `φ(λ(c₀))`; all of these are `K`-successors of `c₀`.  So universality over any
  forward-closed set containing `c₀` suffices.
* `certAtom_of_closedHint`: a nonempty forward-closed set of colours whose landings pairwise share a colour gives
  CertAtom (`helly_landings` inside the set, then `certAtom_of_closedUniv`).
  Contradiction-mode reading (W0 ∧ NoFix): every sink strongly connected component of the colour digraph — indeed
  every nonempty forward-closed set of colours — contains a bad pair.  So `hint` (all pairs of colours) is needed
  only for the pairs inside one sink component.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **Universality over a forward-closed set suffices** (W0). -/
theorem certAtom_of_closedUniv {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    (S : α → Prop)
    (hSc : ∀ c, S c → ∀ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      ∀ e, height H e = 1 → F ⊥ e = ⊥ → (∃ w, F ⊥ w = e) → e ≤ (F c)^[k] (⊤ : α) → S e)
    {c₀ : α} (hc1 : height H c₀ = 1) (hc0 : F ⊥ c₀ = ⊥) (hS0 : S c₀)
    (huniv : ∀ c, S c → height H c = 1 → F ⊥ c = ⊥ → (∃ w, F ⊥ w = c) →
      ∀ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) → c₀ ≤ (F c)^[k] (⊤ : α))
    (hcol : ∃ w, F ⊥ w = c₀) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 ∧
      (∀ j < k, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[k] (⊤ : α)) = q := by
  have hTa : ∀ x ∈ Rk F 1, ∀ y, 2 < height H y → ¬ y ≤ F x y := fun x hx y hy hc => by
    have := hk2 y (mem_succ_of_cell (k := 1) hx le_rfl (Or.inr hc)); omega
  have hcR : c₀ ∈ Rk F 1 := (mem_one_iff ha).2 hc0
  obtain ⟨i, hi, hmin⟩ := exists_first_low ((ta_iff_lands hn _).1 (hTa _ hcR))
  have hcl : c₀ ≤ (F c₀)^[i] (⊤ : α) := huniv c₀ hS0 hc1 hc0 hcol i hi hmin
  refine certAtom_of_closed hn ha hk2 htop hc1 hc0 hi hmin hcl ?_ ?_
  · intro hpZ i' hi' hmin'
    exfalso
    refine pls_W0 hn ha hk2 htop c₀ i hc1 hc0 hi hmin hcl hpZ ?_
    intro X hX hle h1 _ k hk hmink
    have hφ0 : F ⊥ (F ⊥ X) = ⊥ := le_bot_iff.1 (((F ⊥).mono hle).trans (le_of_eq hpZ))
    exact huniv (F ⊥ X) (hSc c₀ hS0 i hi hmin (F ⊥ X) h1 hφ0 ⟨X, rfl⟩ hle) h1 hφ0 ⟨X, rfl⟩ k hk hmink
  · intro hpZ i' hi' hmin'
    obtain ⟨-, hs1, hs0⟩ := exit_atom hn hk2 ha hcR htop hi hmin hpZ
    have hsp : F ⊥ ((F c₀)^[i] (⊤ : α)) ≤ (F c₀)^[i] (⊤ : α) := (land_bot_lt hk2 ha hcR htop hi hmin).le
    exact huniv _ (hSc c₀ hS0 i hi hmin _ hs1 hs0 ⟨_, rfl⟩ hsp) hs1 hs0 ⟨_, rfl⟩ i' hi' hmin'

/-- **CertAtom ⟸ hint inside one forward-closed set of colours** (W0, every branch).  `S` is a nonempty set of
colours, closed under `c → e` (colour `e` below the landing of row `c`), and any two members' landings share a
colour.  Contradiction-mode reading: in W0 ∧ NoFix every nonempty forward-closed set of colours (in particular every
sink component of the colour digraph) contains a bad pair. -/
theorem certAtom_of_closedHint {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    (S : α → Prop)
    (hScol : ∀ c, S c → height H c = 1 ∧ F ⊥ c = ⊥ ∧ ∃ w, F ⊥ w = c)
    (hSc : ∀ c, S c → ∀ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      ∀ e, height H e = 1 → F ⊥ e = ⊥ → (∃ w, F ⊥ w = e) → e ≤ (F c)^[k] (⊤ : α) → S e)
    (hne : ∃ c, S c)
    (hpair : ∀ c c', S c → S c' → ∀ k k',
      height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      height H ((F c')^[k'] (⊤ : α)) ≤ 2 → (∀ j < k', 2 < height H ((F c')^[j] (⊤ : α))) →
      ∃ u, height H u = 1 ∧ F ⊥ u = ⊥ ∧ (∃ w, F ⊥ w = u) ∧ u ≤ (F c)^[k] (⊤ : α) ∧ u ≤ (F c')^[k'] (⊤ : α)) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 ∧
      (∀ j < k, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[k] (⊤ : α)) = q := by
  classical
  have hTa : ∀ x ∈ Rk F 1, ∀ y, 2 < height H y → ¬ y ≤ F x y := fun x hx y hy hc => by
    have := hk2 y (mem_succ_of_cell (k := 1) hx le_rfl (Or.inr hc)); omega
  have hR12 : Rk F 1 ⊆ Rk F 2 := Rk_mono (F := F) (by norm_num)
  have hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2 := fun z hz => hk2 z (hR12 ((mem_one_iff ha).2 hz))
  have hneT : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥ := fun B hB h => by have := hZT B h; omega
  -- every member of `S` lands; choose its (first) landing index
  have hland : ∀ c, S c → ∃ i, height H ((F c)^[i] (⊤ : α)) ≤ 2 ∧ ∀ j < i, 2 < height H ((F c)^[j] (⊤ : α)) :=
    fun c hc => exists_first_low ((ta_iff_lands hn _).1 (hTa _ ((mem_one_iff ha).2 (hScol c hc).2.1)))
  let ι := {c : α // S c}
  obtain ⟨c₁, hc₁⟩ := hne
  haveI : Nonempty ι := ⟨⟨c₁, hc₁⟩⟩
  let r : ι → α := fun x => x.1
  let kk : ι → ℕ := fun x => Classical.choose (hland x.1 x.2)
  have hkk : ∀ x : ι, height H ((F x.1)^[kk x] (⊤ : α)) ≤ 2 ∧ ∀ j < kk x, 2 < height H ((F x.1)^[j] (⊤ : α)) :=
    fun x => Classical.choose_spec (hland x.1 x.2)
  obtain ⟨e, ⟨he1, he0, hew⟩, heall⟩ := helly_landings hn hneT r kk (fun x => (hkk x).1)
    (fun u => height H u = 1 ∧ F ⊥ u = ⊥ ∧ ∃ w, F ⊥ w = u) (fun u hu => hu.1)
    (fun x y => by
      obtain ⟨u, hu1, hu0, huw, hux, huy⟩ := hpair x.1 y.1 x.2 y.2 (kk x) (kk y) (hkk x).1 (hkk x).2 (hkk y).1 (hkk y).2
      exact ⟨u, ⟨hu1, hu0, huw⟩, hux, huy⟩)
  -- the Helly colour lies in `S`
  have hSe : S e := hSc c₁ hc₁ (kk ⟨c₁, hc₁⟩) (hkk ⟨c₁, hc₁⟩).1 (hkk ⟨c₁, hc₁⟩).2 e he1 he0 hew (heall ⟨c₁, hc₁⟩)
  -- landing indices are unique
  have huniq : ∀ (c : α) (k k' : ℕ), height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      height H ((F c)^[k'] (⊤ : α)) ≤ 2 → (∀ j < k', 2 < height H ((F c)^[j] (⊤ : α))) → k = k' := by
    intro c k k' hk hmk hk' hmk'
    rcases lt_trichotomy k k' with h | h | h
    · have := hmk' k h; omega
    · exact h
    · have := hmk k' h; omega
  refine certAtom_of_closedUniv hn ha hk2 htop S hSc he1 he0 hSe ?_ hew
  intro c hc _ _ _ k hk hmink
  have e' := huniq c k (kk ⟨c, hc⟩) hk hmink (hkk ⟨c, hc⟩).1 (hkk ⟨c, hc⟩).2
  rw [e']
  exact heall ⟨c, hc⟩

end Mordor.OrbitHeight
