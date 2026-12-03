import Mordor.SinkHint

/-!
# LocalSink: the certificate of `certAtom_of_closedHint` lies inside the closed set (brief run 28)

Setting as in `SinkHint.lean` (W0: `a(⊥) = ⊥`, `R_2` tight, `2 < h(⊤)`; colours; the colour digraph `K`, `c → e` iff
the colour `e` lies below `λ(c)`).  No NoFix anywhere.

* `closed_fixed_in`: `certAtom_of_closed` with the location of the μ-fixed atom exported: it is `c` itself or the
  exit colour `φ(λ(c))`, which lies below `λ(c)`.
* `closedUniv_fixed_in`, `closedHint_fixed_in`: `certAtom_of_closedUniv` / `certAtom_of_closedHint` with the μ-fixed
  atom found INSIDE the forward-closed set `S`.
* `fixFree_closed_bad` (**LocalClosedHint**): in W0, every nonempty forward-closed set of colours that contains no
  μ-fixed atom contains a bad pair (two members whose landings share no colour).  NoFix is replaced by "no μ-fixed
  atom in `S`".  With it, FixReach (every bad pair has a μ-fixed atom `K`-reachable from it) is equivalent to
  SinkFix (every sink of `K` contains a μ-fixed atom); see brief run 28, programme C.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

theorem closed_fixed_in {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    {c : α} (hc1 : height H c = 1) (hc0 : F ⊥ c = ⊥)
    {i : ℕ} (hi : height H ((F c)^[i] (⊤ : α)) ≤ 2) (hmin : ∀ j < i, 2 < height H ((F c)^[j] (⊤ : α)))
    (hcl : c ≤ (F c)^[i] (⊤ : α))
    (hZc : F ⊥ ((F c)^[i] (⊤ : α)) = ⊥ → ∀ i', height H ((F ((F c)^[i] (⊤ : α)))^[i'] (⊤ : α)) ≤ 2 →
      (∀ j < i', 2 < height H ((F ((F c)^[i] (⊤ : α)))^[j] (⊤ : α))) → c ≤ (F ((F c)^[i] (⊤ : α)))^[i'] (⊤ : α))
    (hXc : F ⊥ ((F c)^[i] (⊤ : α)) ≠ ⊥ → ∀ i', height H ((F (F ⊥ ((F c)^[i] (⊤ : α))))^[i'] (⊤ : α)) ≤ 2 →
      (∀ j < i', 2 < height H ((F (F ⊥ ((F c)^[i] (⊤ : α))))^[j] (⊤ : α))) →
      c ≤ (F (F ⊥ ((F c)^[i] (⊤ : α))))^[i'] (⊤ : α)) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ (q = c ∨ (q ≤ (F c)^[i] (⊤ : α) ∧ ∃ w, F ⊥ w = q)) ∧ ∃ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 ∧
      (∀ j < k, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[k] (⊤ : α)) = q := by
  have hTa : ∀ x ∈ Rk F 1, ∀ y, 2 < height H y → ¬ y ≤ F x y := fun x hx y hy hc => by
    have := hk2 y (mem_succ_of_cell (k := 1) hx le_rfl (Or.inr hc)); omega
  have hcR : c ∈ Rk F 1 := (mem_one_iff ha).2 hc0
  set p := (F c)^[i] (⊤ : α) with hpdef
  by_cases hpZ : F ⊥ p = ⊥
  · exfalso
    have hpR : p ∈ Rk F 1 := (mem_one_iff ha).2 hpZ
    obtain ⟨i', hi', hmin'⟩ := exists_first_low ((ta_iff_lands hn _).1 (hTa _ hpR))
    exact selfPair hn ha hk2 htop hc1 hc0 hi hmin hcl hpZ hi' hmin' (hZc hpZ i' hi' hmin')
  · obtain ⟨hp2, hs1, hs0⟩ := exit_atom hn hk2 ha hcR htop hi hmin hpZ
    set s := F ⊥ p with hsdef
    by_cases hcs : s = c
    · exact ⟨c, hcR, hc1, Or.inl rfl, i, hi, hmin, hcs⟩
    · -- `p = c ⊔ s`; row `s` lands above `c`, so (capture) at `p`, and `s` is μ-fixed
      have hsR : s ∈ Rk F 1 := (mem_one_iff ha).2 hs0
      have hsp : s ≤ p := (land_bot_lt hk2 ha hcR htop hi hmin).le
      obtain ⟨hJ, -⟩ := join_of_two_atoms hn hc1 hs1 (Ne.symm hcs) hcl hsp (by omega)
      obtain ⟨i', hi', hmin'⟩ := exists_first_low ((ta_iff_lands hn _).1 (hTa _ hsR))
      have hcs' : c ≤ (F s)^[i'] (⊤ : α) := hXc hpZ i' hi' hmin'
      have hcap : p ≤ F ⊥ p ⊔ c := hJ.le.trans (sup_le le_sup_right le_sup_left)
      have hle := land_capture hcs' hcap
      have hp2' : height H p = 2 := hp2
      have hi'' : height H ((F s)^[i'] (⊤ : α)) ≤ 2 := hi'
      have heq : p = (F s)^[i'] (⊤ : α) := eq_of_le_of_height_ge hn hle (by omega)
      exact ⟨s, hsR, hs1, Or.inr ⟨hsp, p, rfl⟩, i', hi', hmin', by rw [← heq]⟩

theorem closedUniv_fixed_in {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    (S : α → Prop)
    (hSc : ∀ c, S c → ∀ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      ∀ e, height H e = 1 → F ⊥ e = ⊥ → (∃ w, F ⊥ w = e) → e ≤ (F c)^[k] (⊤ : α) → S e)
    {c₀ : α} (hc1 : height H c₀ = 1) (hc0 : F ⊥ c₀ = ⊥) (hS0 : S c₀)
    (huniv : ∀ c, S c → height H c = 1 → F ⊥ c = ⊥ → (∃ w, F ⊥ w = c) →
      ∀ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) → c₀ ≤ (F c)^[k] (⊤ : α))
    (hcol : ∃ w, F ⊥ w = c₀) :
    ∃ q, S q ∧ q ∈ Rk F 1 ∧ height H q = 1 ∧ ∃ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 ∧
      (∀ j < k, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[k] (⊤ : α)) = q := by
  have hTa : ∀ x ∈ Rk F 1, ∀ y, 2 < height H y → ¬ y ≤ F x y := fun x hx y hy hc => by
    have := hk2 y (mem_succ_of_cell (k := 1) hx le_rfl (Or.inr hc)); omega
  have hcR : c₀ ∈ Rk F 1 := (mem_one_iff ha).2 hc0
  obtain ⟨i, hi, hmin⟩ := exists_first_low ((ta_iff_lands hn _).1 (hTa _ hcR))
  have hcl : c₀ ≤ (F c₀)^[i] (⊤ : α) := huniv c₀ hS0 hc1 hc0 hcol i hi hmin
  refine (fun key => ?_) (closed_fixed_in hn ha hk2 htop hc1 hc0 hi hmin hcl ?_ ?_)
  · obtain ⟨q, hqR, hq1, hloc, hfix⟩ := key
    refine ⟨q, ?_, hqR, hq1, hfix⟩
    rcases hloc with e | ⟨hqp, hqw⟩
    · exact e ▸ hS0
    · exact hSc c₀ hS0 i hi hmin q hq1 ((mem_one_iff ha).1 hqR) hqw hqp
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

theorem closedHint_fixed_in {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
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
    ∃ q, S q ∧ q ∈ Rk F 1 ∧ height H q = 1 ∧ ∃ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 ∧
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
  refine closedUniv_fixed_in hn ha hk2 htop S hSc he1 he0 hSe ?_ hew
  intro c hc _ _ _ k hk hmink
  have e' := huniq c k (kk ⟨c, hc⟩) hk hmink (hkk ⟨c, hc⟩).1 (hkk ⟨c, hc⟩).2
  rw [e']
  exact heall ⟨c, hc⟩

/-- **LocalClosedHint.**  In W0, a nonempty forward-closed set of colours with no μ-fixed member contains two members
whose landings share no colour. -/
theorem fixFree_closed_bad {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    (S : α → Prop)
    (hScol : ∀ c, S c → height H c = 1 ∧ F ⊥ c = ⊥ ∧ ∃ w, F ⊥ w = c)
    (hSc : ∀ c, S c → ∀ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      ∀ e, height H e = 1 → F ⊥ e = ⊥ → (∃ w, F ⊥ w = e) → e ≤ (F c)^[k] (⊤ : α) → S e)
    (hne : ∃ c, S c)
    (hfree : ∀ q, S q → ∀ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F q)^[j] (⊤ : α))) →
      F ⊥ ((F q)^[k] (⊤ : α)) ≠ q) :
    ∃ c c', S c ∧ S c' ∧ ∃ k k', height H ((F c)^[k] (⊤ : α)) ≤ 2 ∧ (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) ∧
      height H ((F c')^[k'] (⊤ : α)) ≤ 2 ∧ (∀ j < k', 2 < height H ((F c')^[j] (⊤ : α))) ∧
      ∀ u, height H u = 1 → F ⊥ u = ⊥ → (∃ w, F ⊥ w = u) → u ≤ (F c)^[k] (⊤ : α) → ¬ u ≤ (F c')^[k'] (⊤ : α) := by
  by_contra hno
  push_neg at hno
  obtain ⟨q, hqS, -, -, k, hk, hmink, hfix⟩ := closedHint_fixed_in hn ha hk2 htop S hScol hSc hne
    (fun c c' hc hc' k k' hk hmk hk' hmk' => by
      obtain ⟨u, hu1, hu0, huw, huc, huc'⟩ := hno c c' hc hc' k k' hk hmk hk' hmk'
      exact ⟨u, hu1, hu0, huw, huc, huc'⟩)
  exact hfree q hqS k hk hmink hfix

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.closed_fixed_in
#print axioms Mordor.OrbitHeight.closedUniv_fixed_in
#print axioms Mordor.OrbitHeight.closedHint_fixed_in
#print axioms Mordor.OrbitHeight.fixFree_closed_bad
