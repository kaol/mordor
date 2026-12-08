import Mordor.TwoCycleJump

/-!
# TwoCycleMixed: the mixed regime of a 2-cycle (§34.3z³³¹)

A 2-cycle of atom landings `c, d` (`u_{n+1} = d`, `v_{n'+1} = c`, `u = ` row `c`'s descent, `v = ` row `d`'s) with
`B = u_n ⊓ v_{n'}`.  `B ∈ {c, d}` happens exactly in the **mixed** regime: one atom lies below its own row's last high
element and the other does not (`c ≤ u_n`, `d ≰ v_{n'}`, or symmetrically).

* `twoCycle_mixed_corner` (ZT only): in the mixed regime `c ⊔ d` is the staircase corner `u_n ⊓ v_K` at `d`'s leave index
  `K < n'` (`d ≤ v_K`, `d ≰ v_{K+1}`), it lies in `Z`, has height 2, and `B = c`.
* `twoCycle_B_cycleAtom`: conversely `B = c` forces the mixed regime (`c ≤ u_n`, `d ≰ v_{n'}`).

So "B ∉ {c, d}" (the sub-step of BCert's R2 case isolated in §34.3z³³⁰) is the statement that a pair-join `c ⊔ d ∈ Z`
which is a staircase corner `u_n ⊓ v_K` with `K < n'` cannot occur in W0.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **The mixed regime's corner.** -/
theorem twoCycle_mixed_corner {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    {c d : α} {n n' : ℕ} (hc : height H c = 1) (hd : height H d = 1) (hcd : c ≠ d)
    (hcl : (F c)^[n + 1] (⊤ : α) = d) (hdl : (F d)^[n' + 1] (⊤ : α) = c)
    (hcU : c ≤ (F c)^[n] (⊤ : α)) (hdV : ¬ d ≤ (F d)^[n'] (⊤ : α)) :
    ∃ K, K < n' ∧ d ≤ (F d)^[K] (⊤ : α) ∧ ¬ d ≤ (F d)^[K + 1] (⊤ : α) ∧
      (F c)^[n] (⊤ : α) ⊓ (F d)^[K] (⊤ : α) = c ⊔ d ∧ F ⊥ (c ⊔ d) = ⊥ ∧ height H (c ⊔ d) = 2 ∧
      (F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α) = c := by
  classical
  have hex : ∃ k, ¬ d ≤ (F d)^[k] (⊤ : α) := ⟨n', hdV⟩
  set k0 := Nat.find hex with hk0
  have hk0s : ¬ d ≤ (F d)^[k0] (⊤ : α) := Nat.find_spec hex
  have hk0le : k0 ≤ n' := Nat.find_min' hex hdV
  have hk0pos : k0 ≠ 0 := fun h => hk0s (by rw [h]; exact le_top)
  obtain ⟨K, hK⟩ : ∃ K, k0 = K + 1 := ⟨k0 - 1, by omega⟩
  have hdK : d ≤ (F d)^[K] (⊤ : α) := by
    by_contra h; have := Nat.find_min hex (show K < k0 by omega); exact this h
  have hdK1 : ¬ d ≤ (F d)^[K + 1] (⊤ : α) := hK ▸ hk0s
  have hanti : ∀ {x : α} {i j : ℕ}, i ≤ j → (F x)^[j] (⊤ : α) ≤ (F x)^[i] (⊤ : α) :=
    fun h => iter_antitone_of_le (F _).monotone (le_top) h
  set A := (F c)^[n] (⊤ : α) ⊓ (F d)^[K] (⊤ : α) with hAdef
  -- `φ(A) ≤ u_{n+1} ⊓ v_{K+1} = d ⊓ v_{K+1} = ⊥`
  have hφd : F ⊥ A ≤ d := by
    rw [← hcl, Function.iterate_succ_apply']; exact ((F.mono bot_le) _).trans ((F c).mono inf_le_left)
  have hφv : F ⊥ A ≤ (F d)^[K + 1] (⊤ : α) := by
    rw [Function.iterate_succ_apply']; exact ((F.mono bot_le) _).trans ((F d).mono inf_le_right)
  have hA0 : F ⊥ A = ⊥ := by
    by_contra h0
    have h1 := height_strictMono hn (bot_lt_iff_ne_bot.2 h0); rw [height_bot_eq_zero] at h1
    have heq : F ⊥ A = d := eq_of_le_of_height_ge hn hφd (by omega)
    exact hdK1 (heq ▸ hφv)
  have hcA : c ≤ A := le_inf hcU (hdl ▸ hanti (by omega))
  have hdA : d ≤ A := le_inf (hcl ▸ hanti (by omega)) hdK
  obtain ⟨hAJ, hA2⟩ := join_of_two_atoms hn hc hd hcd hcA hdA (hZT A hA0)
  have hJ0 : F ⊥ (c ⊔ d) = ⊥ := hAJ ▸ hA0
  -- `B = c`
  have hcB : c ≤ (F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α) := le_inf hcU (hdl ▸ hanti (by omega))
  have hBA : (F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α) ≤ A := inf_le_inf_left _ (hanti (by omega))
  have hBlt : (F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α) < A :=
    lt_of_le_of_ne hBA (fun e => hdV (hdA.trans (e ▸ inf_le_right)))
  have hBh := height_strictMono hn hBlt
  have hB : (F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α) = c :=
    (eq_of_le_of_height_ge hn hcB (by rw [hc]; omega)).symm
  exact ⟨K, by omega, hdK, hdK1, hAJ, hJ0, hAJ ▸ hA2, hB⟩

/-- **`B = c` forces the mixed regime.** -/
theorem twoCycle_B_cycleAtom {H : ℕ} (hn : NoChain α (H + 1)) {c d : α} {n n' : ℕ}
    (hc : height H c = 1) (hd : height H d = 1) (hcd : c ≠ d) (hcl : (F c)^[n + 1] (⊤ : α) = d)
    (hB : (F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α) = c) :
    c ≤ (F c)^[n] (⊤ : α) ∧ ¬ d ≤ (F d)^[n'] (⊤ : α) := by
  refine ⟨?_, fun hdV => ?_⟩
  · have h := (inf_le_left : (F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α) ≤ (F c)^[n] (⊤ : α))
    rwa [hB] at h
  have hdu : d ≤ (F c)^[n] (⊤ : α) :=
    hcl ▸ iter_antitone_of_le (F c).monotone (le_top) (Nat.le_succ n)
  have hdc : d ≤ c := by have h := le_inf hdu hdV; rwa [hB] at h
  exact hcd (eq_of_le_of_height_ge hn hdc (by rw [hc, hd])).symm

end Mordor.OrbitHeight
