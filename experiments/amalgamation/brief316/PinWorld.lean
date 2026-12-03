import Mordor.PLSTrap

/-!
# PinWorld: lemmas for the one-defect world and the 2-cycle of atom landings (brief run 27)

Setting as in `PLSTrap.lean`: `F` monotone in both arguments, `φ = F ⊥`, `NoChain α (H+1)`.

* `desc_mono_row`: row descents are monotone in the row (`x ≤ y ⟹ (F x)^[k] ⊤ ≤ (F y)^[k] ⊤`).
* `meetLink`: the (Y)-step of `plsTrap`, stated alone (the engine of `plsTrap`, `crossAtom` and the frontier walk):
  if row `y ≥ q` has a high descent element `r = w_K`, followed by `s = w_{K+1}`, and row `q`'s descent `u` has a low
  element, then at the last `b` with `r ⊓ u_b` high, `P = r ⊓ u_{b+1}` is low and
  `⊥ ≠ φ(r ⊓ u_b) ≤ F(q, r ⊓ u_b) ≤ s ⊓ P`.  Only ZT (`hne`) is used.
* `exitLine_atomLanding`: an atom `c` that is a descent element of some row lies on no prefixed low line `A ∉ Z`
  except as its exit colour: `φ(A) = c`.  (Capture, `land_capture`.)
* `prefixed_above_atomLandings`: a prefixed low element above two distinct atom landings lies in `Z`.  For a 2-cycle
  of colour rows at atoms (`λ(c) = d`, `λ(d) = c`), a low prefixed `c ⊔ d` is a pair-join of `Z`.
* `twoCycle_join_desc`: for such a 2-cycle, row `J = c ⊔ d`'s descent lies above `J` at every index `≤ min(i, i')`;
  `twoCycle_join_late` (W0): if `J ∈ Z`, row `J` lands strictly after `min(i, i')`, so it leaves `↑J` at a high
  element, where `meetLink` applies from both `c` and `d`.  This is where the decisive step of brief run 27's
  programme B (TwoCycle) starts.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- Row descents are monotone in the row. -/
theorem desc_mono_row {x y : α} (hxy : x ≤ y) (k : ℕ) :
    (F x)^[k] (⊤ : α) ≤ (F y)^[k] (⊤ : α) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ((F.mono hxy) _).trans ((F y).mono ih)

/-- **Meet link.**  The (Y)-step of `plsTrap`, stated alone. -/
theorem meetLink {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    {q y : α} {K n : ℕ} (hqy : q ≤ y)
    (hrh : 2 < height H ((F y)^[K] (⊤ : α))) (hlow : height H ((F q)^[n] (⊤ : α)) ≤ 2) :
    ∃ b, b < n ∧ 2 < height H ((F y)^[K] (⊤ : α) ⊓ (F q)^[b] (⊤ : α)) ∧
      height H ((F y)^[K] (⊤ : α) ⊓ (F q)^[b + 1] (⊤ : α)) ≤ 2 ∧
      F ⊥ ((F y)^[K] (⊤ : α) ⊓ (F q)^[b] (⊤ : α)) ≠ ⊥ ∧
      F ⊥ ((F y)^[K] (⊤ : α) ⊓ (F q)^[b] (⊤ : α)) ≤ F q ((F y)^[K] (⊤ : α) ⊓ (F q)^[b] (⊤ : α)) ∧
      F q ((F y)^[K] (⊤ : α) ⊓ (F q)^[b] (⊤ : α)) ≤
        (F y)^[K + 1] (⊤ : α) ⊓ ((F y)^[K] (⊤ : α) ⊓ (F q)^[b + 1] (⊤ : α)) := by
  set r := (F y)^[K] (⊤ : α) with hrdef
  set s := (F y)^[K + 1] (⊤ : α) with hsdef
  have hlow' : height H (r ⊓ (F q)^[n] (⊤ : α)) ≤ 2 :=
    ((height_strictMono hn).monotone inf_le_right).trans hlow
  obtain ⟨b, hb, hYh, hPl⟩ := first_high_step (q := q) hrh hlow'
  refine ⟨b, hb, hYh, hPl, hne _ hYh, (F.mono bot_le) _, ?_⟩
  have hsF : s = F y r := Function.iterate_succ_apply' _ _ _
  have hsr : s ≤ r := iter_antitone_of_le (F y).monotone (le_top : F y ⊤ ≤ ⊤) (Nat.le_succ K)
  have h1 : F q (r ⊓ (F q)^[b] (⊤ : α)) ≤ s :=
    ((F q).mono inf_le_left).trans (hsF ▸ (F.mono hqy) r)
  have h2 : F q (r ⊓ (F q)^[b] (⊤ : α)) ≤ (F q)^[b + 1] (⊤ : α) := by
    rw [Function.iterate_succ_apply']
    exact (F q).mono inf_le_right
  exact le_inf h1 (le_inf (h1.trans hsr) h2)

/-- **Exit lines through an atom landing.**  If the atom `c` is a descent element of row `x` and lies on a low
prefixed `A` with `φ(A) ≠ ⊥`, then `φ(A) = c`. -/
theorem exitLine_atomLanding {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    {c A x : α} {i : ℕ} (hc : height H c = 1) (hxc : (F x)^[i] (⊤ : α) = c)
    (hcA : c ≤ A) (hA : height H A ≤ 2) (hpre : F ⊥ A ≤ A) (h0 : F ⊥ A ≠ ⊥) : F ⊥ A = c := by
  obtain ⟨hs1, -, -⟩ := phi_low_colour hn ha hA h0 hpre
  by_contra hsc
  obtain ⟨hJ, -⟩ := join_of_two_atoms hn hs1 hc hsc hpre hcA hA
  have hcap : A ≤ F ⊥ A ⊔ c := le_of_eq hJ
  have hle : A ≤ (F x)^[i] (⊤ : α) := land_capture (x := x) (i := i) (c := c) (le_of_eq hxc.symm) hcap
  rw [hxc] at hle
  have hsA : F ⊥ A ≤ c := hpre.trans hle
  exact hsc (eq_of_le_of_height_ge hn hsA (by omega))

/-- **A prefixed low element above two distinct atom landings lies in `Z`.** -/
theorem prefixed_above_atomLandings {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    {c d A x y : α} {i j : ℕ} (hc : height H c = 1) (hd : height H d = 1) (hcd : c ≠ d)
    (hxc : (F x)^[i] (⊤ : α) = c) (hyd : (F y)^[j] (⊤ : α) = d)
    (hcA : c ≤ A) (hdA : d ≤ A) (hA : height H A ≤ 2) (hpre : F ⊥ A ≤ A) : F ⊥ A = ⊥ := by
  by_contra h0
  have e1 := exitLine_atomLanding hn ha hc hxc hcA hA hpre h0
  have e2 := exitLine_atomLanding hn ha hd hyd hdA hA hpre h0
  exact hcd (e1.symm.trans e2)

/-- **The join of a 2-cycle stays on row `J`'s descent.**  Atoms `c, d` with `λ(c) = d` (index `i`) and `λ(d) = c`
(index `i'`), `J = c ⊔ d`: every element of row `J`'s descent up to index `min(i, i')` lies above `J`. -/
theorem twoCycle_join_desc {c d : α} {i i' : ℕ}
    (hcd : (F c)^[i] (⊤ : α) = d) (hdc : (F d)^[i'] (⊤ : α) = c) {k : ℕ} (hk : k ≤ i) (hk' : k ≤ i') :
    c ⊔ d ≤ (F (c ⊔ d))^[k] (⊤ : α) := by
  have hu : d ≤ (F c)^[k] (⊤ : α) :=
    hcd ▸ iter_antitone_of_le (F c).monotone (le_top : F c ⊤ ≤ ⊤) hk
  have hv : c ≤ (F d)^[k] (⊤ : α) :=
    hdc ▸ iter_antitone_of_le (F d).monotone (le_top : F d ⊤ ≤ ⊤) hk'
  exact sup_le (hv.trans (desc_mono_row le_sup_right k)) (hu.trans (desc_mono_row le_sup_left k))

/-- **In W0 the join of a 2-cycle lands late.**  With `J = c ⊔ d ∈ Z` of height 2, row `J` lands (index `iJ`) strictly
after `min(i, i')`; in particular its descent element at index `min(i, i')` is high and above `J`. -/
theorem twoCycle_join_late {H : ℕ} (hn : NoChain α (H + 1))
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (ha : a F ⊥ = ⊥) (htop : 2 < height H (⊤ : α))
    {c d : α} {i i' : ℕ} (hcd : (F c)^[i] (⊤ : α) = d) (hdc : (F d)^[i'] (⊤ : α) = c)
    (hJ0 : F ⊥ (c ⊔ d) = ⊥) (hJ2 : height H (c ⊔ d) = 2)
    {iJ : ℕ} (hiJ : height H ((F (c ⊔ d))^[iJ] (⊤ : α)) ≤ 2)
    (hminJ : ∀ j < iJ, 2 < height H ((F (c ⊔ d))^[j] (⊤ : α))) :
    min i i' < iJ := by
  by_contra hle
  push_neg at hle
  have hJR : c ⊔ d ∈ Rk F 1 := (mem_one_iff ha).2 hJ0
  have hab := twoCycle_join_desc (F := F) hcd hdc (hle.trans (min_le_left i i')) (hle.trans (min_le_right i i'))
  have heq : c ⊔ d = (F (c ⊔ d))^[iJ] (⊤ : α) := eq_of_le_of_height_ge hn hab (by omega)
  exact land_not_le hk2 hJR htop hiJ hminJ (le_of_eq heq.symm)

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.meetLink
#print axioms Mordor.OrbitHeight.exitLine_atomLanding
#print axioms Mordor.OrbitHeight.prefixed_above_atomLandings
#print axioms Mordor.OrbitHeight.twoCycle_join_desc
#print axioms Mordor.OrbitHeight.twoCycle_join_late
