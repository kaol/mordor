import Mordor.CellExit

/-!
# Brief run 41: ladder-audit lemmas for CellProduction (outside briefer, scratch file, not installed)

* `good_of_raiseCell` (**RaiseLift_k**, the level-`k` form of `fixed_of_raise`): ANY monotone `g ≥ F q` (pointwise) is
  a super-descent generator for row `q`; a point `p = g^[m] ⊤` of height `≤ k + 1` carrying the `F`-cell
  `q ≤ F(q, p)` makes `q` good. Raises transfer down for free at level `k`; the certificate must be read in `F`.
* `good_of_cell_onRowAbove` (**SuperCell**): `g = F x` for any `x ≥ q`.
* `isGood_iff_raiseCell`: the converse (take `g = F q`) — so every raise/envelope/meet-of-descents programme is the
  search for one point `p` with `DL F q p` and `q ≤ F q p` (`base_good_of_DL`): a restatement of ResGood.
* `isGood_iff_feeder_ohBelow` / `_le_four` (**FeederCert normal form**): on-time `q` is good iff it rises
  (`q < a q`) or its first landing `λ` is FED by `q`: `b(λ) = q`.
* `exitUp_trichotomy_ohBelow` / `_le_four`: an on-time `q` whose first landing `λ` exits `R_k` and lies above `q` is
  exactly one of: a riser (`F q λ = λ`, `q < a q`), mutual (`F q λ = q = b λ`), or SIDEWAYS
  (`F q λ ∥ q` and `λ = q ⊔ F q λ`). Only the third is cell-less.
* `rowTop_ne_top`, `phiK_top_ne_top`: for `q ∈ R_k` with `⊤ ∉ R_{k+1}`, `F q ⊤ ≠ ⊤` and `Φ_q(⊤) ≠ ⊤`: a per-row
  candidate column below `⊤` always exists (the level-1 `F ⊥ ⊤ = ⊤` branch has no level-`k` analogue per row).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **RaiseLift_k.** -/
theorem good_of_raiseCell {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {q : α} (g : α →o α) (hqR : q ∈ Rk F k) (hq : height H q = k) (hg : ∀ y, F q y ≤ g y)
    {m : ℕ} (hm : height H (g^[m] (⊤ : α)) ≤ k + 1) (hcell : q ≤ F q (g^[m] (⊤ : α))) : IsGood F q := by
  have hanti : ∀ j, g^[j + 1] (⊤ : α) ≤ g^[j] (⊤ : α) := fun j =>
    iter_antitone_of_le g.monotone (le_top : g ⊤ ≤ ⊤) (Nat.le_succ j)
  have hsF : ∀ j, F q (g^[j] (⊤ : α)) ≤ g^[j + 1] (⊤ : α) := fun j => by
    rw [Function.iterate_succ_apply']; exact hg _
  have hqp : q ≤ g^[m] (⊤ : α) := hcell.trans ((hsF m).trans (hanti m))
  by_cases hpq : g^[m] (⊤ : α) = q
  · exact Or.inl (le_a (hpq ▸ hcell))
  · have hlt : q < g^[m] (⊤ : α) := lt_of_le_of_ne hqp (Ne.symm hpq)
    have h1 := height_strictMono hn hlt
    exact good_of_superDesc hn hk1 (s := fun j => g^[j] (⊤ : α)) (m := m) hqR hq (by simp) hanti hsF
      (by show height H (g^[m] (⊤ : α)) = k + 1; omega) hcell

/-- **SuperCell.** A cell of `q` at a point of height `≤ k + 1` on the descent of ANY row `x ≥ q` certifies `q`. -/
theorem good_of_cell_onRowAbove {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {q x : α} (hqR : q ∈ Rk F k) (hq : height H q = k) (hqx : q ≤ x) {m : ℕ}
    (hm : height H ((F x)^[m] (⊤ : α)) ≤ k + 1) (hcell : q ≤ F q ((F x)^[m] (⊤ : α))) : IsGood F q :=
  good_of_raiseCell hn hk1 (F x) hqR hq (fun y => (F.mono hqx) y) hm hcell

/-- **Raise normal form** (restatement): good iff some raise of row `q` reaches a cell point. -/
theorem isGood_iff_raiseCell {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {q : α} (hqR : q ∈ Rk F k) (hq : height H q = k) (hqt : q ≠ ⊤) :
    IsGood F q ↔ ∃ g : α →o α, (∀ y, F q y ≤ g y) ∧ ∃ m, height H (g^[m] (⊤ : α)) ≤ k + 1 ∧
      q ≤ F q (g^[m] (⊤ : α)) := by
  constructor
  · intro hgd
    obtain ⟨i, hl, -, hc⟩ := cellK_of_good hn hk1 hqR hqt hgd
    exact ⟨F q, fun _ => le_rfl, i, hl, hc⟩
  · rintro ⟨g, hg, m, hm, hc⟩
    exact good_of_raiseCell hn hk1 g hqR hq hg hm hc

/-- **FeederCert normal form** (given OHAt below `k`): an on-time `q ∈ R_k`, `q ≠ ⊤`, in the level-`k` world is good
iff it rises or its first landing is fed by `q` (`b λ = q`). -/
theorem isGood_iff_feeder_ohBelow {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1))
    (htop : (⊤ : α) ∉ Rk F (k + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {q : α} (hqR : q ∈ Rk F k) (hq : height H q = k) (hqt : q ≠ ⊤) :
    IsGood F q ↔ q < a F q ∨ ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ k + 1 ∧
      (∀ j < i, k + 1 < height H ((F q)^[j] (⊤ : α))) ∧ b F ((F q)^[i] (⊤ : α)) = q := by
  constructor
  · intro hgd
    obtain ⟨i, hl, hmin, hc⟩ := cellK_of_good hn hk1 hqR hqt hgd
    obtain ⟨hex, -, hlk⟩ := landExit_of_ownCell hn htop hk1 hqR hq hl hmin hc
    set l := (F q)^[i] (⊤ : α) with hldef
    have hdec : F q l ≤ l := by
      have := rowIter_succ_le (F := F) (x := q) (s := ⊤) le_top i
      rwa [Function.iterate_succ_apply'] at this
    have hql : q ≤ l := hc.trans hdec
    by_cases hF : F q l = q
    · exact Or.inr ⟨i, hl, hmin, feeder_identity_stage IH hn hq.le hql hex hF.le⟩
    · have hlt : q < F q l := lt_of_le_of_ne hc (Ne.symm hF)
      have h1 := height_strictMono hn hlt
      have heq : F q l = l := eq_of_le_of_height_ge hn hdec (by omega)
      exact Or.inl (lt_of_lt_of_le (heq ▸ hlt) (le_a heq.ge))
  · rintro (hr | ⟨i, hl, -, hb⟩)
    · exact Or.inl hr.le
    · have hfix : F q ((F q)^[i] (⊤ : α)) = q := by
        have := col_b (F := F) ((F q)^[i] (⊤ : α)); rwa [hb] at this
      exact isGood_of_landCell hn hk1 hqR hq hl hfix.ge

theorem isGood_iff_feeder_le_four {H k : ℕ} (hk4 : k ≤ 4) (hn : NoChain α (H + 1))
    (htop : (⊤ : α) ∉ Rk F (k + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {q : α} (hqR : q ∈ Rk F k) (hq : height H q = k) (hqt : q ≠ ⊤) :
    IsGood F q ↔ q < a F q ∨ ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ k + 1 ∧
      (∀ j < i, k + 1 < height H ((F q)^[j] (⊤ : α))) ∧ b F ((F q)^[i] (⊤ : α)) = q :=
  isGood_iff_feeder_ohBelow (fun H' h => ohAt_lt_four H' (by omega)) hn htop hk1 hqR hq hqt

/-- **Exit-up trichotomy** (given OHAt below `k`). An on-time `q ∈ R_k` whose landing point `l` (any descent point
of height `≤ k + 1`) lies outside `R_k` and above `q` is a riser, mutual (`F q l = q = b l`), or sideways
(`F q l ∥ q`, `l = q ⊔ F q l`). -/
theorem exitUp_trichotomy_ohBelow {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1))
    {q : α} (hqR : q ∈ Rk F k) (hq : height H q = k) {i : ℕ}
    (hl : height H ((F q)^[i] (⊤ : α)) ≤ k + 1) (hex : (F q)^[i] (⊤ : α) ∉ Rk F k)
    (hql : q ≤ (F q)^[i] (⊤ : α)) :
    (F q ((F q)^[i] (⊤ : α)) = (F q)^[i] (⊤ : α) ∧ q < a F q) ∨
    (F q ((F q)^[i] (⊤ : α)) = q ∧ b F ((F q)^[i] (⊤ : α)) = q) ∨
    (¬ q ≤ F q ((F q)^[i] (⊤ : α)) ∧ ¬ F q ((F q)^[i] (⊤ : α)) ≤ q ∧
      (F q)^[i] (⊤ : α) = q ⊔ F q ((F q)^[i] (⊤ : α))) := by
  set l := (F q)^[i] (⊤ : α) with hldef
  have hdec : F q l ≤ l := by
    have := rowIter_succ_le (F := F) (x := q) (s := ⊤) le_top i
    rwa [Function.iterate_succ_apply'] at this
  have hne : l ≠ q := fun e => hex (e ▸ hqR)
  have hlk : height H l = k + 1 := by
    have := height_strictMono hn (lt_of_le_of_ne hql (Ne.symm hne)); omega
  by_cases hc : q ≤ F q l
  · by_cases hF : F q l = q
    · exact Or.inr (Or.inl ⟨hF, feeder_identity_stage IH hn hq.le hql hex hF.le⟩)
    · have hlt : q < F q l := lt_of_le_of_ne hc (Ne.symm hF)
      have h1 := height_strictMono hn hlt
      have heq : F q l = l := eq_of_le_of_height_ge hn hdec (by omega)
      exact Or.inl ⟨heq, lt_of_lt_of_le (heq ▸ hlt) (le_a heq.ge)⟩
  · have hnl : ¬ F q l ≤ q := by
      intro hle
      have hb := feeder_identity_stage IH hn hq.le hql hex hle
      have hfix : F q l = q := by have := col_b (F := F) l; rwa [hb] at this
      exact hc hfix.ge
    refine Or.inr (Or.inr ⟨hc, hnl, ?_⟩)
    have hlt : q < q ⊔ F q l := lt_of_le_of_ne le_sup_left (fun e => hnl (le_sup_right.trans e.symm.le))
    have h1 := height_strictMono hn hlt
    exact (eq_of_le_of_height_ge hn (sup_le hql hdec) (by omega)).symm

theorem exitUp_trichotomy_le_four {H k : ℕ} (hk4 : k ≤ 4) (hn : NoChain α (H + 1))
    {q : α} (hqR : q ∈ Rk F k) (hq : height H q = k) {i : ℕ}
    (hl : height H ((F q)^[i] (⊤ : α)) ≤ k + 1) (hex : (F q)^[i] (⊤ : α) ∉ Rk F k)
    (hql : q ≤ (F q)^[i] (⊤ : α)) :
    (F q ((F q)^[i] (⊤ : α)) = (F q)^[i] (⊤ : α) ∧ q < a F q) ∨
    (F q ((F q)^[i] (⊤ : α)) = q ∧ b F ((F q)^[i] (⊤ : α)) = q) ∨
    (¬ q ≤ F q ((F q)^[i] (⊤ : α)) ∧ ¬ F q ((F q)^[i] (⊤ : α)) ≤ q ∧
      (F q)^[i] (⊤ : α) = q ⊔ F q ((F q)^[i] (⊤ : α))) :=
  exitUp_trichotomy_ohBelow (fun H' h => ohAt_lt_four H' (by omega)) hn hqR hq hl hex hql

/-- Per-row candidate columns: rows of `R_k` never reach `⊤` at their first step when `⊤ ∉ R_{k+1}`. -/
theorem rowTop_ne_top {k : ℕ} {q : α} (hqR : q ∈ Rk F k) (htop : (⊤ : α) ∉ Rk F (k + 1)) : F q ⊤ ≠ ⊤ := by
  intro e
  exact htop (mem_succ_of_a hqR (le_a e.ge))

theorem phiK_top_ne_top {k : ℕ} {q : α} (hqR : q ∈ Rk F k) (htop : (⊤ : α) ∉ Rk F (k + 1)) :
    phiK F q ⊤ ≠ ⊤ := by
  intro e
  have h := phiK_le_row (F := F) q ⊤
  rw [e] at h
  exact rowTop_ne_top hqR htop (top_le_iff.1 h)

/-- **Lines are joins.** Two distinct elements of height `k` below an element of height `k + 1` join to it. So an edge
`c → e` of the exit-up digraph (`e ≤ λ_c`, `e ≠ c`) has `λ_c = c ⊔ e`. -/
theorem line_eq_sup {H k : ℕ} (hn : NoChain α (H + 1)) {c e l : α} (hc : height H c = k) (he : height H e = k)
    (hce : c ≠ e) (hcl : c ≤ l) (hel : e ≤ l) (hl : height H l = k + 1) : l = c ⊔ e := by
  have hlt : c < c ⊔ e := by
    refine lt_of_le_of_ne le_sup_left (fun h => hce ?_)
    have hec : e ≤ c := le_sup_right.trans h.symm.le
    exact (eq_of_le_of_height_ge hn hec (by omega)).symm
  have h1 := height_strictMono hn hlt
  exact (eq_of_le_of_height_ge hn (sup_le hcl hel) (by omega)).symm

/-- **No 2-cycle in the exit-up digraph** (the `m = 2` case of NoClosedCycle_k, by heights alone): two distinct rows of
height `k`, each below the other's landing point of height `k + 1`, have the same landing point. -/
theorem exitUp_no_twoCycle {H k : ℕ} (hn : NoChain α (H + 1)) {c e lc le' : α} (hc : height H c = k)
    (he : height H e = k) (hce : c ≠ e) (hclc : c ≤ lc) (helc : e ≤ lc) (hcle : c ≤ le') (hele : e ≤ le')
    (hlc : height H lc = k + 1) (hle : height H le' = k + 1) : lc = le' :=
  (line_eq_sup hn hc he hce hclc helc hlc).trans (line_eq_sup hn hc he hce hcle hele hle).symm

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.good_of_raiseCell
#print axioms Mordor.OrbitHeight.good_of_cell_onRowAbove
#print axioms Mordor.OrbitHeight.isGood_iff_raiseCell
#print axioms Mordor.OrbitHeight.isGood_iff_feeder_ohBelow
#print axioms Mordor.OrbitHeight.isGood_iff_feeder_le_four
#print axioms Mordor.OrbitHeight.exitUp_trichotomy_ohBelow
#print axioms Mordor.OrbitHeight.exitUp_trichotomy_le_four
#print axioms Mordor.OrbitHeight.rowTop_ne_top
#print axioms Mordor.OrbitHeight.phiK_top_ne_top
#print axioms Mordor.OrbitHeight.line_eq_sup
#print axioms Mordor.OrbitHeight.exitUp_no_twoCycle
