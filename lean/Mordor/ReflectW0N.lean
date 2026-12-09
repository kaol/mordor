import Mordor.ReflectCases

/-!
# ReflectW0N (§34.3z³³⁷): ReflectΦ in W0N

`trap_line`: a trap at a line `l` reached by row `q`, with Tb at `q` replaced by the outside condition
`l ⊓ φ(⊤) ≤ q` for the meets that fall below `l` (ZT does the rest). `line_selfLand`: then every row `m ≥ q` stays in
`↑l` until it meets `l`; in particular the line `l` itself, if it lands, lands at `l`. `reflectPhi_W0N`: ReflectΦ holds
whenever no line of `Z` lands on itself (W0N) — the landing of row `q` cannot be a line of `Z` above `q`.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **LineTrap.** Row `q` (an atom with Tb) reaches the height-2 element `l` with `l ⊓ φ(⊤) ≤ q`; under ZT, a post-fixed
`r ≥ l` of row `q` with `l ≰ F q r` is `l`. -/
theorem trap_line {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    {q l r : α} {m : ℕ} (hm : (F q)^[m] (⊤ : α) = l) (hl : height H l = 2) (hq : height H q = 1)
    (hTb : ∀ y, 2 < height H y → ¬ F q y ≤ q) (hlφ : l ⊓ F ⊥ ⊤ ≤ q)
    (hlr : l ≤ r) (hrr : F q r ≤ r) (hnl : ¬ l ≤ F q r) : r = l := by
  have hsp : ∀ j ≤ m, l ≤ (F q)^[j] (⊤ : α) := fun j hj =>
    hm ▸ iter_antitone_of_le (F q).monotone (le_top : F q ⊤ ≤ ⊤) hj
  have key : ∀ t ≤ m, r ⊓ (F q)^[m - t] (⊤ : α) = l := by
    intro t
    induction t with
    | zero => intro _; rw [Nat.sub_zero, hm]; exact inf_eq_right.2 hlr
    | succ t ih =>
      intro ht
      have IH := ih (by omega)
      set j := m - (t + 1) with hj
      have hjs : m - t = j + 1 := by omega
      rw [hjs, Function.iterate_succ_apply'] at IH
      set sj := (F q)^[j] (⊤ : α)
      set y := r ⊓ sj with hy
      have hly : l ≤ y := le_inf hlr (hsp j (by omega))
      have h1 : F q y ≤ l := by
        rw [← IH]; exact le_inf (((F q).mono inf_le_left).trans hrr) ((F q).mono inf_le_right)
      have hne : F q y ≠ l := fun e => hnl (e ▸ (F q).mono inf_le_left)
      have hlt : F q y < l := lt_of_le_of_ne h1 hne
      have hlow : ¬ 2 < height H y := by
        intro hhi
        have hφne : F ⊥ y ≠ ⊥ := fun e => by have := hZT y e; omega
        have hφle : F ⊥ y ≤ q :=
          (le_inf (((F.mono bot_le) y).trans h1) ((F ⊥).mono le_top)).trans hlφ
        have h0 := height_strictMono hn (bot_lt_iff_ne_bot.2 hφne)
        rw [height_bot_eq_zero] at h0
        have hφq : F ⊥ y = q := eq_of_le_of_height_ge hn hφle (by omega)
        have hqF : q ≤ F q y := hφq ▸ (F.mono bot_le) y
        have h2 := height_strictMono hn hlt
        have hFq : F q y = q := (eq_of_le_of_height_ge hn hqF (by omega)).symm
        exact hTb y hhi hFq.le
      exact (eq_of_le_of_height_ge hn hly (by omega)).symm
  have := key m le_rfl
  rw [Nat.sub_self, Function.iterate_zero, id, inf_top_eq] at this
  exact this

/-- **LineSelf.** Under `trap_line`'s hypotheses every row `m ≥ q` that lands first lands at `l`. -/
theorem line_selfLand {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    {q l m : α} {k : ℕ} (hk : (F q)^[k] (⊤ : α) = l) (hl : height H l = 2) (hq : height H q = 1)
    (hTb : ∀ y, 2 < height H y → ¬ F q y ≤ q) (hlφ : l ⊓ F ⊥ ⊤ ≤ q) (hqm : q ≤ m)
    (hland : ∃ N, height H ((F m)^[N] (⊤ : α)) ≤ 2) :
    ∃ j, (F m)^[j] (⊤ : α) = l ∧ ∀ i < j, 2 < height H ((F m)^[i] (⊤ : α)) := by
  classical
  have claim : ∀ i, l ≤ (F m)^[i] (⊤ : α) ∨ ∃ j ≤ i, (F m)^[j] (⊤ : α) = l := by
    intro i
    induction i with
    | zero => exact Or.inl le_top
    | succ i ih =>
      rcases ih with h | ⟨j, hj, hjp⟩
      · by_cases hrp : (F m)^[i] (⊤ : α) = l
        · exact Or.inr ⟨i, by omega, hrp⟩
        · left
          rw [Function.iterate_succ_apply']
          by_contra hnp
          set r := (F m)^[i] (⊤ : α)
          have hdesc : F m r ≤ r := by
            have := iter_antitone_of_le (F m).monotone (le_top : F m ⊤ ≤ ⊤) (Nat.le_succ i)
            rwa [Function.iterate_succ_apply'] at this
          have hqr : F q r ≤ F m r := (F.mono hqm) r
          exact hrp (trap_line hn hZT hk hl hq hTb hlφ h (hqr.trans hdesc) (fun h' => hnp (h'.trans hqr)))
      · exact Or.inr ⟨j, by omega, hjp⟩
  have hex : ∃ j, (F m)^[j] (⊤ : α) = l := by
    obtain ⟨N, hN⟩ := hland
    rcases claim N with h | ⟨j, -, hj⟩
    · exact ⟨N, (eq_of_le_of_height_ge hn h (by omega)).symm⟩
    · exact ⟨j, hj⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
  have hne : (F m)^[j] (⊤ : α) ≠ l := Nat.find_min hex hj
  rcases claim j with h | ⟨j', hj', hj'p⟩
  · have := height_strictMono hn (lt_of_le_of_ne h (Ne.symm hne)); omega
  · exact absurd hj'p (Nat.find_min hex (by omega))

/-- **ReflectΦ in W0N** (§34.3z³³⁷). Candidate cut `w` (`φ(⊤) ≤ w`), atom `q ≤ w` with Tb (in `F`) and Tb_w, row `q`
of `F_w` reaching the height-2 element `p` from `w` with `φ(p) = q`, ZT, every row of `Z` lands, and no line of `Z`
lands on itself (W0N). Then row `q`'s landing exits to `q`: `q` is μ-fixed in `F`. -/
theorem reflectPhi_W0N {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    (hTa : ∀ z, F ⊥ z = ⊥ → ∃ N, height H ((F z)^[N] (⊤ : α)) ≤ 2)
    (hNSL : ∀ z, F ⊥ z = ⊥ → height H z = 2 →
      ¬ ∃ j, (F z)^[j] (⊤ : α) = z ∧ ∀ i < j, 2 < height H ((F z)^[i] (⊤ : α)))
    {q w p : α} {k i : ℕ} (hφw : F ⊥ ⊤ ≤ w) (hq : height H q = 1) (hqw : q ≤ w)
    (hTb : ∀ y, 2 < height H y → ¬ F q y ≤ q)
    (hTbw : ∀ y, 2 < height H y → y ≤ w → ¬ F q y ⊓ w ≤ q) (hqp : F ⊥ p = q)
    (hk : (restrictRow F q w)^[k] w = p) (hp : height H p = 2)
    (hi : height H ((F q)^[i] (⊤ : α)) ≤ 2) (hmin : ∀ j < i, 2 < height H ((F q)^[j] (⊤ : α)))
    (htop : 2 < height H (⊤ : α)) :
    F ⊥ ((F q)^[i] (⊤ : α)) = q := by
  rcases reflect_exit_cases hn hZT hφw hq hqw hTbw hqp hk hp hi hmin with h | ⟨h0, hlw⟩
  · exact h
  · exfalso
    set l := (F q)^[i] (⊤ : α) with hl
    have hql : q ≤ l := hlw ▸ inf_le_left
    have hi0 : i ≠ 0 := by
      intro e; rw [hl, e, Function.iterate_zero, id] at hi; omega
    have hlq : l ≠ q := by
      intro e
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hU := hmin i' (by omega)
      have : F q ((F q)^[i'] (⊤ : α)) = q := by rw [← Function.iterate_succ_apply' (F q)]; exact e
      exact hTb _ hU this.le
    have hl2 : height H l = 2 := by
      have := height_strictMono hn (lt_of_le_of_ne hql (Ne.symm hlq)); omega
    have hlφ : l ⊓ F ⊥ ⊤ ≤ q := hlw ▸ inf_le_inf_left _ hφw
    exact hNSL l h0 hl2 (line_selfLand hn hZT rfl hl2 hq hTb hlφ hql (hTa l h0))

end Mordor.OrbitHeight
