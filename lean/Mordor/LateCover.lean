import Mordor.PhiBase
import Mordor.FeederStage

/-!
# LateCover (§34.3z³⁴⁷): the full base of `envViol_goodK` is used at one step only

`envViol_goodK` (PhiBase.lean) assumes every lower cover of `q` lies in `R_{k-1}` (full base). That hypothesis is used
once: to exclude `Φ_q(λ) < q` at the landing `λ` of row `q`. Here the violator argument is split at that step.

* `envViol_config`: violation ⟹ `q` lands first at an element `λ` with `q < λ`, `h λ = k + 1` and
  `λ ⊓ Φ_q(⊤) ≤ q` (the **late-cover configuration**), unless `q` is already good.
* `lateCfg_not_mem`: in the configuration `λ ∉ R_k` (else `λ` would be good and ahead).
* `lateCfg_cell_late`: in the configuration no row of `R_{k-1}` has a lower cell at `λ`; so `Φ_q(λ) < q` needs a lower
  cover `r ⋖ q` outside `R_{k-1}` with `F(r, λ) ≤ r` (a **late cover**).
* `LateCover F H k`: the configuration forces `Φ_q(λ) = q` (conjecture; holds with power in two encodings).
* `lateCover_of_full`, `envViol_goodK_lc`: full base ⟹ the configuration's conclusion; and the violator lemma with
  `LateCover` in place of the full base.
* `lateCover_of_ohBelow`: **LateCover holds given OHAt below `k`.** A late cover `r` with `F(r, λ) ≤ r` is diagonal
  pre-fixed (`F(r, r) ≤ F(r, λ) ≤ r`, as `r ≤ q ≤ λ`), so `diagGood_of_ohBelow` puts it in `R_{h r} ⊆ R_{k-1}`.
  `lateCover_le_four`: unconditional for `k ≤ 4` (`ohAt_lt_four`; the `k = 5` case would need `ohAt_lt_five`, whose
  certificates use `native_decide`). `envViol_goodK_ohBelow`: the level-`k` violator
  lemma without the full base, given OHAt below `k`.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **The late-cover configuration** of an on-time `q ∈ R_k`: row `q` lands first (index `i`) at `λ` above `q`, of
height `k + 1`, with `λ ⊓ Φ_q(⊤) ≤ q`. -/
def LateCfg (F : α →o α →o α) (H k : ℕ) (q : α) (i : ℕ) : Prop :=
  height H ((F q)^[i] (⊤ : α)) = k + 1 ∧ (∀ j < i, k + 1 < height H ((F q)^[j] (⊤ : α))) ∧
    q ≤ (F q)^[i] (⊤ : α) ∧ (F q)^[i] (⊤ : α) ⊓ phiK F q ⊤ ≤ q ∧ 0 < i

/-- **LateCover(k)** (conjecture): in the level-`k` world the late-cover configuration forces `Φ_q(λ) = q`. -/
def LateCover (F : α →o α →o α) (H k : ℕ) : Prop :=
  ∀ q i, q ∈ Rk F k → height H q = k → LateCfg F H k q i → phiK F q ((F q)^[i] (⊤ : α)) = q

/-- In the configuration every landing row `x ≥ q` lands first at `λ` (`line_selfLand_seqK` on row `q`'s own
descent). -/
theorem lateCfg_selfLand {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {q x : α} {i : ℕ} (hqR : q ∈ Rk F k) (hq : height H q = k) (hc : LateCfg F H k q i) (hqx : q ≤ x)
    (hland : ∃ N, height H ((F x)^[N] (⊤ : α)) ≤ k + 1) :
    ∃ j, (F x)^[j] (⊤ : α) = (F q)^[i] (⊤ : α) ∧ ∀ j' < j, k + 1 < height H ((F x)^[j'] (⊤ : α)) := by
  obtain ⟨hl, -, -, hφ, -⟩ := hc
  refine line_selfLand_seqK (s := fun j => (F q)^[j] (⊤ : α)) (m := i) hn hk1 hqR (by simp) (fun j => ?_)
    (fun j => ?_) rfl hl hq hφ hqx hland
  · exact iter_antitone_of_le (F q).monotone le_top (Nat.le_succ j)
  · show F q ((F q)^[j] (⊤ : α)) ≤ (F q)^[j + 1] (⊤ : α)
    rw [Function.iterate_succ_apply']

/-- **The landing exits.** In the configuration `λ ∉ R_k`. -/
theorem lateCfg_not_mem {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {q : α} {i : ℕ} (hqR : q ∈ Rk F k) (hq : height H q = k) (hc : LateCfg F H k q i) :
    (F q)^[i] (⊤ : α) ∉ Rk F k := by
  intro hR
  have hl := hc.1
  obtain ⟨j, hj, -⟩ := lateCfg_selfLand hn hk1 hqR hq hc hc.2.2.1 (landK hn hk1 hR)
  have ht : (F q)^[i] (⊤ : α) ≠ ⊤ := fun e => by
    have h0 := hc.2.1 0 hc.2.2.2.2
    rw [Function.iterate_zero_apply] at h0; rw [e] at hl; omega
  exact not_good_of_ahead hn hk1 hR (by omega) ht (Or.inr ⟨j, hj⟩)

/-- **Only a late cover can break the configuration.** No row of `R_{k-1}` has a lower cell at `λ`; so if
`Φ_q(λ) ≠ q` there is a lower cover `r ⋖ q`, `r ∉ R_{k-1}`, with `F(r, λ) ≤ r`. -/
theorem lateCfg_cell_late {H k : ℕ} (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {q : α} {i : ℕ} (hqR : q ∈ Rk F k) (hq : height H q = k) (hc : LateCfg F H k q i) :
    (∀ p ∈ Rk F (k - 1), ¬ F p ((F q)^[i] (⊤ : α)) ≤ p) ∧
      (phiK F q ((F q)^[i] (⊤ : α)) ≠ q →
        ∃ r, r ⋖ q ∧ r ∉ Rk F (k - 1) ∧ F r ((F q)^[i] (⊤ : α)) ≤ r) := by
  set l := (F q)^[i] (⊤ : α) with hldef
  have hno : ∀ p ∈ Rk F (k - 1), ¬ F p l ≤ p := by
    intro p hp hcell
    apply lateCfg_not_mem hn hk1 hqR hq hc
    have := mem_succ_of_cell (k := k - 1) hp le_rfl (Or.inl hcell)
    rwa [Nat.sub_add_cancel hk] at this
  refine ⟨hno, fun hne => ?_⟩
  have hdec : F q l ≤ l := by
    have := rowIter_succ_le (F := F) (x := q) (s := ⊤) le_top i
    rwa [Function.iterate_succ_apply'] at this
  have hle : phiK F q l ≤ q :=
    (le_inf ((phiK_le_row q l).trans hdec) (phiK_mono q le_top)).trans hc.2.2.2.1
  obtain ⟨r, hr, hcov⟩ := exists_covBy_of_lt' hn (lt_of_le_of_ne hle hne)
  have hcell : F r l ≤ r := (le_phiK hcov l).trans hr
  exact ⟨r, hcov, fun hrR => hno r hrR hcell, hcell⟩

/-- **Full base settles the configuration.** -/
theorem lateCover_of_full {H k : ℕ} (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {q : α} {i : ℕ} (hqR : q ∈ Rk F k) (hq : height H q = k) (hc : LateCfg F H k q i)
    (hfull : ∀ r, r ⋖ q → r ∈ Rk F (k - 1)) : phiK F q ((F q)^[i] (⊤ : α)) = q := by
  by_contra hne
  obtain ⟨r, hcov, hrR, -⟩ := (lateCfg_cell_late hn hk hk1 hqR hq hc).2 hne
  exact hrR (hfull r hcov)

/-- **The violator configuration.** Hypotheses of `envViol_goodK` without the full base: then `q` is good or
`q` is in the late-cover configuration at its own landing. -/
theorem envViol_config {H k : ℕ} (hn : NoChain α (H + 1))
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {R : Set α} {q w y : α} (hR : R.Nonempty) (hRq : ∀ x ∈ R, q ≤ x) (hRk : ∀ x ∈ R, x ∈ Rk F k)
    (hqR : q ∈ Rk F k) (hq : height H q = k)
    (hΦw : phiK F q ⊤ ≤ w) (hy : k + 1 < height H y)
    (hviol : (⨅ x ∈ R, sInf (succSet F x y)) ⊓ w ≤ q) :
    IsGood F q ∨ ∃ i, LateCfg F H k q i ∧ phiK F q ((F q)^[i] (⊤ : α)) ≠ q := by
  classical
  have hland : ∀ x ∈ R, ∃ N, height H ((F x)^[N] (⊤ : α)) ≤ k + 1 := fun x hx => landK hn hk1 (hRk x hx)
  have uA : ∀ (r : α) {i j : ℕ}, i ≤ j → (F r)^[j] (⊤ : α) ≤ (F r)^[i] (⊤ : α) := fun r _ _ h =>
    iter_antitone_of_le (F r).monotone le_top h
  let J : α → ℕ := fun r => Nat.findGreatest (fun j => y ≤ (F r)^[j] (⊤ : α)) H
  have hJH : ∀ r, J r ≤ H := fun r => Nat.findGreatest_le H
  have hJy : ∀ r, y ≤ (F r)^[J r] (⊤ : α) := fun r =>
    Nat.findGreatest_spec (P := fun j => y ≤ (F r)^[j] (⊤ : α)) (Nat.zero_le H) (by simp)
  have hJmax : ∀ r ∈ R, ∀ j, y ≤ (F r)^[j] (⊤ : α) → j ≤ J r := fun r hr j hj =>
    Nat.le_findGreatest (idx_lt_of_le_descK hn hy hj (hland r hr)).le hj
  let s : ℕ → α := fun t => ⨅ r ∈ R, (F r)^[t + J r - H] (⊤ : α)
  have hs0 : s 0 = ⊤ := by
    refine le_antisymm le_top (le_iInf₂ fun r _ => ?_)
    rw [show 0 + J r - H = 0 by have := hJH r; omega]; simp
  have hanti : ∀ t, s (t + 1) ≤ s t := fun t => iInf₂_mono fun r _ => uA r (by omega)
  have hA : Antitone s := antitone_nat_of_succ_le hanti
  have hrow : ∀ t z, z ≤ s t → ∀ r ∈ R, F r z ≤ (F r)^[t + 1 + J r - H] (⊤ : α) := by
    intro t z hz r hr
    have h1 : F r z ≤ F r ((F r)^[t + J r - H] (⊤ : α)) := (F r).mono (hz.trans (iInf₂_le r hr))
    rw [← Function.iterate_succ_apply' (F r)] at h1
    exact h1.trans (uA r (by omega))
  have hqs : ∀ t z, z ≤ s t → F q z ≤ s (t + 1) := fun t z hz =>
    le_iInf₂ fun r hr => ((F.mono (hRq r hr)) z).trans (hrow t z hz r hr)
  have hsF : ∀ t, F q (s t) ≤ s (t + 1) := fun t => hqs t _ le_rfl
  have hsH : y ≤ s H := le_iInf₂ fun r _ => by rw [show H + J r - H = J r by omega]; exact hJy r
  have hsH1 : s (H + 1) ≤ ⨅ r ∈ R, sInf (succSet F r y) := by
    refine iInf₂_mono fun r hr => ?_
    refine le_sInf ?_
    rintro _ ⟨j, hj, rfl⟩
    rw [show H + 1 + J r - H = J r + 1 by omega]
    exact uA r (by have := hJmax r hr j hj; omega)
  have hfar : ∀ t, s (H + 1 + t) ⊓ w ≤ q := fun t =>
    (inf_le_inf_right w ((hA (Nat.le_add_right (H + 1) t)).trans hsH1)).trans hviol
  obtain ⟨r0, hr0⟩ := hR
  obtain ⟨N, hN⟩ := hland r0 hr0
  have hex : ∃ m, height H (s (H + 1 + m)) ≤ k + 1 := by
    refine ⟨N, ?_⟩
    have : s (H + 1 + N) ≤ (F r0)^[N] (⊤ : α) := (iInf₂_le r0 hr0).trans (uA r0 (by omega))
    have := (height_strictMono hn).monotone this; omega
  set m := Nat.find hex with hmdef
  have hQlow : height H (s (H + 1 + m)) ≤ k + 1 := Nat.find_spec hex
  have hzhi : k + 1 < height H (s (H + m)) := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · have e : H + m = H := by omega
      rw [e]; have := (height_strictMono hn).monotone hsH; omega
    · have := Nat.find_min hex (show m - 1 < m by omega)
      rw [show H + 1 + (m - 1) = H + m by omega] at this; omega
  set z := s (H + m) with hzdef
  set Q := s (H + 1 + m) with hQdef
  have hidx : H + m + 1 = H + 1 + m := by omega
  have hqzQ : F q z ≤ Q := by have := hqs (H + m) z le_rfl; rwa [hidx] at this
  have hΦz : phiK F q z ≤ q :=
    (le_inf ((phiK_le_row q z).trans hqzQ) ((phiK_mono q le_top).trans hΦw)).trans (hfar m)
  have hΦq := phiK_trap hn hk1 hqR hzhi hΦz
  have hqz : q ≤ F q z := hΦq.symm.le.trans (phiK_le_row q z)
  have hlt : q < F q z := lt_of_le_of_ne hqz (fun e => tbK hk1 hqR hzhi (le_of_eq e.symm))
  have hQ : height H Q = k + 1 := by
    have := height_strictMono hn (lt_of_lt_of_le hlt hqzQ); omega
  have hqQ : q ≤ Q := hlt.le.trans hqzQ
  have hQφ : Q ⊓ phiK F q ⊤ ≤ q := (inf_le_inf_left Q hΦw).trans (hfar m)
  obtain ⟨j, hj, hjmin⟩ :=
    line_selfLand_seqK hn hk1 hqR hs0 hanti hsF hQdef.symm hQ hq hQφ le_rfl (landK hn hk1 hqR)
  by_cases hfix : phiK F q Q = q
  · exact Or.inl (isGood_of_phiFix hn hk1 hqR hq (by rw [hj]; omega) (by rw [hj]; exact hfix))
  · have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0, Function.iterate_zero_apply] at hj
        have := (height_strictMono hn).monotone (le_top : z ≤ ⊤); rw [hj] at this; omega
      · exact h0
    exact Or.inr ⟨j, ⟨by rw [hj]; exact hQ, hjmin, by rw [hj]; exact hqQ, by rw [hj]; exact hQφ, hj0⟩,
      by rw [hj]; exact hfix⟩

/-- **The level-`k` violator lemma with `LateCover` in place of the full base.** -/
theorem envViol_goodK_lc {H k : ℕ} (hn : NoChain α (H + 1))
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) (hLC : LateCover F H k)
    {R : Set α} {q w y : α} (hR : R.Nonempty) (hRq : ∀ x ∈ R, q ≤ x) (hRk : ∀ x ∈ R, x ∈ Rk F k)
    (hqR : q ∈ Rk F k) (hq : height H q = k)
    (hΦw : phiK F q ⊤ ≤ w) (hy : k + 1 < height H y)
    (hviol : (⨅ x ∈ R, sInf (succSet F x y)) ⊓ w ≤ q) : IsGood F q := by
  rcases envViol_config hn hk1 hR hRq hRk hqR hq hΦw hy hviol with hg | ⟨i, hc, hne⟩
  · exact hg
  · exact absurd (hLC q i hqR hq hc) hne

/-- **LateCover from OHAt below `k`.** -/
theorem lateCover_of_ohBelow {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) : LateCover F H k := by
  intro q i hqR hq hc
  by_contra hne
  obtain ⟨r, hcov, hrR, hcell⟩ := (lateCfg_cell_late hn hk hk1 hqR hq hc).2 hne
  have hrl : r ≤ (F q)^[i] (⊤ : α) := hcov.le.trans hc.2.2.1
  have hpre : F r r ≤ r := ((F r).mono hrl).trans hcell
  have hrh : height H r < k := by have := height_strictMono hn hcov.lt; omega
  exact hrR (Rk_mono (by omega) (diagGood_of_ohBelow IH hn hpre hrh))

/-- **LateCover is unconditional for `k ≤ 4`.** -/
theorem lateCover_le_four {H k : ℕ} (hk4 : k ≤ 4) (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) : LateCover F H k :=
  lateCover_of_ohBelow (fun H' h => ohAt_lt_four H' (by omega)) hn hk hk1

/-- **The level-`k` violator lemma without the full base**, given OHAt below `k`. -/
theorem envViol_goodK_ohBelow {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {R : Set α} {q w y : α} (hR : R.Nonempty) (hRq : ∀ x ∈ R, q ≤ x) (hRk : ∀ x ∈ R, x ∈ Rk F k)
    (hqR : q ∈ Rk F k) (hq : height H q = k)
    (hΦw : phiK F q ⊤ ≤ w) (hy : k + 1 < height H y)
    (hviol : (⨅ x ∈ R, sInf (succSet F x y)) ⊓ w ≤ q) : IsGood F q :=
  envViol_goodK_lc hn hk1 (lateCover_of_ohBelow IH hn hk hk1) hR hRq hRk hqR hq hΦw hy hviol

end Mordor.OrbitHeight
