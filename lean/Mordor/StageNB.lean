import Mordor.StageHinge
import Mordor.FeederStage

/-!
# StageNB (§34.3z³⁶³): the `b`-fixed proviso of `StageHinge` is the main theorem below `k`

`StageHinge.lean` (brief run 44) proved its stage-hinge results under the proviso NB: every `b`-fixed `u`
(`b u = u`) of height `≤ j` lies in `R_{h u}`. This file discharges NB from `OHAt` below `k`, the hypothesis every
level-`k` result already carries (`envViol_goodK_ohBelow`, `good_of_dip`, …), and unconditionally for `k ≤ 4`.

* `nb_of_ohBelow`: a `b`-fixed `u` is diagonal-prefixed (`F u u = F (b u) u ≤ b u = u`, `col_b`), so
  `diagGood_of_ohBelow` (the interval `[⊥, u]` and `OHAt (h u)`) puts it in `R_{h u}`.
* `htUp_of_tk_ohBelow`, `noCycleK_cover_stage_ohBelow`, `noTriangleK_stage_ohBelow`: the StageHinge results
  without the proviso, given `OHAt` below `k`; `…_le_four` versions are unconditional (`ohAt_lt_four`).

Converse placement (paper, from `top_mem_of_b_top`): NB at height `n` in EVERY lattice is the case `b ⊤ = ⊤` of
`OHAt n`, the only case `top_mem_reduction` leaves open, applied to `[⊥, u]` (which `F` preserves, `F u u = u`).
So NB is not a separate rung: it is the main theorem at heights `< k`, supplied by the height induction.

§34.3z³⁶⁴: `HU` and `hu_topOut_of_tk` place TopBand (`HU_{k-1} ∧ ⊤ ∉ R_{k-1}` excludes cycles) above StageC1.
§34.3z³⁶⁵: `TH`, `th_of_topOut`, `th_zero` place TopBandH (`HU_{k-1} ∧ TH_{k-2}` excludes cycles) above TopBand.
-/

namespace Mordor.OrbitHeight

open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **NB from the main theorem below `k`.** Every `b`-fixed `u` of height `≤ k - 1` lies in `R_{h u}`. -/
theorem nb_of_ohBelow {k H : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k) :
    ∀ u : α, height H u ≤ k - 1 → b F u = u → u ∈ Rk F (height H u) := fun u hu hbu => by
  have hdp : F u u ≤ u := by
    have h := (col_b (F := F) u).le
    rwa [hbu] at h
  exact diagGood_of_ohBelow IH hn hdp (by omega)

/-- NB unconditionally at heights `≤ 3`. -/
theorem nb_le_four {k H : ℕ} (hk4 : k ≤ 4) (hn : NoChain α (H + 1)) (hk : 1 ≤ k) :
    ∀ u : α, height H u ≤ k - 1 → b F u = u → u ∈ Rk F (height H u) :=
  nb_of_ohBelow (fun H' h => ohAt_lt_four H' (by omega)) hn hk

/-- **Stage ⟹ upward height band**, without the proviso. -/
theorem htUp_of_tk_ohBelow {H k j : ℕ} (IH : ∀ H' < j + 1, OHAt.{u} H') (hn : NoChain α (H + 1))
    (htk : TK F H k j) {s : α} (hs : height H s ≤ j) {B : α} (hsB : s ≤ B) (hB : k + 1 < height H B) :
    ¬ F s B ≤ s :=
  htUp_of_tk hn htk (fun u hu hbu => nb_of_ohBelow IH hn (by omega) u (by omega) hbu) hs hsB hB

/-- **StageC1 over a common lower cover**, without the proviso, from `OHAt` below `k`. -/
theorem noCycleK_cover_stage_ohBelow {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1))
    (htk : TK F H k (k - 1)) {s : α} (hs : height H s + 1 = k)
    (idx : α → ℕ) (S : Set α) (hSne : S.Nonempty)
    (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1)
    (hk : ∀ c ∈ S, height H c = k) (hsc : ∀ c ∈ S, s ≤ c) (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α)) :
    False :=
  noCycleK_cover_stage hn htk (nb_of_ohBelow IH hn (by omega)) hs idx S hSne hlow hk hsc hself hsucc hpred

/-- **StageC1 for triangles**, without the proviso, from `OHAt` below `k`. -/
theorem noTriangleK_stage_ohBelow {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1))
    (hk1 : 1 ≤ k) (htk : TK F H k (k - 1))
    {c₁ c₂ c₃ : α} {i₁ i₂ i₃ : ℕ}
    (hc₁ : height H c₁ = k) (hc₂ : height H c₂ = k) (hc₃ : height H c₃ = k)
    (n12 : c₁ ≠ c₂) (n23 : c₂ ≠ c₃)
    (h₁ : height H ((F c₁)^[i₁] (⊤ : α)) = k + 1) (h₂ : height H ((F c₂)^[i₂] (⊤ : α)) = k + 1)
    (h₃ : height H ((F c₃)^[i₃] (⊤ : α)) = k + 1)
    (h11 : c₁ ≤ (F c₁)^[i₁] (⊤ : α)) (h21 : c₂ ≤ (F c₁)^[i₁] (⊤ : α))
    (h22 : c₂ ≤ (F c₂)^[i₂] (⊤ : α)) (h32 : c₃ ≤ (F c₂)^[i₂] (⊤ : α))
    (h33 : c₃ ≤ (F c₃)^[i₃] (⊤ : α)) (h13 : c₁ ≤ (F c₃)^[i₃] (⊤ : α))
    (d12 : (F c₁)^[i₁] (⊤ : α) ≠ (F c₂)^[i₂] (⊤ : α)) (d23 : (F c₂)^[i₂] (⊤ : α) ≠ (F c₃)^[i₃] (⊤ : α))
    (d13 : (F c₁)^[i₁] (⊤ : α) ≠ (F c₃)^[i₃] (⊤ : α)) : False :=
  noTriangleK_stage hn htk (nb_of_ohBelow IH hn hk1) hc₁ hc₂ hc₃ n12 n23 h₁ h₂ h₃ h11 h21 h22 h32 h33 h13
    d12 d23 d13

/-- StageC1 over a common lower cover, unconditionally for `k ≤ 4`. -/
theorem noCycleK_cover_stage_le_four {H k : ℕ} (hk4 : k ≤ 4) (hn : NoChain α (H + 1))
    (htk : TK F H k (k - 1)) {s : α} (hs : height H s + 1 = k)
    (idx : α → ℕ) (S : Set α) (hSne : S.Nonempty)
    (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1)
    (hk : ∀ c ∈ S, height H c = k) (hsc : ∀ c ∈ S, s ≤ c) (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α)) :
    False :=
  noCycleK_cover_stage_ohBelow (fun H' h => ohAt_lt_four H' (by omega)) hn htk hs idx S hSne hlow hk hsc
    hself hsucc hpred

/-- **Converse placement: NB at the top is the open case of the main theorem.** Given `OHAt` below `H`, `OHAt H`
follows from NB for the top alone (`b ⊤ = ⊤ → ⊤ ∈ R_{h ⊤}`); the case `b ⊤ ≠ ⊤` is `top_mem_of_b_top`. -/
theorem ohAt_of_nbTop {H : ℕ} (IH : ∀ H' < H, OHAt.{u} H')
    (hnb : ∀ (β : Type u) [CompleteLattice β] (G : β →o β →o β), NoChain β (H + 1) → b G ⊤ = ⊤ →
      (⊤ : β) ∈ Rk G (height H (⊤ : β))) : OHAt.{u} H := by
  intro β _ G hn
  by_cases hb : b G ⊤ = ⊤
  · exact Rk_mono (height_le _) (hnb β G hn hb)
  · exact top_mem_of_b_top IH hn hb

/-- `HU_j` at level `k`: no element of height `≤ j` has a lower cell `F s B ≤ s` at a high column `B ≥ s`. -/
def HU (F : α →o α →o α) (H k j : ℕ) : Prop :=
  ∀ s : α, height H s ≤ j → ∀ B : α, s ≤ B → k + 1 < height H B → ¬ F s B ≤ s

/-- **Placement of TopBand (§34.3z³⁶⁴).** StageC1's hypothesis `TK_{k-1}` gives TopBand's two hypotheses: the upward
band `HU_{k-1}` (from `OHAt` below `k`) and `⊤ ∉ R_{k-1}`. So TopBand (`HU_{k-1} ∧ ⊤ ∉ R_{k-1}` excludes every cycle of
height-`k` rows) implies StageC1, which implies C1 in the world. -/
theorem hu_topOut_of_tk {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (htk : TK F H k (k - 1)) (htop : k + 1 < height H (⊤ : α)) :
    HU F H k (k - 1) ∧ (⊤ : α) ∉ Rk F (k - 1) :=
  ⟨fun _ hs _ hsB hB => htUp_of_tk_ohBelow (fun H' h => IH H' (by omega)) hn htk hs hsB hB,
    (top_not_mem_of_tk htk htop).1⟩

/-- `TH_j` at level `k`: no `r ∈ R_j` of height `≥ k` has `F r ⊤ = ⊤` (no high stage element puts `⊤ = a r` into
`R_{j+1}`). -/
def TH (F : α →o α →o α) (H k j : ℕ) : Prop :=
  ∀ r ∈ Rk F j, k ≤ height H r → F r (⊤ : α) ≠ ⊤

/-- **Placement of TopBandH (§34.3z³⁶⁵).** `⊤ ∉ R_{j+1}` gives `TH_j`: an `r ∈ R_j` with `F r ⊤ = ⊤` has `a r = ⊤`, so
`⊤ ∈ R_{j+1}`. Hence TopBandH (`HU_{k-1} ∧ TH_{k-2}` excludes cycles) implies TopBand, and so StageC1. -/
theorem th_of_topOut {H k j : ℕ} (htop : (⊤ : α) ∉ Rk F (j + 1)) : TH F H k j :=
  fun _ hr _ hF => htop (mem_succ_of_a hr (le_a (le_of_eq hF.symm)))

/-- At `k = 2` (`j = 0`) `TH` holds outright: `R_0 = {⊥}` has no element of height `≥ 2`. TopBandH(2) is UpBandC1(2). -/
theorem th_zero {H k : ℕ} (hk : 1 ≤ k) : TH F H k 0 := by
  intro r hr hkr _
  have hr0 : r = ⊥ := le_bot_iff.1 hr
  subst hr0
  have := height_bot_eq_zero (α := α) (H := H)
  omega

/-- **Bridges (§34.3z³⁶⁶).** A *bridge* is an `r` with `F ⊥ r = ⊥` and `F r ⊤ = ⊤`. A bridge lies in `R_1`
(through `b r = ⊥`), so `TH_1` excludes bridges of height `≥ k`: the bridge form of the cycle ban ("`HU_{k−1}` and no
bridge of height `k` exclude cycles", k = 3) implies TopBandH(3). -/
theorem bridge_mem_one {r : α} (hb : F ⊥ r = ⊥) : r ∈ Rk F 1 :=
  mem_succ_of_le_b le_rfl (show b F r ≤ ⊥ from b_le (le_of_eq hb))

theorem noBridge_of_th {H k : ℕ} (hth : TH F H k 1) {r : α} (hk : k ≤ height H r) (hb : F ⊥ r = ⊥) :
    F r (⊤ : α) ≠ ⊤ :=
  hth r (bridge_mem_one hb) hk

end Mordor.OrbitHeight
