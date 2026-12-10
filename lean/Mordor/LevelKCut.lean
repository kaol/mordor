import Mordor.LateCover
import Mordor.IntervalCut
import Mordor.Stable

/-!
# LevelKCut (§34.3z³⁴⁸, brief run 39): dips and cuts at level k

Installed from brief run 39 (verdict §34.3z³⁴⁸); `diagFree_restrict` added by the worker. SelfDip ("some on-time row
rises or dips") and "Dip ∨ Cut" are refuted (s348_*): a level-k violator never comes from `F` itself, only from a
changed map.

* `violator_of_dip`, `good_of_dip`: a *dip* at an on-time row `q` (row `q`'s own first landing `λ = (F q)^[i+1] ⊤`,
  with `(F q)^[i] ⊤` high, and `λ ⊓ Φ_q(⊤) ≤ q`) is a level-k violator with `R = {q}`, `w = Φ_q(⊤)`,
  `y = (F q)^[i] ⊤`; hence `q` is good (`envViol_goodK_ohBelow`).  With `envViol_config` (violation ⟹ good or
  LateCfg, whose first clause is a dip) this makes the existence half of O2 on `L` equivalent, up to goodness of the
  same `q`, to "some on-time row dips" (SelfDip).
* `Rk_restrict_sub` (StageSub): if `F x w ≤ w` for every `x ∈ R_m ∩ ↓w`, the stages of the restriction
  `F_w = F ⊓ w` on `[⊥, w]` sit inside those of `F` up to `m + 1`.  Only the `b`-side uses the hypothesis.
* `restrict_tight`, `restrict_top_not_mem`: the restricted world inherits tightness of `R_{k+1}` and
  `w ∉ R^{F_w}_{k+1}` when `h w ≥ k + 2`.
* `aGood_restrict`: a row that rises in the restriction rises in `F`.
* `diagFree_restrict`: under the cut hypothesis DiagFree(k) passes to the restriction.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

universe u
variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **Dip ⟹ violator** (`R = {q}`). -/
theorem violator_of_dip {q : α} {i : ℕ}
    (hdip : (F q)^[i + 1] (⊤ : α) ⊓ phiK F q ⊤ ≤ q) :
    (⨅ x ∈ ({q} : Set α), sInf (succSet F x ((F q)^[i] (⊤ : α)))) ⊓ phiK F q ⊤ ≤ q := by
  refine le_trans (inf_le_inf_right _ ?_) hdip
  refine (iInf₂_le q (Set.mem_singleton q)).trans ?_
  exact sInf_le ⟨i, le_rfl, rfl⟩

/-- **A dip certifies its own row** (given OHAt below `k`; free for `k ≤ 4` via `lateCover_le_four`). -/
theorem good_of_dip {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) {q : α} {i : ℕ}
    (hqR : q ∈ Rk F k) (hq : height H q = k) (hy : k + 1 < height H ((F q)^[i] (⊤ : α)))
    (hdip : (F q)^[i + 1] (⊤ : α) ⊓ phiK F q ⊤ ≤ q) : IsGood F q :=
  envViol_goodK_ohBelow IH hn hk hk1 (R := {q}) ⟨q, rfl⟩
    (fun x hx => by rw [Set.mem_singleton_iff.1 hx])
    (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hqR) hqR hq le_rfl hy (violator_of_dip hdip)

/-- `good_of_dip` without the OHAt hypothesis for `k ≤ 4` (`lateCover_le_four`). -/
theorem good_of_dip_le_four {H k : ℕ} (hk4 : k ≤ 4) (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) {q : α} {i : ℕ}
    (hqR : q ∈ Rk F k) (hq : height H q = k) (hy : k + 1 < height H ((F q)^[i] (⊤ : α)))
    (hdip : (F q)^[i + 1] (⊤ : α) ⊓ phiK F q ⊤ ≤ q) : IsGood F q :=
  envViol_goodK_lc hn hk1 (lateCover_le_four hk4 hn hk hk1) (R := {q}) ⟨q, rfl⟩
    (fun x hx => by rw [Set.mem_singleton_iff.1 hx])
    (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hqR) hqR hq le_rfl hy (violator_of_dip hdip)

variable {w : α}

/-- The restricted row's greatest fixed point lies below the original one. -/
theorem a_restrict_le (x : Set.Iic w) : ((a (restrictF F w) x : Set.Iic w) : α) ≤ a F x := by
  apply le_a
  have h := congrArg Subtype.val (row_a (F := restrictF F w) x)
  rw [restrictF_coe] at h
  calc ((a (restrictF F w) x : Set.Iic w) : α) = F x (a (restrictF F w) x) ⊓ w := h.symm
    _ ≤ F x (a (restrictF F w) x) := inf_le_left

/-- **Rises transfer** from the restriction. -/
theorem aGood_restrict (g : Set.Iic w) (hg : g ≤ a (restrictF F w) g) : (g : α) ≤ a F g :=
  (Subtype.coe_le_coe.2 hg).trans (a_restrict_le g)

/-- **StageSub.** If `F x w ≤ w` for all `x ∈ R_m ∩ ↓w`, then `R^{F_w}_j ⊆ R_j` for `j ≤ m + 1`. -/
theorem Rk_restrict_sub {m : ℕ} (hcut : ∀ x ∈ Rk F m, x ≤ w → F x w ≤ w) :
    ∀ j, j ≤ m + 1 → ∀ z : Set.Iic w, z ∈ Rk (restrictF F w) j → (z : α) ∈ Rk F j
  | 0, _, z, hz => by
      have hz' : z ≤ ⊥ := hz
      have : (z : α) ≤ ((⊥ : Set.Iic w) : α) := Subtype.coe_le_coe.2 hz'
      exact le_trans this (by rfl)
  | j + 1, hj, z, hz => by
      have ih := Rk_restrict_sub hcut j (by omega)
      rw [Rk_succ] at hz
      obtain ⟨y, hzy, hy⟩ := hz
      have hzy' : (z : α) ≤ y := Subtype.coe_le_coe.2 hzy
      rw [Rk_succ]
      rcases hy with hyD | ⟨x, hxD, rfl⟩ | hb
      · exact ⟨y, hzy', Or.inl (ih y hyD)⟩
      · exact ⟨a F x, hzy'.trans (a_restrict_le x), Or.inr (Or.inl ⟨x, ih x hxD, rfl⟩)⟩
      · set c := b (restrictF F w) y with hc
        have hcR : (c : α) ∈ Rk F j := ih c hb
        have hfix := congrArg Subtype.val (col_b (F := restrictF F w) y)
        rw [restrictF_coe] at hfix
        have hcw : F c w ≤ w := hcut c (Rk_mono (by omega) hcR) c.2
        have hyw : F c y ≤ w := ((F c).mono y.2).trans hcw
        have hpre : F c y ≤ c := by
          calc F c y ≤ F c y ⊓ w := le_inf le_rfl hyw
            _ = c := hfix
        exact ⟨y, hzy', Or.inr (Or.inr (Rk_down j (b_le hpre) hcR))⟩

/-- **The restricted world is tight** at stage `k + 1`. -/
theorem restrict_tight {H k : ℕ} (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    (hcut : ∀ x ∈ Rk F k, x ≤ w → F x w ≤ w) :
    ∀ z ∈ Rk (restrictF F w) (k + 1), height H z ≤ k + 1 := fun z hz => by
  rw [height_Iic]; exact hk1 _ (Rk_restrict_sub hcut (k + 1) le_rfl z hz)

/-- **The restricted top is not in stage `k + 1`** when `h w ≥ k + 2`. -/
theorem restrict_top_not_mem {H k : ℕ} (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    (hcut : ∀ x ∈ Rk F k, x ≤ w → F x w ≤ w) (hw : k + 2 ≤ height H w) :
    (⊤ : Set.Iic w) ∉ Rk (restrictF F w) (k + 1) := fun h => by
  have := restrict_tight hk1 hcut _ h
  rw [height_Iic] at this
  have : height H w ≤ k + 1 := this
  omega

/-- **DiagFree passes to the restriction** under the cut hypothesis. -/
theorem diagFree_restrict {H k : ℕ} (hcut : ∀ x ∈ Rk F k, x ≤ w → F x w ≤ w) (hf : DiagFree F H k) :
    DiagFree (restrictF F w) H k := by
  intro i r hi hik hr hh hle
  have hrR := Rk_restrict_sub hcut i (by omega) r hr
  refine hf i r hi hik hrR (by rwa [height_Iic] at hh) ?_
  have h1 : (r : α) ≤ ((restrictF F w r r : Set.Iic w) : α) := Subtype.coe_le_coe.2 hle
  rw [restrictF_coe] at h1
  exact h1.trans inf_le_left

end Mordor.OrbitHeight

