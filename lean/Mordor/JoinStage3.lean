import Mordor.EdgeJoinStage

/-!
# JoinStage3 (brief run 59, §34.3z⁴⁰³): the column-J chain and the R_3 payoff

JFlat(2) (`F ⊥ (F ⊥ J) = ⊥`) is refuted by banked HU_1 models on closure 7 14 10 20 #18 (`J = ⊤`, row ⊥'s descent
from `J` has length 3). The payoff of the cycle's line join only needs `J ∈ R_3` (`c1World_of_edgeJoinStage`: the
world makes `R_3` tight, and an edge join has height ≥ 4). This file proves the payoffs of the repaired rungs:

* `mem_three_of_joinPost_stage`: JoinPost0 (`J ≤ F p J`, `p = F ⊥ J`) with `p ∈ R_2` (PStage2) gives `J ∈ R_3`.
* `mem_three_of_hubPost_stage`, `botImage_mem_of_hub_mem`: the same with `u = F ⊥ ⊤` (JoinPost ∧ `u ∈ R_2`), and
  UStage_k ⟹ PStage_k.
* `mem_two_of_b_flat`: `F ⊥ (b y) = ⊥` (the column-`y` chain stops at a flat point) gives `y ∈ R_2`.
* `pStage2_of_split`: JFlat for `J ≠ ⊤` together with UStage2 at `J = ⊤` gives PStage2.
* `colChain_stab`, `colChain_eq_b`: at finite edge-height the chain `x₀ = ⊥, x_{i+1} = F x_i J` reaches `b J`.
* `mem_succ_of_chainCross`: **ChainCross_k**: if every point of the column-`J` chain outside `R_k` lies above `J`,
  then `J ∈ R_{k+1}` (k = 2: `J ∈ R_3`; k = 1: `J ∈ R_2`).
* `chainCross_of_joinPost_stage`: JoinPost0 ∧ `p ∈ R_k` ⟹ ChainCross_k (for every `k`).
* `c1World_of_joinStage3`: C1 in the level-2 world from "every cycle gives two distinct height-3 points whose join
  lies below a `J ∈ R_3`" (the line join of a cycle set and one of its edges).
* `chainCross_of_crossStep` (§34.3z⁴⁰³ verdict): **CrossStep** (from a chain point `x ∈ R_k` with `J ≰ x`, the next
  point `F x J` is in `R_k` or above `J`) gives ChainCross_k by induction along the chain.
* `c1World_of_chainCross`: C1 in the level-2 world from ChainCross_2 for the line join of every HU_1 cycle.
-/

namespace Mordor.OrbitHeight

open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **JoinPost0 ∧ PStage2 ⟹ JoinStage3.** -/
theorem mem_three_of_joinPost_stage {J : α} (hp : F ⊥ J ∈ Rk F 2) (hpost : J ≤ F (F ⊥ J) J) :
    J ∈ Rk F 3 :=
  mem_succ_of_a hp (le_a hpost)

/-- The same for every point below `J` (every internal edge join of the cycle set). -/
theorem mem_three_of_le_joinPost_stage {J w : α} (hp : F ⊥ J ∈ Rk F 2) (hpost : J ≤ F (F ⊥ J) J) (hw : w ≤ J) :
    w ∈ Rk F 3 :=
  Rk_down 3 hw (mem_three_of_joinPost_stage hp hpost)

/-- **JoinPost ∧ UStage2 ⟹ JoinStage3** with the hub `u = F ⊥ ⊤` in place of `p` (JoinPost is weaker than JoinPost0,
UStage2 is stronger than PStage2). -/
theorem mem_three_of_hubPost_stage {J : α} (hu : F ⊥ ⊤ ∈ Rk F 2) (hpost : J ≤ F (F ⊥ ⊤) J) : J ∈ Rk F 3 :=
  mem_succ_of_a hu (le_a hpost)

/-- **UStage_k ⟹ PStage_k**: `p = F ⊥ J ≤ F ⊥ ⊤ = u` and `R_k` is a down-set. -/
theorem botImage_mem_of_hub_mem {k : ℕ} (J : α) (hu : F ⊥ ⊤ ∈ Rk F k) : F ⊥ J ∈ Rk F k :=
  Rk_down k ((F ⊥).monotone le_top) hu

/-- **PB ⟹ PStage2**: a column whose least fixed point is flat over `⊥` lies in `R_2`. -/
theorem mem_two_of_b_flat {y : α} (h : F ⊥ (b F y) = ⊥) : y ∈ Rk F 2 :=
  mem_succ_of_b (flat_bot_mem_one (le_of_eq h))

/-- **PStage2 from the J ≠ ⊤ / J = ⊤ split.** JFlat away from `⊤` (JFlat≠⊤, run R5) and UStage2 only at `J = ⊤`
(where `p = u`) give `p ∈ R_2`. -/
theorem pStage2_of_split {J : α} (hflat : J ≠ ⊤ → F ⊥ (F ⊥ J) = ⊥) (htop : J = ⊤ → F ⊥ ⊤ ∈ Rk F 2) :
    F ⊥ J ∈ Rk F 2 := by
  by_cases hJ : J = ⊤
  · subst hJ; exact htop rfl
  · exact Rk_mono (by norm_num : 1 ≤ 2) (flat_bot_mem_one (le_of_eq (hflat hJ)))

/-- At finite edge-height the chain `g^[i] ⊥` of a monotone map stops. -/
theorem colChain_stab {H : ℕ} (hn : NoChain α (H + 1)) (g : α →o α) : ∃ i, g (g^[i] ⊥) = g^[i] ⊥ := by
  by_contra hcon
  push_neg at hcon
  have hmono : Monotone (fun n => g^[n] (⊥ : α)) := Monotone.monotone_iterate_of_le_map g.monotone bot_le
  have hstep : ∀ i, g^[i] (⊥ : α) < g^[i + 1] ⊥ := fun i => by
    refine lt_of_le_of_ne (hmono (Nat.le_succ i)) ?_
    intro h
    apply hcon i
    rw [← Function.iterate_succ_apply' g i ⊥]
    exact h.symm
  have hh : ∀ i, i ≤ height H (g^[i] (⊥ : α)) := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have := height_strictMono hn (hstep i)
      omega
  have h1 := hh (H + 1)
  have h2 := height_le (H := H) (g^[H + 1] (⊥ : α))
  omega

/-- Every chain point lies below the least fixed point. -/
theorem iterate_bot_le_lfp (g : α →o α) : ∀ i, g^[i] (⊥ : α) ≤ g.lfp
  | 0 => bot_le
  | i + 1 => by
      rw [Function.iterate_succ_apply']
      exact (g.monotone (iterate_bot_le_lfp g i)).trans g.map_lfp.le

/-- **The column-`J` chain reaches `b J`** at finite edge-height. -/
theorem colChain_eq_b {H : ℕ} (hn : NoChain α (H + 1)) (J : α) : ∃ i, (col F J)^[i] ⊥ = b F J := by
  obtain ⟨i, hi⟩ := colChain_stab hn (col F J)
  exact ⟨i, le_antisymm (iterate_bot_le_lfp (col F J) i) ((col F J).lfp_le_fixed hi)⟩

/-- **ChainCross_k payoff.** If every point of the column-`J` chain that is outside `R_k` lies above `J`, then
`J ∈ R_{k+1}`: either the whole chain, hence `b J`, lies in `R_k` (b-route), or the last chain point `x ∈ R_k`
has `J ≤ F x J`, so `J ≤ a x` (a-route). -/
theorem mem_succ_of_chainCross {H k : ℕ} (hn : NoChain α (H + 1)) {J : α}
    (hcc : ∀ i, (col F J)^[i] ⊥ ∉ Rk F k → J ≤ (col F J)^[i] ⊥) : J ∈ Rk F (k + 1) := by
  classical
  by_cases hall : ∀ i, (col F J)^[i] (⊥ : α) ∈ Rk F k
  · obtain ⟨i, hi⟩ := colChain_eq_b (F := F) hn J
    exact mem_succ_of_b (hi ▸ hall i)
  · push_neg at hall
    let i := Nat.find hall
    have hi : (col F J)^[i] (⊥ : α) ∉ Rk F k := Nat.find_spec hall
    have hi0 : i ≠ 0 := by
      intro h0
      apply hi
      rw [h0]
      exact bot_mem_Rk k
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hjR : (col F J)^[j] (⊥ : α) ∈ Rk F k := by
      by_contra hc
      have := Nat.find_min hall (show j < i by omega)
      exact this hc
    have hJ : J ≤ (col F J)^[i] ⊥ := hcc i hi
    rw [hj, Function.iterate_succ_apply'] at hJ
    exact mem_succ_of_a hjR (le_a hJ)

/-- **JoinPost0 ∧ (p ∈ R_k) ⟹ ChainCross_k.** The chain is `⊥, p, F p J, …`; from the third point on it lies above
`J`. -/
theorem chainCross_of_joinPost_stage {k : ℕ} {J : α} (hp : F ⊥ J ∈ Rk F k) (hpost : J ≤ F (F ⊥ J) J) :
    ∀ i, (col F J)^[i] ⊥ ∉ Rk F k → J ≤ (col F J)^[i] ⊥ := by
  intro i hi
  match i, hi with
  | 0, hi => exact absurd (bot_mem_Rk k) hi
  | 1, hi => exact absurd hp hi
  | j + 2, _ =>
    have hmono : Monotone (fun n => (col F J)^[n] (⊥ : α)) :=
      Monotone.monotone_iterate_of_le_map (col F J).monotone bot_le
    have h2 : (col F J)^[2] (⊥ : α) = F (F ⊥ J) J := rfl
    exact hpost.trans (h2 ▸ hmono (show 2 ≤ j + 2 by omega))

/-- **C1 in the level-2 world from JoinStage3.** If under `HU_1` every cycle gives two distinct height-3 points (the
lines of an internal edge) whose join lies below some `J ∈ R_3` (the line join of the cycle set), then the world's
tight `R_3` excludes every cycle. -/
theorem c1World_of_joinStage3 {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hEJ : HU F H 2 1 → Cyc →
      ∃ x y J : α, height H x = 3 ∧ height H y = 3 ∧ y ≠ x ∧ x ⊔ y ≤ J ∧ J ∈ Rk F 3)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_edgeJoinStage (k := 2) IH hn (by norm_num) Cyc
    (fun hu hc => by
      obtain ⟨x, y, J, hx, hy, hne, hxy, hJ⟩ := hEJ hu hc
      exact ⟨x, y, hx, hy, hne, Rk_down 3 hxy hJ⟩) hk1

/-- The column-`J` chain is monotone. -/
theorem colChain_mono (J : α) : Monotone (fun n => (col F J)^[n] (⊥ : α)) :=
  Monotone.monotone_iterate_of_le_map (col F J).monotone bot_le

/-- **CrossStep ⟹ ChainCross_k.** If from every chain point `x ∈ R_k` with `J ≰ x` the next point `F x J` lies in
`R_k` or above `J`, then every chain point lies in `R_k` or above `J`. -/
theorem chainCross_of_crossStep {k : ℕ} {J : α}
    (hstep : ∀ x : α, x ∈ Rk F k → ¬ J ≤ x → F x J ∈ Rk F k ∨ J ≤ F x J) :
    ∀ i, (col F J)^[i] ⊥ ∉ Rk F k → J ≤ (col F J)^[i] ⊥ := by
  have key : ∀ i, (col F J)^[i] (⊥ : α) ∈ Rk F k ∨ J ≤ (col F J)^[i] ⊥ := by
    intro i
    induction i with
    | zero => exact Or.inl (bot_mem_Rk k)
    | succ i ih =>
      have hle : (col F J)^[i] (⊥ : α) ≤ (col F J)^[i + 1] ⊥ := colChain_mono J (Nat.le_succ i)
      have hs : (col F J)^[i + 1] (⊥ : α) = F ((col F J)^[i] ⊥) J := Function.iterate_succ_apply' _ _ _
      rcases ih with hR | hJ
      · by_cases hJx : J ≤ (col F J)^[i] ⊥
        · exact Or.inr (hJx.trans hle)
        · rw [hs]; exact hstep _ hR hJx
      · exact Or.inr (hJ.trans hle)
  intro i hi
  exact (key i).resolve_left hi

/-- **ChainCross_2 ⟹ C1 in the level-2 world.** If under `HU_1` every cycle gives two distinct height-3 points whose
join lies below a `J` whose column chain crosses `R_2` only above `J`, the world's tight `R_3` excludes every cycle. -/
theorem c1World_of_chainCross {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hCC : HU F H 2 1 → Cyc →
      ∃ x y J : α, height H x = 3 ∧ height H y = 3 ∧ y ≠ x ∧ x ⊔ y ≤ J ∧
        ∀ i, (col F J)^[i] ⊥ ∉ Rk F 2 → J ≤ (col F J)^[i] ⊥)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_joinStage3 IH hn Cyc
    (fun hu hc => by
      obtain ⟨x, y, J, hx, hy, hne, hxy, hcc⟩ := hCC hu hc
      exact ⟨x, y, J, hx, hy, hne, hxy, mem_succ_of_chainCross (k := 2) hn hcc⟩) hk1

/-! ### The split form of ChainCross₂ (§34.3z⁴⁰⁴)

UStage2 fails on gl_U8_R4_s3 (`s404_ustage2_hu1_k2_U8R4`), where `J ≠ ⊤`; there `p` is flat. The surviving inputs are
JoinPost0, JFlat away from `⊤`, and UStage2 only at `J = ⊤`. -/

/-- **JoinPost0 ∧ JFlat≠⊤ ∧ UStage2⊤ ⟹ ChainCross₂.** -/
theorem chainCross_of_split {J : α} (hflat : J ≠ ⊤ → F ⊥ (F ⊥ J) = ⊥) (htop : J = ⊤ → F ⊥ ⊤ ∈ Rk F 2)
    (hpost : J ≤ F (F ⊥ J) J) : ∀ i, (col F J)^[i] ⊥ ∉ Rk F 2 → J ≤ (col F J)^[i] ⊥ :=
  chainCross_of_joinPost_stage (pStage2_of_split hflat htop) hpost

/-- **The same inputs give `J ∈ R_3`.** -/
theorem mem_three_of_split {J : α} (hflat : J ≠ ⊤ → F ⊥ (F ⊥ J) = ⊥) (htop : J = ⊤ → F ⊥ ⊤ ∈ Rk F 2)
    (hpost : J ≤ F (F ⊥ J) J) : J ∈ Rk F 3 :=
  mem_three_of_joinPost_stage (pStage2_of_split hflat htop) hpost

end Mordor.OrbitHeight
