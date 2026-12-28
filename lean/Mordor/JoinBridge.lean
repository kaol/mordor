import Mordor.JoinStage3
import Mordor.BiFixed

/-!
# JoinBridge (brief run 60, §34.3z⁴⁰⁵): JoinStage₂ covers both branches, its unnamed flat witness, and vacuity

* `crossStep_iff_chain`: ChainCross_k is exactly CrossStep restricted to the points of the column-`J` chain (a
  restatement). CrossStep over all of `R_2` is refuted (`cs405_crossstep2_hu1_k2_U8R4`), so its consequences are not kept.
* `all_mem_of_top_mem`, `chainCross_of_top_mem`, `crossStep_of_top_mem`, `uStage_of_top_mem`: once `⊤ ∈ R_k` every `R_k`
  statement holds. On closure 7 14 10 20 #18 and closure 7 18 10 20 #14 every HU_1 cycle model has `⊤ ∈ R_2` (TopBandK(2)
  holds there, §34.3z³⁷⁵), so `R_2` statements are true there for free.
* `mem_two_iff_of_aBot`, `b_flat_iff_cert`, `mem_two_iff_cert`: the normal form of `R_2` once `a ⊥ = ⊥`.
* `botImage_mem_succ`, `pStage_of_joinStage`: every stage from `R_1` on is closed under `F ⊥`; so JoinStage₂ ⟹ PStage₂,
  and `chainCross_of_joinStage_post`: JoinStage₂ ∧ JoinPost0 ⟹ ChainCross₂, with no branch split.
* `mem_two_of_joinBridge`, `mem_three_of_joinBridge`, `c1World_of_joinBridge`: JBridge(2) (a flat `y` with
  `J ≤ F y J`) ⟹ `J ∈ R_2` ⟹ C1 (world).
* `joinBridge_of_joinPost_flat`: if `p` is flat, JoinPost0 makes `p` the JBridge witness; so off `J = ⊤` JBridge
  follows from JoinPost0 ∧ JFlat≠⊤, and at `J = ⊤` it is a flat full row (TopJoin, `top_mem_two_iff_bridge`).
* `traceHyp_of_hu1`: HU_1 gives HU_0 and HT at every atom, the hypotheses of TraceJBridge (§34.3z⁴⁰⁶).
* `pStage2_of_topJoin`: TopJoin(2) (`⊤ ∈ R_2` at `J = ⊤`) with `p` flat at `J ≠ ⊤` gives PStage₂.
-/

namespace Mordor.OrbitHeight

open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **ChainCross_k ⟺ CrossStep on the chain.** -/
theorem crossStep_iff_chain {k : ℕ} {J : α} :
    (∀ i, (col F J)^[i] ⊥ ∉ Rk F k → J ≤ (col F J)^[i] ⊥) ↔
      (∀ i, (col F J)^[i] (⊥ : α) ∈ Rk F k → ¬ J ≤ (col F J)^[i] ⊥ →
        F ((col F J)^[i] ⊥) J ∈ Rk F k ∨ J ≤ F ((col F J)^[i] ⊥) J) := by
  constructor
  · intro hcc i _ _
    have hs : (col F J)^[i + 1] (⊥ : α) = F ((col F J)^[i] ⊥) J := Function.iterate_succ_apply' _ _ _
    by_cases hm : (col F J)^[i + 1] (⊥ : α) ∈ Rk F k
    · exact Or.inl (hs ▸ hm)
    · exact Or.inr (hs ▸ hcc (i + 1) hm)
  · intro hstep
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
          · rw [hs]; exact hstep i hR hJx
        · exact Or.inr (hJ.trans hle)
    intro i hi
    exact (key i).resolve_left hi

/-- Once `⊤ ∈ R_k`, the stage is everything. -/
theorem all_mem_of_top_mem {k : ℕ} (htop : (⊤ : α) ∈ Rk F k) (x : α) : x ∈ Rk F k :=
  Rk_down k le_top htop

/-- **Vacuity**: `⊤ ∈ R_k` makes ChainCross_k true for every `J`. -/
theorem chainCross_of_top_mem {k : ℕ} (htop : (⊤ : α) ∈ Rk F k) (J : α) :
    ∀ i, (col F J)^[i] ⊥ ∉ Rk F k → J ≤ (col F J)^[i] ⊥ :=
  fun _ hi => absurd (all_mem_of_top_mem htop _) hi

/-- **Vacuity**: `⊤ ∈ R_k` makes CrossStep_k true for every `J`. -/
theorem crossStep_of_top_mem {k : ℕ} (htop : (⊤ : α) ∈ Rk F k) (J : α) :
    ∀ x : α, x ∈ Rk F k → ¬ J ≤ x → F x J ∈ Rk F k ∨ J ≤ F x J :=
  fun _ _ _ => Or.inl (all_mem_of_top_mem htop _)

/-- **Normal form of `R_2` when `a ⊥ = ⊥`.** -/
theorem mem_two_iff_of_aBot (haB : a F ⊥ = ⊥) {x : α} :
    x ∈ Rk F 2 ↔ F ⊥ x = ⊥ ∨ (∃ y, F ⊥ y = ⊥ ∧ x ≤ a F y) ∨ F ⊥ (b F x) = ⊥ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, mem_succ_iff, mem_one_iff_flat_of_aBot haB, mem_one_iff_flat_of_aBot haB]
  constructor
  · rintro (h | ⟨y, hy, hxy⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨y, (mem_one_iff_flat_of_aBot haB).1 hy, hxy⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨y, hy, hxy⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨y, (mem_one_iff_flat_of_aBot haB).2 hy, hxy⟩)
    · exact Or.inr (Or.inr h)

/-- **Certificate form**: `b x` is flat iff some flat `z` is pre-fixed in column `x` (`F z x ≤ z`). -/
theorem b_flat_iff_cert {x : α} : F ⊥ (b F x) = ⊥ ↔ ∃ z, F ⊥ z = ⊥ ∧ F z x ≤ z := by
  constructor
  · intro h; exact ⟨b F x, h, (col_b x).le⟩
  · rintro ⟨z, hz, hzx⟩
    exact le_bot_iff.1 (((F ⊥).monotone (b_le hzx)).trans hz.le)

/-- **The encoding's certificate for `R_2`** (cc405's `R2e`, under `a ⊥ = ⊥`). -/
theorem mem_two_iff_cert (haB : a F ⊥ = ⊥) {x : α} :
    x ∈ Rk F 2 ↔ F ⊥ x = ⊥ ∨ (∃ y w, F ⊥ y = ⊥ ∧ x ≤ w ∧ w ≤ F y w) ∨ ∃ z, F ⊥ z = ⊥ ∧ F z x ≤ z := by
  rw [mem_two_iff_of_aBot haB, b_flat_iff_cert]
  constructor
  · rintro (h | ⟨y, hy, hxy⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨y, a F y, hy, hxy, (row_a y).ge⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨y, w, hy, hxw, hw⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨y, hy, hxw.trans (le_a hw)⟩)
    · exact Or.inr (Or.inr h)

/-- **JBridge ⟹ JoinStage₂**: a flat `y` with `J ≤ F y J` puts `J` into `R_2` (`J ≤ a y`, `y ∈ R_1`). -/
theorem mem_two_of_joinBridge {J y : α} (hy : F ⊥ y = ⊥) (hJ : J ≤ F y J) : J ∈ Rk F 2 :=
  mem_two_of_flatLine_gfp hy (le_a hJ)

/-- **JBridge ⟹ JoinStage₃.** -/
theorem mem_three_of_joinBridge {J y : α} (hy : F ⊥ y = ⊥) (hJ : J ≤ F y J) : J ∈ Rk F 3 :=
  Rk_mono (Nat.le_succ 2) (mem_two_of_joinBridge hy hJ)

/-- **TopJoin ⟹ UStage at the top**: `⊤ ∈ R_k` gives `u = F ⊥ ⊤ ∈ R_k` (the `J = ⊤` input of `pStage2_of_split`). -/
theorem uStage_of_top_mem {k : ℕ} (htop : (⊤ : α) ∈ Rk F k) : F ⊥ (⊤ : α) ∈ Rk F k :=
  all_mem_of_top_mem htop _

/-- **The split with TopJoin**: TopJoin at `J = ⊤` and `p` flat at `J ≠ ⊤` give PStage₂. -/
theorem pStage2_of_topJoin {J : α} (hflat : J ≠ ⊤ → F ⊥ (F ⊥ J) = ⊥) (htop : J = ⊤ → (⊤ : α) ∈ Rk F 2) :
    F ⊥ J ∈ Rk F 2 :=
  pStage2_of_split hflat (fun h => uStage_of_top_mem (htop h))

/-- **CrossStep only matters off `R_2`-membership of `J`**: if `J ∈ R_2`, `J ∈ R_3` with no chain argument. -/
theorem mem_three_of_mem_two {J : α} (h : J ∈ Rk F 2) : J ∈ Rk F 3 := Rk_mono (Nat.le_succ 2) h

/-- **Every stage from `R_1` on is closed under `F ⊥`**: `w ∈ R_{k+1}` ⟹ `F ⊥ w ∈ R_{k+1}`. (a-route: `F ⊥ w ≤ F y (a y)
= a y`; b-route: `F ⊥ w ≤ F (b w) w = b w`.) -/
theorem botImage_mem_succ : ∀ {k : ℕ} {w : α}, w ∈ Rk F (k + 1) → F ⊥ w ∈ Rk F (k + 1)
  | k, w, hw => by
    rcases (mem_succ_iff (F := F)).1 hw with h0 | ⟨y, hy, hwy⟩ | hb
    · cases k with
      | zero =>
        have hw0 : w ≤ a F ⊥ := (show w ≤ ⊥ from h0).trans bot_le
        have : F ⊥ w ≤ a F ⊥ := ((F ⊥).monotone hw0).trans (row_a ⊥).le
        exact mem_succ_of_a (bot_mem_Rk 0) this
      | succ j => exact Rk_mono (Nat.le_succ _) (botImage_mem_succ h0)
    · have : F ⊥ w ≤ a F y := ((F.mono bot_le) w).trans (((F y).monotone hwy).trans (row_a y).le)
      exact mem_succ_of_a hy this
    · have : F ⊥ w ≤ b F w := ((F.mono bot_le) w).trans (col_b w).le
      exact Rk_down (k + 1) this (Rk_mono (Nat.le_succ k) hb)

/-- **JoinStage₂ ⟹ PStage₂**: `J ∈ R_2` ⟹ `p = F ⊥ J ∈ R_2`. So JoinStage₂ ∧ JoinPost0 ⟹ ChainCross_2
(`chainCross_of_joinPost_stage`), with no branch split. -/
theorem pStage_of_joinStage {k : ℕ} {J : α} (hJ : J ∈ Rk F (k + 1)) : F ⊥ J ∈ Rk F (k + 1) :=
  botImage_mem_succ hJ

/-- **JoinStage₂ ∧ JoinPost0 ⟹ ChainCross_2.** -/
theorem chainCross_of_joinStage_post {J : α} (hJ : J ∈ Rk F 2) (hpost : J ≤ F (F ⊥ J) J) :
    ∀ i, (col F J)^[i] ⊥ ∉ Rk F 2 → J ≤ (col F J)^[i] ⊥ :=
  chainCross_of_joinPost_stage (pStage_of_joinStage (k := 1) hJ) hpost

/-- **JoinPost0 ∧ JFlat ⟹ JBridge**: when `p = F ⊥ J` is flat, `p` itself is the flat witness (§34.3z⁴⁰⁵). -/
theorem joinBridge_of_joinPost_flat {J : α} (hflat : F ⊥ (F ⊥ J) = ⊥) (hpost : J ≤ F (F ⊥ J) J) :
    ∃ y, F ⊥ y = ⊥ ∧ J ≤ F y J :=
  ⟨F ⊥ J, hflat, hpost⟩

/-- **JBridge(2) ⟹ C1 (world)**: if every HU_1 cycle gives two distinct height-3 points under a `J` that some flat
row post-fixes, there is no cycle. -/
theorem c1World_of_joinBridge {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hJB : HU F H 2 1 → Cyc →
      ∃ x y J w : α, height H x = 3 ∧ height H y = 3 ∧ y ≠ x ∧ x ⊔ y ≤ J ∧ F ⊥ w = ⊥ ∧ J ≤ F w J)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_joinStage3 IH hn Cyc
    (fun hu hc => by
      obtain ⟨x, y, J, w, hx, hy, hne, hxy, hw, hJ⟩ := hJB hu hc
      exact ⟨x, y, J, hx, hy, hne, hxy, mem_three_of_joinBridge hw hJ⟩) hk1

/-- **Placement of TraceJBridge (§34.3z⁴⁰⁶)**: HU_1 gives both hypotheses of TraceJBridge, HU_0 and HT at every atom
(in particular at the trace atoms of any cycle set). So TraceJBridge (HU_0 ∧ trace HT ⟹ JBridge) implies JBridge under
HU_1. -/
theorem traceHyp_of_hu1 {H : ℕ} (hu : HU F H 2 1) :
    HU F H 2 0 ∧ ∀ t : α, height H t = 1 → ∀ B : α, t ≤ B → 2 + 1 < height H B → ¬ F t B ≤ t :=
  ⟨fun s hs B hsB hB => hu s (hs.trans (Nat.zero_le 1)) B hsB hB,
   fun t ht B htB hB => hu t ht.le B htB hB⟩

end Mordor.OrbitHeight

