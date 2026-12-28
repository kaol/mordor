import Mordor

/-!
# CrossStep405 (brief run 60): CrossStep as the one-step form of ChainCross, its inputs, and its vacuity map

* `crossStep_iff_chain`: ChainCross_k is exactly CrossStep restricted to the points of the column-`J` chain (ladder
  audit: "CrossStep on the chain" is a restatement of ChainCross_k, not an intermediate rung).
* `pStage_of_crossStep`: CrossStep_k at `x = ⊥` gives `p = F ⊥ J ∈ R_k` or `J ∈ R_1`; so CrossStep_2 implies both branch
  inputs of `pStage2_of_split` at once (at `J = ⊤` it gives UStage2⊤ or `⊤ ∈ R_1`).
* `uStageTop_of_crossStep`: the `J = ⊤` instance.
* `mem_three_of_crossStep`: CrossStep_2 ⟹ `J ∈ R_3` (with `chainCross_of_crossStep`, `mem_succ_of_chainCross`).
* `all_mem_of_top_mem`, `chainCross_of_top_mem`, `crossStep_of_top_mem`: if `⊤ ∈ R_k` then ChainCross_k, CrossStep_k,
  PStage_k, UStage_k all hold trivially.  Vacuity: on closure 7 14 10 20 #18 and closure 7 18 10 20 #14 every HU_1 cycle
  model has `⊤ ∈ R_2` (TopBandK(2) holds there, §34.3z³⁷⁵), so every `R_2` statement is true there for free.
* `mem_two_iff_of_aBot`: the normal form of `R_2` once `a ⊥ = ⊥` (a theorem under HU_1 with a cycle,
  `aBot_eq_bot_of_cycle_hu2`): `x ∈ R_2` iff `x` is flat, or `x ≤ a y` for a flat `y`, or `b x` is flat.
* `mem_two_iff_cert`: the same with `b x` flat replaced by a flat pre-fixed point of column `x` (the certificate the
  brief's encoding cc405 uses).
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

/-- **CrossStep_k at `x = ⊥`**: `p = F ⊥ J ∈ R_k`, or `J ∈ R_1` (then `J ≤ a ⊥`). -/
theorem pStage_of_crossStep {k : ℕ} {J : α}
    (hstep : ∀ x : α, x ∈ Rk F k → ¬ J ≤ x → F x J ∈ Rk F k ∨ J ≤ F x J) :
    F ⊥ J ∈ Rk F k ∨ J ∈ Rk F 1 := by
  by_cases hJ : J ≤ ⊥
  · exact Or.inr (Rk_down 1 hJ (bot_mem_Rk 1))
  · rcases hstep ⊥ (bot_mem_Rk k) hJ with h | h
    · exact Or.inl h
    · exact Or.inr (mem_succ_of_a (bot_mem_Rk 0) (le_a h))

/-- **The `J = ⊤` branch**: CrossStep_k for `J = ⊤` gives UStage_k (`u = F ⊥ ⊤ ∈ R_k`) or `⊤ ∈ R_1`. -/
theorem uStageTop_of_crossStep {k : ℕ}
    (hstep : ∀ x : α, x ∈ Rk F k → ¬ (⊤ : α) ≤ x → F x ⊤ ∈ Rk F k ∨ (⊤ : α) ≤ F x ⊤) :
    F ⊥ (⊤ : α) ∈ Rk F k ∨ (⊤ : α) ∈ Rk F 1 :=
  pStage_of_crossStep hstep

/-- **CrossStep_2 ⟹ JoinStage₃.** -/
theorem mem_three_of_crossStep {H : ℕ} (hn : NoChain α (H + 1)) {J : α}
    (hstep : ∀ x : α, x ∈ Rk F 2 → ¬ J ≤ x → F x J ∈ Rk F 2 ∨ J ≤ F x J) : J ∈ Rk F 3 :=
  mem_succ_of_chainCross (k := 2) hn (chainCross_of_crossStep hstep)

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

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.crossStep_iff_chain
#print axioms Mordor.OrbitHeight.pStage_of_crossStep
#print axioms Mordor.OrbitHeight.uStageTop_of_crossStep
#print axioms Mordor.OrbitHeight.mem_three_of_crossStep
#print axioms Mordor.OrbitHeight.chainCross_of_top_mem
#print axioms Mordor.OrbitHeight.crossStep_of_top_mem
#print axioms Mordor.OrbitHeight.mem_two_iff_of_aBot
#print axioms Mordor.OrbitHeight.b_flat_iff_cert
#print axioms Mordor.OrbitHeight.mem_two_iff_cert
#print axioms Mordor.OrbitHeight.mem_two_of_joinBridge
#print axioms Mordor.OrbitHeight.mem_three_of_joinBridge
#print axioms Mordor.OrbitHeight.uStage_of_top_mem
#print axioms Mordor.OrbitHeight.pStage2_of_topJoin
#print axioms Mordor.OrbitHeight.mem_three_of_mem_two
#print axioms Mordor.OrbitHeight.botImage_mem_succ
#print axioms Mordor.OrbitHeight.pStage_of_joinStage
#print axioms Mordor.OrbitHeight.chainCross_of_joinStage_post
