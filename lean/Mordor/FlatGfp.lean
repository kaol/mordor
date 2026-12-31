import Mordor.EdgeJoinStage
import Mordor.FeederStage
import Mordor.BiFixed
import Mordor.StageHinge
import Mordor.LateParent
import Mordor.HingeRegion

/-!
# FlatGfp (brief run 65, §34.3z⁴¹⁷): placements of the lead rung

FlatGfp_k(k): under `HU_{k−1}` and `AH_{k−1}` (every `x ∈ R_{k−1}` has `h (a x) ≤ k + 1`) there is no cycle set.
At `k = 2`, with `a ⊥ = ⊥` (forced by HU_1 and a cycle, `aBot_eq_bot_of_cycle_hu2`), `R_1` is the flat set, so the
contrapositive reads: under HU_1 every cycle set forces a flat point whose row has a post-fixed point of height ≥ 4.

* `ah_of_tight`: a tight `R_{k+1}` gives `AH_j` for every `j ≤ k` (one a-step, `mem_succ_of_a`).
* `c1World_of_flatGfp`: FlatGfp_k(k) ⟹ C1 in the level-`k` world (`hu_of_world` + `ah_of_tight`).
* `highGfp_of_aRoute`: under HT at `⊥` on high columns, a high point of `R_1 ∪ ↓a(R_1)` gives `y ∈ R_1` with a high gfp.
* `noCycle_of_aRoute_ah`: ARoute(2) (some internal edge join in `↓(R_1 ∪ a(R_1))`) ⟹ FlatGfp(2).
* `noCycle_of_edgeJoinStage_ah_tk`: EdgeJoinStage_2(2) ⟹ "HU_1 ∧ AH_1 ∧ TK_1 exclude cycles" (the b-route is the TK
  clause), so FlatGfp(2) and EdgeJoinStage_2(2) meet in that statement.
-/

namespace Mordor.OrbitHeight

open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- `AH_j` from a tight `R_{k+1}` (`j ≤ k`): `a x ∈ R_{j+1} ⊆ R_{k+1}` for `x ∈ R_j`. -/
theorem ah_of_tight {H k j : ℕ} (hj : j ≤ k) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) :
    ∀ x ∈ Rk F j, height H (a F x) ≤ k + 1 :=
  fun x hx => hk1 _ (Rk_mono (by omega) (mem_succ_of_a hx le_rfl))

/-- **FlatGfp_k(k) ⟹ C1 in the level-`k` world.** The world gives `HU_{k−1}` (`hu_of_world`) and `AH_{k−1}`
(`ah_of_tight`). -/
theorem c1World_of_flatGfp {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (Cyc : Prop) (hFG : HU F H k (k - 1) → (∀ x ∈ Rk F (k - 1), height H (a F x) ≤ k + 1) → ¬ Cyc)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) : ¬ Cyc :=
  hFG (hu_of_world IH hn hk hk1) (ah_of_tight (by omega) hk1)

/-- A high point of `R_1 ∪ ↓a(R_1)` gives a point of `R_1` whose gfp is high, given HT at `⊥` on high columns
(the b-route into `R_1` is then closed: `b w = ⊥` means `F ⊥ w = ⊥`). -/
theorem highGfp_of_aRoute {H k : ℕ} (hn : NoChain α (H + 1))
    (hbot : ∀ B : α, k + 1 < height H B → ¬ F ⊥ B ≤ ⊥) {w : α} (hw : k + 1 < height H w)
    (h : w ∈ Rk F 1 ∨ ∃ y ∈ Rk F 1, w ≤ a F y) : ∃ y ∈ Rk F 1, k + 1 < height H (a F y) := by
  have hmono : Monotone (height (α := α) H) := (height_strictMono hn).monotone
  rcases h with hw1 | ⟨y, hy, hwy⟩
  · rcases mem_succ_iff.1 hw1 with h0 | ⟨x, hx, hxa⟩ | hb
    · have hw0 : w ≤ ⊥ := h0
      exact ⟨⊥, bot_mem_Rk 1, lt_of_lt_of_le hw (hmono (hw0.trans bot_le))⟩
    · have hx0 : x ≤ ⊥ := hx
      exact ⟨⊥, bot_mem_Rk 1, lt_of_lt_of_le hw (hmono (hxa.trans ((a F).mono hx0)))⟩
    · exfalso
      have hb0 : b F w ≤ ⊥ := hb
      exact hbot w hw (le_of_eq (b_eq_bot_iff.1 (le_bot_iff.1 hb0)))
  · exact ⟨y, hy, lt_of_lt_of_le hw (hmono hwy)⟩

/-- HT at `⊥` on high columns from `HU_1`. -/
theorem hbot_of_hu {H k : ℕ} (hu : HU F H k 1) : ∀ B : α, k + 1 < height H B → ¬ F ⊥ B ≤ ⊥ :=
  fun B hB => hu ⊥ (by rw [height_bot_eq_zero]; omega) B bot_le hB

/-- **ARoute(2) ⟹ FlatGfp(2).** If under `HU_1` every cycle yields two distinct height-3 points (an internal edge's
lines) whose join lies in `R_1 ∪ ↓a(R_1)`, then `AH_1` excludes cycles. -/
theorem noCycle_of_aRoute_ah {H : ℕ} (hn : NoChain α (H + 1)) (Cyc : Prop) (hu : HU F H 2 1)
    (hAR : Cyc → ∃ x y : α, height H x = 3 ∧ height H y = 3 ∧ y ≠ x ∧
      (x ⊔ y ∈ Rk F 1 ∨ ∃ z ∈ Rk F 1, x ⊔ y ≤ a F z))
    (hah : ∀ x ∈ Rk F 1, height H (a F x) ≤ 3) : ¬ Cyc := fun hc => by
  obtain ⟨x, y, hx, hy, hne, hj⟩ := hAR hc
  have hjh : 3 < height H (x ⊔ y) := height_lt_sup_of_ne hn hx hy hne
  obtain ⟨z, hz, hza⟩ := highGfp_of_aRoute (k := 2) hn (hbot_of_hu hu) hjh hj
  have := hah z hz
  omega

/-- **EdgeJoinStage_2(2) ⟹ (HU_1 ∧ AH_1 ∧ TK_1 exclude cycles).** An internal edge join in `R_2` enters through
`R_1`, through `↓a(R_1)` (excluded by `AH_1` and HT at `⊥`, `highGfp_of_aRoute`) or through the b-route
`b j ∈ R_1`, i.e. a lower cell `F x j ≤ x` at a high column for `x = b j ∈ R_1` (excluded by `TK_1`). -/
theorem noCycle_of_edgeJoinStage_ah_tk {H : ℕ} (hn : NoChain α (H + 1)) (Cyc : Prop) (hu : HU F H 2 1)
    (hEJ : Cyc → ∃ x y : α, height H x = 3 ∧ height H y = 3 ∧ y ≠ x ∧ x ⊔ y ∈ Rk F 2)
    (hah : ∀ x ∈ Rk F 1, height H (a F x) ≤ 3) (htk : TK F H 2 1) : ¬ Cyc := fun hc => by
  obtain ⟨x, y, hx, hy, hne, hj⟩ := hEJ hc
  have hjh : 3 < height H (x ⊔ y) := height_lt_sup_of_ne hn hx hy hne
  rcases mem_succ_iff.1 hj with h1 | ha | hb
  · obtain ⟨z, hz, hza⟩ := highGfp_of_aRoute (k := 2) hn (hbot_of_hu hu) hjh (Or.inl h1)
    have := hah z hz; omega
  · obtain ⟨z, hz, hza⟩ := highGfp_of_aRoute (k := 2) hn (hbot_of_hu hu) hjh (Or.inr ha)
    have := hah z hz; omega
  · exact htk _ hb _ hjh (col_b (F := F) (x ⊔ y)).le

/-- **Ladder audit: C1 (world) at `k = 2` is StageTight(2).** The world's `HU_1` clause is implied by `R_3` tight
(`hu_of_world`, with `OHAt` below 2 from `ohAt_lt_four`), so "HU_1 ∧ R_3 tight ⟹ no cycle" and "R_3 tight ⟹ no cycle"
are the same statement. -/
theorem c1World_iff_stageTight_two {H : ℕ} (hn : NoChain α (H + 1)) (Cyc : Prop) :
    ((HU F H 2 1 ∧ ∀ z ∈ Rk F 3, height H z ≤ 3) → ¬ Cyc) ↔ ((∀ z ∈ Rk F 3, height H z ≤ 3) → ¬ Cyc) :=
  ⟨fun h ht => h ⟨hu_of_world (k := 2) (fun H' h' => ohAt_lt_four H' (by omega)) hn (by omega) ht, ht⟩,
   fun h hw => h hw.2⟩

/-- **FlatGfp(2) ⟹ C1 (world)** at `k = 2`, with the `OHAt` input discharged. -/
theorem c1World_two_of_flatGfp {H : ℕ} (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hFG : HU F H 2 1 → (∀ x ∈ Rk F 1, height H (a F x) ≤ 3) → ¬ Cyc)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_flatGfp (k := 2) (fun H' h' => ohAt_lt_four H' (by omega)) hn (by omega) Cyc hFG hk1

/-- The hinge top lies above both lines. -/
theorem sup_le_hingeTop (s L₀ L₁ : α) : L₀ ⊔ L₁ ≤ hingeTop F s L₀ L₁ :=
  le_sInf fun _ hT => sup_le hT.1 hT.2.1

/-- **HingeTopRoute(2) ⟹ FlatGfp(2)** (§34.3z⁴¹⁸; brief run 65's D2): if every cycle yields two distinct height-3
points whose hinge top over `⊥` lies in `R_1 ∪ ↓a(R_1)`, then `AH_1` excludes cycles. Through ARoute: the join is below
the hinge top. -/
theorem noCycle_of_hingeTopRoute_ah {H : ℕ} (hn : NoChain α (H + 1)) (Cyc : Prop) (hu : HU F H 2 1)
    (hD2 : Cyc → ∃ x y : α, height H x = 3 ∧ height H y = 3 ∧ y ≠ x ∧
      (hingeTop F ⊥ x y ∈ Rk F 1 ∨ ∃ z ∈ Rk F 1, hingeTop F ⊥ x y ≤ a F z))
    (hah : ∀ x ∈ Rk F 1, height H (a F x) ≤ 3) : ¬ Cyc :=
  noCycle_of_aRoute_ah hn Cyc hu (fun hc => by
    obtain ⟨x, y, hx, hy, hne, hT⟩ := hD2 hc
    refine ⟨x, y, hx, hy, hne, ?_⟩
    rcases hT with h1 | ⟨z, hz, hza⟩
    · exact Or.inl (Rk_down 1 (sup_le_hingeTop (F := F) ⊥ x y) h1)
    · exact Or.inr ⟨z, hz, (sup_le_hingeTop (F := F) ⊥ x y).trans hza⟩) hah

/-- The hinge top is monotone in the row: an `F s'`-prefixed bound is `F s`-prefixed for `s ≤ s'`. -/
theorem hingeTop_mono_row {s s' : α} (hs : s ≤ s') (L₀ L₁ : α) : hingeTop F s L₀ L₁ ≤ hingeTop F s' L₀ L₁ :=
  le_sInf fun T hT => sInf_le ⟨hT.1, hT.2.1, (F.mono hs T).trans hT.2.2⟩

/-- **D2MS ⟹ D2** (§34.3z⁴¹⁹): a hinge top over any row `s` below a gfp gives the hinge top over `⊥` below it. So
D2MS (witness above the meet atom `m`, hinge top over `m`), D2S and D2M all imply D2, hence FlatGfp under `AH_1`. -/
theorem noCycle_of_hingeTopRoute_row_ah {H : ℕ} (hn : NoChain α (H + 1)) (Cyc : Prop) (hu : HU F H 2 1)
    (hD2 : Cyc → ∃ x y s : α, height H x = 3 ∧ height H y = 3 ∧ y ≠ x ∧
      ∃ z ∈ Rk F 1, hingeTop F s x y ≤ a F z)
    (hah : ∀ x ∈ Rk F 1, height H (a F x) ≤ 3) : ¬ Cyc :=
  noCycle_of_hingeTopRoute_ah hn Cyc hu (fun hc => by
    obtain ⟨x, y, s, hx, hy, hne, z, hz, hza⟩ := hD2 hc
    exact ⟨x, y, hx, hy, hne, Or.inr ⟨z, hz, (hingeTop_mono_row (F := F) bot_le x y).trans hza⟩⟩) hah

end Mordor.OrbitHeight
