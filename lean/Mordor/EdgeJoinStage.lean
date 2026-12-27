import Mordor.TopEntry
import Mordor.HUCycle
import Mordor.EdgePolygon
import Mordor.StageNB

/-!
# EdgeJoinStage (brief run 58, §34.3z⁴⁰¹): the payoff of the lead programme

The lead candidate EdgeJoinStage_j(k) says: every nonempty successor-closed set S of height-k rows (q < λ_q) has an
edge c → e inside S whose line join λ_c ⊔ λ_e lies in the stage R_j (j = k or k + 1), under HU_{k−1}.
An edge has λ_e ≠ λ_c, both of height k + 1, so the join has height ≥ k + 2. The level-k world makes R_{k+1}
tight, so it cannot contain that join. This file proves exactly that payoff, for an abstract cycle predicate, in the
style of `c1World_of_topBandK` (TopEntry.lean):

* `height_lt_sup_of_ne`: two distinct points of one height have a strictly higher join.
* `sup_not_mem_world`: in the level-k world no join of two distinct height-(k+1) points lies in R_{k+1}.
* `c1World_of_edgeJoinStage`: EdgeJoinStage_{k+1}(k) (HU_{k−1}-form) gives C1 in the level-k world.
* `c1World_of_edgeJoinStage_k`: the same from the stronger R_k form (EdgeJoinStage_k(k)).
* `sup_not_mem_of_entry`, `entryC1_of_edgeJoinStage`: EdgeJoinStage_k ⟹ EntryC1 (EH_k excludes cycles).
* `c1World_of_entryC1`, `c1World_of_ahc1`: Programmes B and C give C1 in the level-k world (`tight_succ_iff`).
* `mem_two_of_flatLine_gfp`: the lead's a-route step (flat line, gfp above w ⟹ w ∈ R_2).
* `mem_two_of_joinPost`, `mem_two_of_le_joinPost` (§34.3z⁴⁰²): JoinPost0 (`J ≤ F (F ⊥ J) J`) with JFlat
  (`F ⊥ (F ⊥ J) = ⊥`) puts the line join `J` of a cycle set, and every edge join below it, into `R_2`.
* `topBandW_hyp_of_ahc1` (verdict round): AHC1's hypothesis `TK_k ∧ AH_k` gives TopBandW's hypothesis
  `HU_{k−1} ∧ ⊤ ∉ R_{k+1}`, so TopBandW(k) ⟹ AHC1(k).
-/

namespace Mordor.OrbitHeight

open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- Two distinct points of one height have a strictly higher join. -/
theorem height_lt_sup_of_ne {H m : ℕ} (hn : NoChain α (H + 1)) {x y : α}
    (hx : height H x = m) (hy : height H y = m) (hne : y ≠ x) : m < height H (x ⊔ y) := by
  have hlt : x < x ⊔ y := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro h
    have hyx : y ≤ x := by rw [h]; exact le_sup_right
    rcases lt_or_eq_of_le hyx with hl | he
    · have := height_strictMono hn hl; omega
    · exact hne he
  have := height_strictMono hn hlt
  omega

/-- In the level-`k` world (`R_{k+1}` tight) the join of two distinct height-`(k+1)` points is not in `R_{k+1}`. -/
theorem sup_not_mem_world {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {x y : α} (hx : height H x = k + 1) (hy : height H y = k + 1) (hne : y ≠ x) : x ⊔ y ∉ Rk F (k + 1) :=
  fun hm => by
    have h1 := hk1 _ hm
    have h2 := height_lt_sup_of_ne hn hx hy hne
    omega

/-- **Conditional payoff of EdgeJoinStage_{k+1}(k)**, for an abstract cycle predicate `Cyc`: if under `HU_{k−1}`
every cycle yields two distinct height-`(k+1)` points (the lines of an edge) whose join lies in `R_{k+1}`, then C1
holds in the level-`k` world. -/
theorem c1World_of_edgeJoinStage {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (Cyc : Prop)
    (hEJ : HU F H k (k - 1) → Cyc →
      ∃ x y : α, height H x = k + 1 ∧ height H y = k + 1 ∧ y ≠ x ∧ x ⊔ y ∈ Rk F (k + 1))
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) : ¬ Cyc := fun hc => by
  obtain ⟨x, y, hx, hy, hne, hm⟩ := hEJ (hu_of_world IH hn hk hk1) hc
  exact sup_not_mem_world hn hk1 hx hy hne hm

/-- The stronger stage-`k` form (EdgeJoinStage_k(k): the join already lies in `R_k`) gives the same payoff. -/
theorem c1World_of_edgeJoinStage_k {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (Cyc : Prop)
    (hEJ : HU F H k (k - 1) → Cyc →
      ∃ x y : α, height H x = k + 1 ∧ height H y = k + 1 ∧ y ≠ x ∧ x ⊔ y ∈ Rk F k)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) : ¬ Cyc :=
  c1World_of_edgeJoinStage IH hn hk Cyc
    (fun hu hc => by
      obtain ⟨x, y, hx, hy, hne, hm⟩ := hEJ hu hc
      exact ⟨x, y, hx, hy, hne, Rk_mono (Nat.le_succ k) hm⟩) hk1


/-- An `R_k` of height `≤ k + 1` (EH_k) contains no join of two distinct height-`(k+1)` points. -/
theorem sup_not_mem_of_entry {H k : ℕ} (hn : NoChain α (H + 1)) (hEH : ∀ z ∈ Rk F k, height H z ≤ k + 1)
    {x y : α} (hx : height H x = k + 1) (hy : height H y = k + 1) (hne : y ≠ x) : x ⊔ y ∉ Rk F k :=
  fun hm => by
    have h1 := hEH _ hm
    have h2 := height_lt_sup_of_ne hn hx hy hne
    omega

/-- **EdgeJoinStage_k ⟹ EntryC1**: if every cycle yields an edge join in `R_k`, then an `R_k` of height `≤ k + 1`
excludes cycles (no HT hypothesis on either side). -/
theorem entryC1_of_edgeJoinStage {H k : ℕ} (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hEJ : Cyc → ∃ x y : α, height H x = k + 1 ∧ height H y = k + 1 ∧ y ≠ x ∧ x ⊔ y ∈ Rk F k)
    (hEH : ∀ z ∈ Rk F k, height H z ≤ k + 1) : ¬ Cyc := fun hc => by
  obtain ⟨x, y, hx, hy, hne, hm⟩ := hEJ hc
  exact sup_not_mem_of_entry hn hEH hx hy hne hm

/-- **EntryC1 ⟹ C1 in the world** (Programme B's payoff): the world's tight `R_{k+1}` gives EH_k. -/
theorem c1World_of_entryC1 {H k : ℕ} (Cyc : Prop) (hEC : (∀ z ∈ Rk F k, height H z ≤ k + 1) → ¬ Cyc)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) : ¬ Cyc :=
  hEC (fun z hz => hk1 z (Rk_mono (Nat.le_succ k) hz))

/-- **AHC1 ⟹ C1 in the world** (Programme C's payoff): the world's tight `R_{k+1}` gives `TK_k` and `AH_k`
(`tight_succ_iff`). -/
theorem c1World_of_ahc1 {H k : ℕ} (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hAH : TK F H k k → (∀ x ∈ Rk F k, height H (a F x) ≤ k + 1) → ¬ Cyc)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) : ¬ Cyc := by
  obtain ⟨_, ha, htk⟩ := (tight_succ_iff hn).1 hk1
  exact hAH htk ha

/-- **The lead's a-route, one step**: a flat line (`F ⊥ λ = ⊥`, so `λ ∈ R_1`) whose row has its gfp above `w`
puts `w` into `R_2`. In the generic models `w = λ_c ⊔ λ_e` and `a λ_c = J`. -/
theorem mem_two_of_flatLine_gfp {l w : α} (hflat : F ⊥ l = ⊥) (hw : w ≤ a F l) : w ∈ Rk F 2 :=
  mem_succ_of_a (flat_bot_mem_one (le_of_eq hflat)) hw

/-- **TopBandW ⟹ AHC1** (placement, §34.3z⁴⁰¹): `TK_k ∧ AH_k` gives `HU_{k−1}` (from `OHAt` below `k`) and
`⊤ ∉ R_{k+1}` (a full row in `R_k` would have gfp `⊤`, against `AH_k`). -/
theorem topBandW_hyp_of_ahc1 {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (htk : TK F H k k) (hah : ∀ x ∈ Rk F k, height H (a F x) ≤ k + 1) (htop : k + 1 < height H (⊤ : α)) :
    HU F H k (k - 1) ∧ (⊤ : α) ∉ Rk F (k + 1) := by
  have htk' : TK F H k (k - 1) := fun x hx => htk x (Rk_mono (by omega) hx)
  refine ⟨fun s hs B hsB hB => htUp_of_tk_ohBelow (j := k - 1) (fun H' hH' => IH H' (by omega)) hn htk' hs hsB hB, ?_⟩
  intro h
  obtain ⟨r, hr, hrt⟩ := (top_mem_succ_iff_of_tk htk htop).1 h
  have hat : a F r = ⊤ := top_unique (le_a hrt.ge)
  have := hah r hr
  rw [hat] at this
  omega

/-- **JoinPost0 ∧ JFlat ⟹ JoinStage₂** (§34.3z⁴⁰², direct): if `p = F ⊥ J` is flat (`F ⊥ p = ⊥`) and `J` is post-fixed
in row `p` (`J ≤ F p J`), then `J ∈ R_2`. -/
theorem mem_two_of_joinPost {J : α} (hflat : F ⊥ (F ⊥ J) = ⊥) (hpost : J ≤ F (F ⊥ J) J) : J ∈ Rk F 2 :=
  mem_two_of_flatLine_gfp hflat (le_a hpost)

/-- The same for every point below `J`: in particular every edge join `λ_c ⊔ λ_e ≤ J` of a cycle set whose line join is
`J` lies in `R_2`, which is EdgeJoinStage₂ for that set (at every internal edge). -/
theorem mem_two_of_le_joinPost {J w : α} (hflat : F ⊥ (F ⊥ J) = ⊥) (hpost : J ≤ F (F ⊥ J) J) (hw : w ≤ J) :
    w ∈ Rk F 2 :=
  Rk_down 2 hw (mem_two_of_joinPost hflat hpost)

end Mordor.OrbitHeight

