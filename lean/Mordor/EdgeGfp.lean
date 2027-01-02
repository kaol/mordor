import Mordor.HingeOut
import Mordor.CycleAtom
import Mordor.HubAtom

/-!
# Brief438 (brief run 73): target-free payoffs and the hub-miss normal form on `J_C = ⊤`

Setting of `uf_of_cycle` (HubUF.lean): an abstract periodic cycle `c` of height-2 rows with height-3 lines `L (c i)`,
edge atoms `m_i = c i ⊓ c (i+1)` of height 1, lines closed (`hcl`), one edge atom join-prime against its predecessor
(`hstart`), and `⨆ c_i = ⊤` (`htop`).

* `mem_two_of_flat_pin`: a pin column of a point of `R_1` lies in `R_2` (the B-route; `hub_mem_two_of_pin` at any column).
* `hub_not_mem_two`: contradiction-mode normal form of `u ∉ R_2` (neither route from any `x ∈ R_1`).
* `cover_of_atom_le`: HT at the edge atom `m_i` above the lines and `m_i ≤ y` give the cover `c (i+1) ≤ m_i ⊔ F y ⊤`.
* `hubMiss_of_not_top` (**hub-miss lemma**): under HU_0 and edge-atom HT on `⨆ c_i = ⊤`, every `y` with `¬ ⊤ ≤ F y ⊤`
  misses some hub edge atom (`m_i ≤ F ⊥ ⊤`, `m_i ≰ y`) at which the cover by `F y ⊤` fails. So CGS⊤ fails iff every
  `y ∈ R_2` has such a miss.
* `cgsTop_iff_hubCover`: CGS⊤ (`∃ y ∈ R_2, ⊤ ≤ F y ⊤`) iff some `y ∈ R_2` covers every hub edge atom not below it.
* `c1World_of_cgsTop`: CGS⊤ under HU_1 ⟹ C1 (world) on the branch (payoff of CGS⊤_e, via `c1World_of_cycleGfpStage`).
* `c1World_of_edgeGfpStage`: EdgeGfpStage (some cycle edge `i` and `s ∈ R_2` with `L (c i) ⊔ L (c (i+1)) ≤ a s`)
  under HU_1 ⟹ C1 (world): the rung in the payoff gap, no `⊤` and no hub.
* `c1World_of_edgeGfpStageXE` / `c1World_of_edgeGfpStageHU0` (**conditional lemmas**): the tested statement EGS⊤
  (under edge-atom HT, resp. HU_0, over abstract cycle data with `⨆ c_i = ⊤`) ⟹ C1 (world); HU_1 supplies the world.
-/

namespace Mordor.OrbitHeight

open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **Pin columns of `R_1` points lie in `R_2`.** -/
theorem mem_two_of_flat_pin {x B : α} (hx : x ∈ Rk F 1) (hpin : F x B ≤ x) : B ∈ Rk F 2 :=
  mem_succ_of_le_b (k := 1) le_rfl (Rk_down 1 (b_le hpin) hx)

/-- **Contradiction mode at the hub.** If `u = F ⊥ ⊤ ∉ R_2`, no point of `R_1` pins the column `u` and no point of
`R_1` has `u` below its gfp. -/
theorem hub_not_mem_two (hu : F ⊥ (⊤ : α) ∉ Rk F 2) :
    (∀ x ∈ Rk F 1, ¬ F x (F ⊥ ⊤) ≤ x) ∧ (∀ z ∈ Rk F 1, ¬ F ⊥ (⊤ : α) ≤ a F z) :=
  ⟨fun x hx hpin => hu (mem_two_of_flat_pin hx hpin),
   fun z hz hle => hu (mem_succ_of_a (k := 1) hz hle)⟩

/-- **Cover at an edge atom below `y`.** HT at `m_i` on the columns above `L (c i)` and `m_i ≤ y` give
`c (i+1) ≤ m_i ⊔ F y ⊤` (the hinge `hingeK_U` at `T = ⊤`). -/
theorem cover_of_atom_le {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hxe : ∀ i B, 3 < height H B → L (c i) ≤ B → ¬ F (c i ⊓ c (i + 1)) B ≤ c i ⊓ c (i + 1))
    (i : ℕ) (y : α) (hmy : c i ⊓ c (i + 1) ≤ y) : c (i + 1) ≤ (c i ⊓ c (i + 1)) ⊔ F y ⊤ := by
  have hnle : ¬ L (c (i + 1)) ≤ L (c i) := fun h =>
    hne i (eq_of_le_of_height_ge hn h (by rw [hL, hL]))
  have h := hingeK_U (k := 2) hn (s := c i ⊓ c (i + 1)) (L₀ := L (c i)) (L₁ := L (c (i + 1))) (b := c (i + 1))
    (by rw [hat i]) (fun B hB hLB _ => hxe i B hB hLB)
    (hcl i _ inf_le_left) (hcl (i + 1) _ inf_le_right) (hL i) (le_of_eq (hL (i + 1))) (hk (i + 1))
    inf_le_right (hedge i) (hself (i + 1)) hnle le_top le_top le_top
  rw [sup_comm]
  exact h.trans (sup_le_sup_right (F.mono hmy ⊤) _)

/-- **Hub-miss lemma.** On `⨆ c_i = ⊤`, under HU_0 and edge-atom HT above the lines, every `y ∉ U`
(`¬ ⊤ ≤ F y ⊤`) misses a hub edge atom: some `m_i ≤ F ⊥ ⊤` with `m_i ≰ y` and `c (i+1) ≰ m_i ⊔ F y ⊤`. -/
theorem hubMiss_of_not_top {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu0 : ∀ i B, 3 < height H B → L (c i) ≤ B → ¬ F ⊥ B ≤ ⊥)
    (hxe : ∀ i B, 3 < height H B → L (c i) ≤ B → ¬ F (c i ⊓ c (i + 1)) B ≤ c i ⊓ c (i + 1))
    (hstart : ∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x)
    (htop : ∀ x, (∀ i, c i ≤ x) → (⊤ : α) ≤ x) (y : α) (hy : ¬ (⊤ : α) ≤ F y ⊤) :
    ∃ i, c i ⊓ c (i + 1) ≤ F ⊥ ⊤ ∧ ¬ c i ⊓ c (i + 1) ≤ y ∧
      ¬ c (i + 1) ≤ (c i ⊓ c (i + 1)) ⊔ F y ⊤ := by
  by_contra hno
  push_neg at hno
  apply hy
  refine (topCore_iff_cover_hub hn c L n hn0 hper hk hL hself hedge hne hat hcl hu0 hstart htop y
    (F.mono bot_le ⊤)).2 ?_
  intro i hmu
  by_cases hmy : c i ⊓ c (i + 1) ≤ y
  · exact cover_of_atom_le hn c L hk hL hself hedge hne hat hcl hxe i y hmy
  · exact hno i hmu hmy

/-- **CGS⊤ in cover form.** On `⨆ c_i = ⊤` under HU_0 and edge-atom HT: some `y ∈ R_2` has `⊤ ≤ F y ⊤` iff some
`y ∈ R_2` covers (by `F y ⊤`) every hub edge atom that is not below `y`. -/
theorem cgsTop_iff_hubCover {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu0 : ∀ i B, 3 < height H B → L (c i) ≤ B → ¬ F ⊥ B ≤ ⊥)
    (hxe : ∀ i B, 3 < height H B → L (c i) ≤ B → ¬ F (c i ⊓ c (i + 1)) B ≤ c i ⊓ c (i + 1))
    (hstart : ∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x)
    (htop : ∀ x, (∀ i, c i ≤ x) → (⊤ : α) ≤ x) :
    (∃ y ∈ Rk F 2, (⊤ : α) ≤ F y ⊤) ↔
      ∃ y ∈ Rk F 2, ∀ i, c i ⊓ c (i + 1) ≤ F ⊥ ⊤ → ¬ c i ⊓ c (i + 1) ≤ y →
        c (i + 1) ≤ (c i ⊓ c (i + 1)) ⊔ F y ⊤ := by
  constructor
  · rintro ⟨y, hy2, hy⟩
    exact ⟨y, hy2, fun i _ _ => le_top.trans (hy.trans le_sup_right)⟩
  · rintro ⟨y, hy2, hcov⟩
    refine ⟨y, hy2, ?_⟩
    by_contra hnt
    obtain ⟨i, hmu, hmy, hfail⟩ :=
      hubMiss_of_not_top hn c L n hn0 hper hk hL hself hedge hne hat hcl hu0 hxe hstart htop y hnt
    exact hfail (hcov i hmu hmy)

/-- **CGS⊤ ⟹ C1 (world) on the branch.** If under HU_1 every cycle has two distinct height-3 points and some
`y ∈ R_2` with `⊤ ≤ F y ⊤`, there is no cycle when `R_3` is tight. (Payoff of CGS⊤_e; no UF, no hub.) -/
theorem c1World_of_cgsTop {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hCT : HU F H 2 1 → Cyc → ∃ x z : α, height H x = 3 ∧ height H z = 3 ∧ z ≠ x ∧
      ∃ y ∈ Rk F 2, (⊤ : α) ≤ F y ⊤)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_cycleGfpStage IH hn Cyc (fun hu hc => by
    obtain ⟨x, z, hx, hz, hne, y, hy2, hy⟩ := hCT hu hc
    exact ⟨x, z, hx, hz, hne, y, hy2, le_top.trans (le_a hy)⟩) hk1

/-- **EdgeGfpStage ⟹ C1 (world).** If under HU_1 every cycle (as abstract data with distinct consecutive height-3
lines) has an edge `i` and `s ∈ R_2` with `L (c i) ⊔ L (c (i+1)) ≤ a s`, there is no cycle when `R_3` is tight.
The rung in the payoff gap of `c1World_of_cycleGfpStage`: no `⊤`, no hub, no named witness. -/
theorem c1World_of_edgeGfpStage {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hEG : HU F H 2 1 → Cyc → ∃ (c : ℕ → α) (L : α → α), (∀ i, height H (L (c i)) = 3) ∧
      (∀ i, L (c (i + 1)) ≠ L (c i)) ∧ ∃ i, ∃ s ∈ Rk F 2, L (c i) ⊔ L (c (i + 1)) ≤ a F s)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_cycleGfpStage IH hn Cyc (fun hu hc => by
    obtain ⟨c, L, hL, hne, i, s, hs2, hle⟩ := hEG hu hc
    exact ⟨L (c i), L (c (i + 1)), hL i, hL (i + 1), hne i, s, hs2, hle⟩) hk1

/-- **Conditional lemma: EdgeGfpStage⊤ under edge-atom HT ⟹ C1 (world) on the branch.** `hEGS` is the tested
statement EGS⊤_XE for this `F`, over abstract cycle data with `⨆ c_i = ⊤`: HT at the edge atoms (every column of
height ≥ 4 above the atom, as probed) gives
an edge `i` and `s ∈ R_2` with `L (c i) ⊔ L (c (i+1)) ≤ a s`. No HU_0, no hub, no `⊤ ≤ a s`, no named witness.
HU_1 supplies the edge-atom HT. -/
theorem c1World_of_edgeGfpStageXE {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hcyc : HU F H 2 1 → Cyc → ∃ (c : ℕ → α) (L : α → α) (n : ℕ), 0 < n ∧ (∀ i, c (i + n) = c i) ∧
      (∀ i, height H (c i) = 2) ∧ (∀ i, height H (L (c i)) = 3) ∧ (∀ i, c i ≤ L (c i)) ∧
      (∀ i, c (i + 1) ≤ L (c i)) ∧ (∀ i, L (c (i + 1)) ≠ L (c i)) ∧
      (∀ i, height H (c i ⊓ c (i + 1)) = 1) ∧
      (∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i)) ∧
      (∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x) ∧
      (∀ x, (∀ i, c i ≤ x) → (⊤ : α) ≤ x))
    (hEGS : ∀ (c : ℕ → α) (L : α → α) (n : ℕ), 0 < n → (∀ i, c (i + n) = c i) →
      (∀ i, height H (c i) = 2) → (∀ i, height H (L (c i)) = 3) → (∀ i, c i ≤ L (c i)) →
      (∀ i, c (i + 1) ≤ L (c i)) → (∀ i, L (c (i + 1)) ≠ L (c i)) →
      (∀ i, height H (c i ⊓ c (i + 1)) = 1) →
      (∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i)) →
      (∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x) →
      (∀ x, (∀ i, c i ≤ x) → (⊤ : α) ≤ x) →
      (∀ i B, 3 < height H B → c i ⊓ c (i + 1) ≤ B → ¬ F (c i ⊓ c (i + 1)) B ≤ c i ⊓ c (i + 1)) →
      ∃ i, ∃ s ∈ Rk F 2, L (c i) ⊔ L (c (i + 1)) ≤ a F s)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_edgeGfpStage IH hn Cyc (fun hu hc => by
    obtain ⟨c, L, n, hn0, hper, hk, hL, hself, hedge, hne, hat, hcl, hstart, htop⟩ := hcyc hu hc
    exact ⟨c, L, hL, hne, hEGS c L n hn0 hper hk hL hself hedge hne hat hcl hstart htop
      (fun i B hB hmB => hu _ (by rw [hat i]) B hmB hB)⟩) hk1

/-- **§34.3z⁴³⁸ worker: EdgeGfpStage under edge-atom HT on every cycle ⟹ C1 (world).** The same as
`c1World_of_edgeGfpStageXE` with the hypothesis `⨆ c_i = ⊤` dropped from both the cycle data and the tested
statement: `c1World_of_cycleGfpStage` needs only two distinct lines below `a s`, on either branch. -/
theorem c1World_of_edgeGfpStageXE_all {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hcyc : HU F H 2 1 → Cyc → ∃ (c : ℕ → α) (L : α → α) (n : ℕ), 0 < n ∧ (∀ i, c (i + n) = c i) ∧
      (∀ i, height H (c i) = 2) ∧ (∀ i, height H (L (c i)) = 3) ∧ (∀ i, c i ≤ L (c i)) ∧
      (∀ i, c (i + 1) ≤ L (c i)) ∧ (∀ i, L (c (i + 1)) ≠ L (c i)) ∧
      (∀ i, height H (c i ⊓ c (i + 1)) = 1))
    (hEGS : ∀ (c : ℕ → α) (L : α → α) (n : ℕ), 0 < n → (∀ i, c (i + n) = c i) →
      (∀ i, height H (c i) = 2) → (∀ i, height H (L (c i)) = 3) → (∀ i, c i ≤ L (c i)) →
      (∀ i, c (i + 1) ≤ L (c i)) → (∀ i, L (c (i + 1)) ≠ L (c i)) →
      (∀ i, height H (c i ⊓ c (i + 1)) = 1) →
      (∀ i B, 3 < height H B → c i ⊓ c (i + 1) ≤ B → ¬ F (c i ⊓ c (i + 1)) B ≤ c i ⊓ c (i + 1)) →
      ∃ i, ∃ s ∈ Rk F 2, L (c i) ⊔ L (c (i + 1)) ≤ a F s)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_edgeGfpStage IH hn Cyc (fun hu hc => by
    obtain ⟨c, L, n, hn0, hper, hk, hL, hself, hedge, hne, hat⟩ := hcyc hu hc
    exact ⟨c, L, hL, hne, hEGS c L n hn0 hper hk hL hself hedge hne hat
      (fun i B hB hmB => hu _ (by rw [hat i]) B hmB hB)⟩) hk1

/-- **Conditional lemma, HU_0 form.** The same with `hEGS` under HU_0 (HT at `⊥` on every column of height ≥ 4)
instead of edge-atom HT. -/
theorem c1World_of_edgeGfpStageHU0 {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hcyc : HU F H 2 1 → Cyc → ∃ (c : ℕ → α) (L : α → α) (n : ℕ), 0 < n ∧ (∀ i, c (i + n) = c i) ∧
      (∀ i, height H (c i) = 2) ∧ (∀ i, height H (L (c i)) = 3) ∧ (∀ i, c i ≤ L (c i)) ∧
      (∀ i, c (i + 1) ≤ L (c i)) ∧ (∀ i, L (c (i + 1)) ≠ L (c i)) ∧
      (∀ i, height H (c i ⊓ c (i + 1)) = 1) ∧
      (∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i)) ∧
      (∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x) ∧
      (∀ x, (∀ i, c i ≤ x) → (⊤ : α) ≤ x))
    (hEGS : ∀ (c : ℕ → α) (L : α → α) (n : ℕ), 0 < n → (∀ i, c (i + n) = c i) →
      (∀ i, height H (c i) = 2) → (∀ i, height H (L (c i)) = 3) → (∀ i, c i ≤ L (c i)) →
      (∀ i, c (i + 1) ≤ L (c i)) → (∀ i, L (c (i + 1)) ≠ L (c i)) →
      (∀ i, height H (c i ⊓ c (i + 1)) = 1) →
      (∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i)) →
      (∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x) →
      (∀ x, (∀ i, c i ≤ x) → (⊤ : α) ≤ x) →
      (∀ B, 3 < height H B → ¬ F ⊥ B ≤ ⊥) →
      ∃ i, ∃ s ∈ Rk F 2, L (c i) ⊔ L (c (i + 1)) ≤ a F s)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_edgeGfpStage IH hn Cyc (fun hu hc => by
    obtain ⟨c, L, n, hn0, hper, hk, hL, hself, hedge, hne, hat, hcl, hstart, htop⟩ := hcyc hu hc
    have hb0 : height H (⊥ : α) = 0 := height_bot_eq_zero
    exact ⟨c, L, hL, hne, hEGS c L n hn0 hper hk hL hself hedge hne hat hcl hstart htop
      (fun B hB => hu ⊥ (by omega) B bot_le hB)⟩) hk1

/-- **§34.3z⁴³⁸ worker: EdgeGfpStage under HU_0 and edge-atom HT on every cycle ⟹ C1 (world).** No `⨆ c_i = ⊤`:
the tested statement (EGS_HU0XE, any `J_C`) covers both branches. HU_1 supplies HT at `⊥` and at the edge atoms. -/
theorem c1World_of_edgeGfpStageHU0XE_all {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hcyc : HU F H 2 1 → Cyc → ∃ (c : ℕ → α) (L : α → α) (n : ℕ), 0 < n ∧ (∀ i, c (i + n) = c i) ∧
      (∀ i, height H (c i) = 2) ∧ (∀ i, height H (L (c i)) = 3) ∧ (∀ i, c i ≤ L (c i)) ∧
      (∀ i, c (i + 1) ≤ L (c i)) ∧ (∀ i, L (c (i + 1)) ≠ L (c i)) ∧
      (∀ i, height H (c i ⊓ c (i + 1)) = 1))
    (hEGS : ∀ (c : ℕ → α) (L : α → α) (n : ℕ), 0 < n → (∀ i, c (i + n) = c i) →
      (∀ i, height H (c i) = 2) → (∀ i, height H (L (c i)) = 3) → (∀ i, c i ≤ L (c i)) →
      (∀ i, c (i + 1) ≤ L (c i)) → (∀ i, L (c (i + 1)) ≠ L (c i)) →
      (∀ i, height H (c i ⊓ c (i + 1)) = 1) →
      (∀ B, 3 < height H B → ¬ F ⊥ B ≤ (⊥ : α)) →
      (∀ i B, 3 < height H B → c i ⊓ c (i + 1) ≤ B → ¬ F (c i ⊓ c (i + 1)) B ≤ c i ⊓ c (i + 1)) →
      ∃ i, ∃ s ∈ Rk F 2, L (c i) ⊔ L (c (i + 1)) ≤ a F s)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_edgeGfpStage IH hn Cyc (fun hu hc => by
    obtain ⟨c, L, n, hn0, hper, hk, hL, hself, hedge, hne, hat⟩ := hcyc hu hc
    have hb0 : height H (⊥ : α) = 0 := height_bot_eq_zero
    exact ⟨c, L, hL, hne, hEGS c L n hn0 hper hk hL hself hedge hne hat
      (fun B hB => hu ⊥ (by omega) B bot_le hB)
      (fun i B hB hmB => hu _ (by rw [hat i]) B hmB hB)⟩) hk1

end Mordor.OrbitHeight

