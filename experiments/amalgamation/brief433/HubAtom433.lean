import Mordor

/-!
# HubAtom433 (brief run 71): the hub's edge-atom skeleton lies in `U`; HubAtomStage ⟹ C1 (world) on `J_C = ⊤`

Setting of `uf_of_cycle` (HubUF.lean): an abstract periodic cycle `c` of height-2 rows with height-3 lines `L (c i)`,
edge atoms `m_i = c i ⊓ c (i+1)` of height 1, lines closed for every row below `c i` (`hcl`), `hstart`, and
`⨆ c_i = ⊤` (`htop`). `u = F ⊥ ⊤` is the hub.

* `top_le_of_hubAtoms_le`: HU_0 on the columns above the lines and HT only at the **hub edge atoms** (`m_i ≤ u`)
  on the columns above the lines: every `y` above every hub edge atom has `⊤ ≤ F y ⊤` (`y ∈ U`). The UF proof, with
  the point `y` in place of `u`: at a hub edge the hinge at `T = ⊤` gives `c (i+1) ≤ F m_i ⊤ ⊔ m_i ≤ F y ⊤ ⊔ m_i`; at
  an edge off the hub `cover_of_hub_miss` gives `c (i+1) ≤ m_i ⊔ u ≤ m_i ⊔ F y ⊤`; `cover_prop` closes.
* `uf_of_cycle_hubXE`: UF with HT only at the hub edge atoms (`y = u`).
* `c1World_of_hubAtomStage`: under HU_1, if every cycle carries the abstract-cycle data and some `y ∈ R_2` lies
  above every hub edge atom (e.g. `y = s_u`, the join of the hub edge atoms), there is no cycle when `R_3` is tight.
  (HubAtomStage ⟹ C1 (world) on the branch; `HubStage` is the case `y = u`.)
-/

namespace Mordor.OrbitHeight

open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **Every upper bound of the hub edge atoms lies in `U`.** HU_0 above the lines, HT at the hub edge atoms
(`m_i ≤ F ⊥ ⊤`) above the lines, `⨆ c_i = ⊤`: any `y` with `m_i ≤ y` for every hub edge atom has `⊤ ≤ F y ⊤`. -/
theorem top_le_of_hubAtoms_le {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu0 : ∀ i B, 3 < height H B → L (c i) ≤ B → ¬ F ⊥ B ≤ ⊥)
    (hxh : ∀ i, c i ⊓ c (i + 1) ≤ F ⊥ ⊤ →
      ∀ B, 3 < height H B → L (c i) ≤ B → ¬ F (c i ⊓ c (i + 1)) B ≤ c i ⊓ c (i + 1))
    (hstart : ∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x)
    (htop : ∀ x, (∀ i, c i ≤ x) → (⊤ : α) ≤ x)
    (y : α) (hy : ∀ i, c i ⊓ c (i + 1) ≤ F ⊥ ⊤ → c i ⊓ c (i + 1) ≤ y) :
    (⊤ : α) ≤ F y ⊤ := by
  set V := F y (⊤ : α) with hV
  have huV : F ⊥ (⊤ : α) ≤ V := F.mono bot_le ⊤
  have hcap : ∀ i, c (i + 1) ≤ V ⊔ (c i ⊓ c (i + 1)) := by
    intro i
    set m := c i ⊓ c (i + 1) with hm
    by_cases hmu : m ≤ F ⊥ ⊤
    · have hnle : ¬ L (c (i + 1)) ≤ L (c i) := fun h =>
        hne i (eq_of_le_of_height_ge hn h (by rw [hL, hL]))
      have h := hingeK_U (k := 2) hn (s := m) (L₀ := L (c i)) (L₁ := L (c (i + 1))) (b := c (i + 1))
        (by rw [hat i]) (fun B hB hLB _ => hxh i hmu B hB hLB)
        (hcl i m inf_le_left) (hcl (i + 1) m inf_le_right) (hL i) (le_of_eq (hL (i + 1))) (hk (i + 1))
        inf_le_right (hedge i) (hself (i + 1)) hnle le_top le_top le_top
      exact h.trans (sup_le_sup_right (F.mono (hy i hmu) ⊤) m)
    · have h := cover_of_hub_miss hn c L hk hL hself hedge hne hat hcl hu0 i hmu
      rw [sup_comm]
      exact h.trans (sup_le_sup_left huV m)
  exact htop V (cover_prop c n hn0 hper V hstart hcap)

/-- **UF needs HT only at the hub edge atoms** (`y = u` in `top_le_of_hubAtoms_le`). -/
theorem uf_of_cycle_hubXE {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu0 : ∀ i B, 3 < height H B → L (c i) ≤ B → ¬ F ⊥ B ≤ ⊥)
    (hxh : ∀ i, c i ⊓ c (i + 1) ≤ F ⊥ ⊤ →
      ∀ B, 3 < height H B → L (c i) ≤ B → ¬ F (c i ⊓ c (i + 1)) B ≤ c i ⊓ c (i + 1))
    (hstart : ∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x)
    (htop : ∀ x, (∀ i, c i ≤ x) → (⊤ : α) ≤ x) :
    (⊤ : α) ≤ F (F ⊥ ⊤) ⊤ :=
  top_le_of_hubAtoms_le hn c L n hn0 hper hk hL hself hedge hne hat hcl hu0 hxh hstart htop (F ⊥ ⊤)
    (fun _ h => h)

/-- **HubAtomStage ⟹ C1 (world) on the branch `J_C = ⊤`.** Under HU_1, if every cycle carries the abstract-cycle
data of `uf_of_cycle` with `⨆ c_i = ⊤` and some `y ∈ R_2` lies above every hub edge atom (`m_i ≤ F ⊥ ⊤`), then there
is no cycle when `R_3` is tight. No UF hypothesis: `top_le_of_hubAtoms_le` supplies `⊤ ≤ F y ⊤` from HU_1. -/
theorem c1World_of_hubAtomStage {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hcyc : HU F H 2 1 → Cyc → ∃ (c : ℕ → α) (L : α → α) (n : ℕ), 0 < n ∧ (∀ i, c (i + n) = c i) ∧
      (∀ i, height H (c i) = 2) ∧ (∀ i, height H (L (c i)) = 3) ∧ (∀ i, c i ≤ L (c i)) ∧
      (∀ i, c (i + 1) ≤ L (c i)) ∧ (∀ i, L (c (i + 1)) ≠ L (c i)) ∧
      (∀ i, height H (c i ⊓ c (i + 1)) = 1) ∧
      (∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i)) ∧
      (∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x) ∧
      (∀ x, (∀ i, c i ≤ x) → (⊤ : α) ≤ x) ∧
      ∃ y ∈ Rk F 2, ∀ i, c i ⊓ c (i + 1) ≤ F ⊥ ⊤ → c i ⊓ c (i + 1) ≤ y)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_cycleGfpStage IH hn Cyc (fun hu hc => by
    obtain ⟨c, L, n, hn0, hper, hk, hL, hself, hedge, hne, hat, hcl, hstart, htop, y, hy2, hy⟩ := hcyc hu hc
    have hb0 : height H (⊥ : α) = 0 := height_bot_eq_zero
    have htopy : (⊤ : α) ≤ F y ⊤ :=
      top_le_of_hubAtoms_le hn c L n hn0 hper hk hL hself hedge hne hat hcl
        (fun i B hB _ => hu ⊥ (by omega) B bot_le hB)
        (fun i _ B hB hLB => hu _ (by rw [hat i]) B (inf_le_left.trans ((hself i).trans hLB)) hB)
        hstart htop y hy
    exact ⟨L (c 1), L (c 0), hL 1, hL 0, (hne 0).symm, y, hy2, le_top.trans (le_a htopy)⟩) hk1

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.top_le_of_hubAtoms_le
#print axioms Mordor.OrbitHeight.uf_of_cycle_hubXE
#print axioms Mordor.OrbitHeight.c1World_of_hubAtomStage
