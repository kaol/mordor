import Mordor.JointDom
import Mordor.HingeCover

/-!
# HubUF (§34.3z⁴³¹, from brief run 70): UF on the branch `J_C = ⊤`, the cover normal form of TopCore, and the hub-stage payoff

Setting of `jointAtom_sInf` (JointDom.lean): an abstract periodic cycle `c` of height-2 rows with height-3 lines
`L (c i)`, edge atoms `m_i = c i ⊓ c (i+1)` of height 1, lines closed for every row below `c i` (`hcl`; supplied in
the world by `landing_closed`), one edge atom join-prime against its predecessor (`hstart`).

* `cover_prop`: if every row is covered by its edge atom and a fixed `V` (`c (i+1) ≤ V ⊔ m_i`), then every row lies
  below `V` (propagation from `hstart`; the argument inside `jointAtom_sInf`, isolated).
* `cover_of_hub_miss`: HU_0 on the columns above `L (c i)` and an edge atom `m_i ≰ F ⊥ ⊤` give
  `c (i+1) ≤ m_i ⊔ F ⊥ ⊤` (`hub_meet` and heights).
* `uf_of_cycle` (**UF**, §34.3z⁴³⁰'s rung, proved): on `⨆ c_i = ⊤`, HU_0 above the lines and HT at the edge atoms above
  the lines give `⊤ ≤ F (F ⊥ ⊤) ⊤`.
* `topCore_iff_cover` (**HEC normal form**): on `⨆ c_i = ⊤`, for any `y`: `⊤ ≤ F y ⊤` iff every row is covered by its
  edge atom and `F y ⊤`; under HU_0 the cover is automatic at the edge atoms outside the hub `F ⊥ ⊤`.
* `c1World_of_hubStage`: if under HU_1 every cycle has two distinct height-3 points and UF holds and the hub `F ⊥ ⊤`
  lies in `R_2`, there is no cycle when `R_3` is tight (HubStage⊤ ⟹ C1 (world) on the branch).
* `uf_of_cycle_hu`: UF from HU_1 (world form of `uf_of_cycle`).
* `phi_top_of_xe`, `top_le_of_atoms_le`: edge-atom HT alone gives `⊤ ≤ ⨆ F m_i ⊤`, so every upper bound of the edge
  atoms (e.g. `s_C`) lies in `U`.
* `hub_mem_two_of_pin`, `botImage_hub_mem_one`, `c1World_of_pinSplit`: the pin case `F d u ≤ d` (`d = F ⊥ u` flat)
  puts `u` in `R_2` by the B-route; the split at `(d, u)` ⟹ C1 (world) given TopCore in the unpinned case.
* `c1World_of_hubOrCore`: UF ∧ (TopCore ∨ `b F u ∈ R_1`) ⟹ C1 (world) on the branch (payoff of brief431's lead).
* `c1World_of_uStage2top` (§34.3z⁴³¹ worker): UStage2⊤ end to end. From the abstract-cycle data of an HU_1 cycle with
  `⨆ c_i = ⊤` and `F ⊥ ⊤ ∈ R_2`, no cycle when `R_3` is tight; UF is discharged by `uf_of_cycle_hu`.
-/

namespace Mordor.OrbitHeight

open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **Cover propagation.** Rows covered by their edge atom and a fixed `V` all lie below `V`. -/
theorem cover_prop (c : ℕ → α) (n : ℕ) (hn0 : 0 < n) (hper : ∀ i, c (i + n) = c i) (V : α)
    (hstart : ∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x)
    (hcap : ∀ i, c (i + 1) ≤ V ⊔ (c i ⊓ c (i + 1))) : ∀ j, c j ≤ V := by
  have hprop : ∀ i, c i ⊓ c (i + 1) ≤ V → c (i + 1) ≤ V := fun i hi => (hcap i).trans (sup_le le_rfl hi)
  obtain ⟨i₀, hi₀⟩ := hstart
  have hP1 : c (i₀ + 1) ⊓ c (i₀ + 2) ≤ V := hi₀ _ (inf_le_left.trans (hcap i₀))
  have hall : ∀ d, c (i₀ + 2 + d) ≤ V ∧ c (i₀ + 2 + d) ⊓ c (i₀ + 2 + d + 1) ≤ V := by
    intro d
    induction d with
    | zero =>
      have h0 : c (i₀ + 2) ≤ V := hprop (i₀ + 1) hP1
      exact ⟨by simpa using h0, by simpa using inf_le_left.trans h0⟩
    | succ d ih =>
      have h1 : c (i₀ + 2 + d + 1) ≤ V := hprop (i₀ + 2 + d) ih.2
      have e : i₀ + 2 + (d + 1) = i₀ + 2 + d + 1 := by ring
      rw [e]
      exact ⟨h1, inf_le_left.trans h1⟩
  intro j
  rw [← per_mul' hper j (i₀ + 2)]
  have hge : i₀ + 2 ≤ j + n * (i₀ + 2) := by
    have := Nat.le_mul_of_pos_left (i₀ + 2) hn0; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
  rw [hd]; exact (hall d).1

/-- **Cover at an edge atom outside the hub.** HU_0 on the columns above the line `L (c i)` and `m_i ≰ F ⊥ ⊤` give
`c (i+1) ≤ m_i ⊔ F ⊥ ⊤`. -/
theorem cover_of_hub_miss {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu0 : ∀ i B, 3 < height H B → L (c i) ≤ B → ¬ F ⊥ B ≤ ⊥)
    (i : ℕ) (hmiss : ¬ c i ⊓ c (i + 1) ≤ F ⊥ ⊤) : c (i + 1) ≤ (c i ⊓ c (i + 1)) ⊔ F ⊥ ⊤ := by
  set m := c i ⊓ c (i + 1) with hm
  set w := c (i + 1) ⊓ F ⊥ (⊤ : α) with hw
  have hnle : ¬ L (c (i + 1)) ≤ L (c i) := fun h =>
    hne i (eq_of_le_of_height_ge hn h (by rw [hL, hL]))
  have hw0 : w ≠ ⊥ := hub_meet (k := 2) hn (L₀ := L (c i)) (L₁ := L (c (i + 1))) (e := c (i + 1))
    (fun B hB hLB => hu0 i B hB hLB) (hcl i ⊥ bot_le) (hcl (i + 1) ⊥ bot_le) (hL i) (le_of_eq (hL (i + 1)))
    (hk (i + 1)) (hedge i) (hself (i + 1)) hnle
  have hwh : 1 ≤ height H w := by
    by_contra h0
    exact hw0 (eq_bot_of_height_zero hn (by omega))
  have hwm : ¬ w ≤ m := by
    intro hle
    have e : w = m := eq_of_le_of_height_ge hn hle (by rw [hat i]; exact hwh)
    exact hmiss (e ▸ inf_le_right)
  have hlt : m < m ⊔ w := lt_of_le_of_ne le_sup_left (fun h => hwm (h ▸ le_sup_right))
  have h2 := height_strictMono hn hlt
  rw [hat i] at h2
  have hle : m ⊔ w ≤ c (i + 1) := sup_le inf_le_right inf_le_left
  have e : m ⊔ w = c (i + 1) := eq_of_le_of_height_ge hn hle (by rw [hk]; omega)
  rw [← e]
  exact sup_le_sup_left inf_le_right m

/-- **UF** (§34.3z⁴³⁰'s rung; proved). On a cycle with `⨆ c_i = ⊤`, HU_0 and HT at the edge atoms on the columns
above the lines give `⊤ ≤ F u ⊤` for the hub `u = F ⊥ ⊤`. At an edge atom `m_i ≤ u` the hinge at `T = ⊤`
(`hingeK_U`) gives `c (i+1) ≤ F m_i ⊤ ⊔ m_i ≤ F u ⊤ ⊔ m_i`; at `m_i ≰ u`, `cover_of_hub_miss` gives
`c (i+1) ≤ m_i ⊔ u ≤ m_i ⊔ F u ⊤`; `cover_prop` closes. -/
theorem uf_of_cycle {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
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
    (⊤ : α) ≤ F (F ⊥ ⊤) ⊤ := by
  set u := F ⊥ (⊤ : α) with hu
  set V := F u (⊤ : α) with hV
  have huV : u ≤ V := F.mono bot_le ⊤
  have hcap : ∀ i, c (i + 1) ≤ V ⊔ (c i ⊓ c (i + 1)) := by
    intro i
    set m := c i ⊓ c (i + 1) with hm
    by_cases hmu : m ≤ u
    · have hnle : ¬ L (c (i + 1)) ≤ L (c i) := fun h =>
        hne i (eq_of_le_of_height_ge hn h (by rw [hL, hL]))
      have hmB : ∀ B, L (c i) ≤ B → m ≤ B := fun B hB => inf_le_left.trans ((hself i).trans hB)
      have h := hingeK_U (k := 2) hn (s := m) (L₀ := L (c i)) (L₁ := L (c (i + 1))) (b := c (i + 1))
        (by rw [hat i]) (fun B hB hLB _ => hxe i B hB hLB)
        (hcl i m inf_le_left) (hcl (i + 1) m inf_le_right) (hL i) (le_of_eq (hL (i + 1))) (hk (i + 1))
        inf_le_right (hedge i) (hself (i + 1)) hnle le_top le_top le_top
      exact h.trans (sup_le_sup_right (F.mono hmu ⊤) m)
    · have h := cover_of_hub_miss hn c L hk hL hself hedge hne hat hcl hu0 i hmu
      rw [sup_comm]
      exact h.trans (sup_le_sup_left huV m)
  exact htop V (cover_prop c n hn0 hper V hstart hcap)

/-- **HEC normal form of TopCore.** On `⨆ c_i = ⊤`, `⊤ ≤ F y ⊤` iff every row is covered by its edge atom and the
column `F y ⊤`. -/
theorem topCore_iff_cover (c : ℕ → α) (n : ℕ) (hn0 : 0 < n) (hper : ∀ i, c (i + n) = c i)
    (hstart : ∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x)
    (htop : ∀ x, (∀ i, c i ≤ x) → (⊤ : α) ≤ x) (y : α) :
    (⊤ : α) ≤ F y ⊤ ↔ ∀ i, c (i + 1) ≤ (c i ⊓ c (i + 1)) ⊔ F y ⊤ := by
  constructor
  · intro h i; exact le_top.trans (h.trans le_sup_right)
  · intro h
    exact htop _ (cover_prop c n hn0 hper (F y ⊤) hstart (fun i => (h i).trans (le_of_eq (sup_comm _ _))))

/-- **The cover is automatic outside the hub** (under HU_0): only the edge atoms `m_i ≤ F ⊥ ⊤` constrain the TopCore
witness, and there the cover needs `c (i+1) ≤ m_i ⊔ F y ⊤`. -/
theorem topCore_iff_cover_hub {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu0 : ∀ i B, 3 < height H B → L (c i) ≤ B → ¬ F ⊥ B ≤ ⊥)
    (hstart : ∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x)
    (htop : ∀ x, (∀ i, c i ≤ x) → (⊤ : α) ≤ x) (y : α) (hy : F ⊥ ⊤ ≤ F y ⊤) :
    (⊤ : α) ≤ F y ⊤ ↔ ∀ i, c i ⊓ c (i + 1) ≤ F ⊥ ⊤ → c (i + 1) ≤ (c i ⊓ c (i + 1)) ⊔ F y ⊤ := by
  rw [topCore_iff_cover c n hn0 hper hstart htop y]
  refine ⟨fun h i _ => h i, fun h i => ?_⟩
  by_cases hmu : c i ⊓ c (i + 1) ≤ F ⊥ ⊤
  · exact h i hmu
  · exact (cover_of_hub_miss hn c L hk hL hself hedge hne hat hcl hu0 i hmu).trans (sup_le_sup_left hy _)

/-- **HubStage⊤ ⟹ C1 (world) on the branch.** If under HU_1 every cycle has two distinct height-3 points, UF, and
the hub `F ⊥ ⊤` in `R_2`, there is no cycle when `R_3` is tight. -/
theorem c1World_of_hubStage {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hHS : HU F H 2 1 → Cyc → ∃ x y : α, height H x = 3 ∧ height H y = 3 ∧ y ≠ x ∧
      (⊤ : α) ≤ F (F ⊥ ⊤) ⊤ ∧ F ⊥ ⊤ ∈ Rk F 2)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_cycleGfpStage IH hn Cyc (fun hu hc => by
    obtain ⟨x, y, hx, hy, hne, huf, hmem⟩ := hHS hu hc
    exact ⟨x, y, hx, hy, hne, F ⊥ ⊤, hmem, le_top.trans (le_a huf)⟩) hk1

/-- **UF in the world form.** Under HU_1 (which gives HU_0 and edge-atom HT on every column of height ≥ 4), the
hypotheses of `jointAtom_sInf` and `⨆ c_i = ⊤` give UF. -/
theorem uf_of_cycle_hu {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu : HU F H 2 1)
    (hstart : ∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x)
    (htop : ∀ x, (∀ i, c i ≤ x) → (⊤ : α) ≤ x) :
    (⊤ : α) ≤ F (F ⊥ ⊤) ⊤ := by
  have hb0 : height H (⊥ : α) = 0 := height_bot_eq_zero
  refine uf_of_cycle hn c L n hn0 hper hk hL hself hedge hne hat hcl
    (fun i B hB _ => hu ⊥ (by omega) B bot_le hB)
    (fun i B hB hLB => hu _ (by rw [hat i]) B (inf_le_left.trans ((hself i).trans hLB)) hB) hstart htop

/-- **Φ(⊤) = ⊤ under edge-atom HT alone** (no HU_0). On `⨆ c_i = ⊤`, HT at every edge atom on the columns above the
lines gives `⊤ ≤ ⨆ i, F m_i ⊤`: the hinge at `T = ⊤` covers `c (i+1)` by `F m_i ⊤ ⊔ m_i`, and `cover_prop` closes. -/
theorem phi_top_of_xe {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hxe : ∀ i B, 3 < height H B → L (c i) ≤ B → ¬ F (c i ⊓ c (i + 1)) B ≤ c i ⊓ c (i + 1))
    (hstart : ∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x)
    (htop : ∀ x, (∀ i, c i ≤ x) → (⊤ : α) ≤ x) :
    (⊤ : α) ≤ ⨆ i, F (c i ⊓ c (i + 1)) ⊤ := by
  set Φ := ⨆ i, F (c i ⊓ c (i + 1)) (⊤ : α) with hΦ
  have hcap : ∀ i, c (i + 1) ≤ Φ ⊔ (c i ⊓ c (i + 1)) := by
    intro i
    have hnle : ¬ L (c (i + 1)) ≤ L (c i) := fun h =>
      hne i (eq_of_le_of_height_ge hn h (by rw [hL, hL]))
    have h := hingeK_U (k := 2) hn (s := c i ⊓ c (i + 1)) (L₀ := L (c i)) (L₁ := L (c (i + 1))) (b := c (i + 1))
      (by rw [hat i]) (fun B hB hLB _ => hxe i B hB hLB)
      (hcl i _ inf_le_left) (hcl (i + 1) _ inf_le_right) (hL i) (le_of_eq (hL (i + 1))) (hk (i + 1))
      inf_le_right (hedge i) (hself (i + 1)) hnle le_top le_top le_top
    exact h.trans (sup_le_sup_right (le_iSup (fun i => F (c i ⊓ c (i + 1)) (⊤ : α)) i) _)
  exact htop Φ (cover_prop c n hn0 hper Φ hstart hcap)

/-- **Every upper bound of the edge atoms lies in `U`** under edge-atom HT alone (so the edge-atom join `s_C` does;
AtomJoinStage, `s_C ∈ R_2`, is refuted, so `s_C` is not a stage-2 certificate). -/
theorem top_le_of_atoms_le {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hxe : ∀ i B, 3 < height H B → L (c i) ≤ B → ¬ F (c i ⊓ c (i + 1)) B ≤ c i ⊓ c (i + 1))
    (hstart : ∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x)
    (htop : ∀ x, (∀ i, c i ≤ x) → (⊤ : α) ≤ x) (s : α) (hs : ∀ i, c i ⊓ c (i + 1) ≤ s) :
    (⊤ : α) ≤ F s ⊤ :=
  (phi_top_of_xe hn c L n hn0 hper hk hL hself hedge hne hat hcl hxe hstart htop).trans
    (iSup_le fun i => F.mono (hs i) ⊤)

/-- **The pin case of the hub** (case A of the split at `(d, u)`, `u = F ⊥ ⊤`, `d = F ⊥ u`). If `d` is flat and
`F d u ≤ d`, the hub is in `R_2` by the B-route (`b F u ≤ d`); `d` may be any flat point. -/
theorem hub_mem_two_of_pin {d : α} (hd1 : d ∈ Rk F 1) (hpin : F d (F ⊥ ⊤) ≤ d) :
    F ⊥ (⊤ : α) ∈ Rk F 2 := by
  have hb : b F (F ⊥ ⊤) ≤ d := b_le hpin
  exact mem_succ_of_le_b (k := 1) le_rfl (Rk_down 1 hb hd1)

/-- `d = F ⊥ (F ⊥ ⊤)` is flat when it is `⊥` or an atom (`h d ≤ 1`). -/
theorem botImage_hub_mem_one {H : ℕ} (hn : NoChain α (H + 1)) (hd1 : height H (F ⊥ (F ⊥ (⊤ : α))) ≤ 1) :
    F ⊥ (F ⊥ (⊤ : α)) ∈ Rk F 1 := by
  set d := F ⊥ (F ⊥ (⊤ : α)) with hdd
  have hle : F ⊥ d ≤ d := (F ⊥).mono ((F ⊥).mono le_top)
  by_cases hfix : F ⊥ d = d
  · have : d ≤ a F ⊥ := le_a (le_of_eq hfix.symm)
    exact mem_succ_of_a (k := 0) (show (⊥ : α) ∈ Rk F 0 from by simp [Rk]) this
  · have hlt : F ⊥ d < d := lt_of_le_of_ne hle hfix
    have h1 := height_strictMono hn hlt
    have h0 : F ⊥ d = ⊥ := eq_bot_of_height_zero hn (by omega)
    exact flat_bot_mem_one (le_of_eq h0)

/-- **Case split at the pin `(d, u)` ⟹ C1 (world) on the branch.** Under HU_1: if `h d ≤ 1`, UF holds (proved:
`uf_of_cycle_hu`), and TopCore holds whenever `F d u ≰ d` (the open half, TopCore_XD), then no cycle when `R_3` is tight. -/
theorem c1World_of_pinSplit {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hS : HU F H 2 1 → Cyc → ∃ x y : α, height H x = 3 ∧ height H y = 3 ∧ y ≠ x ∧
      (⊤ : α) ≤ F (F ⊥ ⊤) ⊤ ∧ height H (F ⊥ (F ⊥ (⊤ : α))) ≤ 1 ∧
      (¬ F (F ⊥ (F ⊥ ⊤)) (F ⊥ ⊤) ≤ F ⊥ (F ⊥ ⊤) → ∃ z ∈ Rk F 1, (⊤ : α) ≤ F (a F z) ⊤))
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_cycleGfpStage IH hn Cyc (fun hu hc => by
    obtain ⟨x, y, hx, hy, hne, huf, hd, htc⟩ := hS hu hc
    refine ⟨x, y, hx, hy, hne, ?_⟩
    by_cases hpin : F (F ⊥ (F ⊥ ⊤)) (F ⊥ ⊤) ≤ F ⊥ (F ⊥ (⊤ : α))
    · exact ⟨F ⊥ ⊤, hub_mem_two_of_pin (botImage_hub_mem_one hn hd) hpin, le_top.trans (le_a huf)⟩
    · obtain ⟨z, hz, htop⟩ := htc hpin
      exact ⟨a F z, mem_succ_of_a hz le_rfl, le_top.trans (le_a htop)⟩) hk1

/-- **HubOrCore ⟹ C1 (world) on the branch.** Under HU_1: if every cycle has two distinct height-3 points, UF holds
(proved: `uf_of_cycle_hu`), and either TopCore holds or the hub's column lfp `b F u` is flat (`u = F ⊥ ⊤`), then no
cycle when `R_3` is tight. (The B-branch: `u ∈ R_2` by `mem_succ_of_le_b`, and `⊤ ≤ a F u` by UF.) -/
theorem c1World_of_hubOrCore {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hS : HU F H 2 1 → Cyc → ∃ x y : α, height H x = 3 ∧ height H y = 3 ∧ y ≠ x ∧
      (⊤ : α) ≤ F (F ⊥ ⊤) ⊤ ∧ ((∃ z ∈ Rk F 1, (⊤ : α) ≤ F (a F z) ⊤) ∨ b F (F ⊥ (⊤ : α)) ∈ Rk F 1))
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_cycleGfpStage IH hn Cyc (fun hu hc => by
    obtain ⟨x, y, hx, hy, hne, huf, hor⟩ := hS hu hc
    refine ⟨x, y, hx, hy, hne, ?_⟩
    rcases hor with ⟨z, hz, htop⟩ | hb
    · exact ⟨a F z, mem_succ_of_a hz le_rfl, le_top.trans (le_a htop)⟩
    · exact ⟨F ⊥ ⊤, mem_succ_of_le_b (k := 1) le_rfl hb, le_top.trans (le_a huf)⟩) hk1

/-- **UStage2⊤ ⟹ C1 (world), end to end** (§34.3z⁴³¹ worker). Under HU_1, if every cycle carries the abstract-cycle
data of `jointAtom_sInf` with `⨆ c_i = ⊤` and its hub `F ⊥ ⊤` lies in `R_2`, there is no cycle when `R_3` is tight.
UF is not assumed: `uf_of_cycle_hu` supplies it; the two distinct lines are `L (c 0)` and `L (c 1)`. -/
theorem c1World_of_uStage2top {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hcyc : HU F H 2 1 → Cyc → ∃ (c : ℕ → α) (L : α → α) (n : ℕ), 0 < n ∧ (∀ i, c (i + n) = c i) ∧
      (∀ i, height H (c i) = 2) ∧ (∀ i, height H (L (c i)) = 3) ∧ (∀ i, c i ≤ L (c i)) ∧
      (∀ i, c (i + 1) ≤ L (c i)) ∧ (∀ i, L (c (i + 1)) ≠ L (c i)) ∧
      (∀ i, height H (c i ⊓ c (i + 1)) = 1) ∧
      (∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i)) ∧
      (∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x) ∧
      (∀ x, (∀ i, c i ≤ x) → (⊤ : α) ≤ x) ∧ F ⊥ ⊤ ∈ Rk F 2)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc :=
  c1World_of_hubStage IH hn Cyc (fun hu hc => by
    obtain ⟨c, L, n, hn0, hper, hk, hL, hself, hedge, hne, hat, hcl, hstart, htop, hmem⟩ := hcyc hu hc
    exact ⟨L (c 1), L (c 0), hL 1, hL 0, (hne 0).symm,
      uf_of_cycle_hu hn c L n hn0 hper hk hL hself hedge hne hat hcl hu hstart htop, hmem⟩) hk1

end Mordor.OrbitHeight
