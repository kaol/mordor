import Mordor

/-!
# GapOne423 (brief run 67, outside briefer): the gap-one gfp lemma

For a periodic directed cycle `c 0 → c 1 → …` of height-2 rows with height-3 lines `L (c i)` (the setting of
`CycleAtom.lean`), edge atoms `m i = c i ⊓ c (i+1)`.  A row value `y` has **gap ≤ 1** when no two cyclically
consecutive edge atoms both lie outside `y`.

* `gapOne_gfp`: under HU_1 (and the line-closure hypothesis), every `y` with `y ≤ F y y` and gap ≤ 1 has every line
  below `a F y`.  No join-prime start, no distributivity: the least `F y`-prefixed bound `T` of the lines and `y` is
  `F m`-prefixed at every atom `m ≤ y`, the hinge (`hingeK_U`) puts the next row below `F y T ⊔ m ≤ F y T`, and a row
  whose in-atom escapes `y` is the join of its two edge atoms, each below an earlier or later covered row.
* `cga_of_gapOne`: a flat `z ≤ a F z` whose gfp has gap ≤ 1 gives `s = a F z ∈ R_2` with all lines below `a F s`
  (so GapOneGfp(2) ⟹ CycleGfpARoute(2) ⟹ CycleGfpStage(2) ⟹ C1 (world) by `c1World_of_cycleGfpStage`).
* `c1World_of_gapOneGfp`: the assembled payoff in the abstract-cycle form of `c1World_of_cycleGfpStage`.
* `hingeCover_gfp`: the general form: `y ≤ F y y` and `J_C ≤ y ⊔ ⨆ {c (i+1) | c i ⊓ c (i+1) ≤ y}` give every line below
  `a F y`; `hcov_of_gapOne` (gap ≤ 1 ⟹ cover) and `cga_of_hingeCover` (HingeCoverGfp ⟹ CycleGfpARoute).
* `cgs_of_hingeCoverStage`, `c1World_of_hingeCoverStage`: HingeCoverStage(2) (some `y ∈ R_2`, `y ≤ F y y`, with the
  hinge cover) ⟹ CycleGfpStage(2) ⟹ C1 (world).
* `hingeCoverX_gfp` (lead): the cycle-free form, over any family of row pairs `b0 e → b1 e` with atom below `y` and
  lines below `Jt ⊔ y`; `cgs_of_hingeCoverX`: HingeCoverX at a `y ∈ R_2` gives CycleGfpStage.
* `jointAtom_gfp`: the joint edge-atom row `Φ T = ⨆ i, F (m i) T` has a fixed point above every line (programme C).
-/

namespace Mordor.OrbitHeight

open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- Two different atoms below a height-2 point join to it (one of them outside `y`, the other inside). -/
theorem sup_eq_of_atoms_out_in {H : ℕ} (hn : NoChain α (H + 1)) {p q x y : α}
    (hp : height H p = 1) (hq : height H q = 1) (hx : height H x = 2)
    (hpx : p ≤ x) (hqx : q ≤ x) (hpy : ¬ p ≤ y) (hqy : q ≤ y) : p ⊔ q = x := by
  have hlt : p < p ⊔ q := by
    refine lt_of_le_of_ne le_sup_left (fun h => hpy ?_)
    have hqp : q ≤ p := le_sup_right.trans h.symm.le
    have e : q = p := eq_of_le_of_height_ge hn hqp (by rw [hp, hq])
    exact e ▸ hqy
  have h1 := height_strictMono hn hlt
  exact eq_of_le_of_height_ge hn (sup_le hpx hqx) (by rw [hx]; omega)

/-- **The gap-one gfp lemma.** -/
theorem gapOne_gfp {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu : HU F H 2 1)
    {y : α} (hdiag : y ≤ F y y)
    (hgap : ∀ i, c i ⊓ c (i + 1) ≤ y ∨ c (i + 1) ⊓ c (i + 2) ≤ y) :
    ∀ i, L (c i) ≤ a F y := by
  classical
  let P : Set α := {T | (∀ i, L (c i) ≤ T) ∧ y ≤ T ∧ F y T ≤ T}
  have hTP : ∀ E ∈ P, sInf P ≤ E := fun E hE => sInf_le hE
  have hLT : ∀ i, L (c i) ≤ sInf P := fun i => le_sInf fun E hE => hE.1 i
  have hyT : y ≤ sInf P := le_sInf fun E hE => hE.2.1
  have hφT : F y (sInf P) ≤ sInf P := le_sInf fun E hE => ((F y).mono (hTP E hE)).trans hE.2.2
  set T := sInf P with hTdef
  have hyG : y ≤ F y T := hdiag.trans ((F y).mono hyT)
  -- the hinge at an edge whose atom lies below `y`
  have hrow1 : ∀ i, c i ⊓ c (i + 1) ≤ y → c (i + 1) ≤ F y T := by
    intro i hmy
    set m := c i ⊓ c (i + 1) with hm
    have hmB : ∀ B, L (c i) ≤ B → m ≤ B := fun B hB => inf_le_left.trans ((hself i).trans hB)
    have hnle : ¬ L (c (i + 1)) ≤ L (c i) := fun h =>
      hne i (eq_of_le_of_height_ge hn h (by rw [hL, hL]))
    have hmT : F m T ≤ F y T := (F.mono hmy) T
    have h := hingeK_U (k := 2) hn (s := m) (L₀ := L (c i)) (L₁ := L (c (i + 1))) (b := c (i + 1))
      (by rw [hat i])
      (fun B hB hLB _ => hu m (by rw [hat i]) B (hmB B hLB) hB)
      (hcl i m inf_le_left) (hcl (i + 1) m inf_le_right) (hL i) (le_of_eq (hL (i + 1))) (hk (i + 1))
      inf_le_right (hedge i) (hself (i + 1)) hnle (hLT i) (hLT (i + 1)) (hmT.trans hφT)
    exact h.trans (sup_le hmT (hmy.trans hyG))
  -- every row from index 2 on lies below `F y T`
  have hrow2 : ∀ i, c (i + 2) ≤ F y T := by
    intro i
    by_cases h1 : c (i + 1) ⊓ c (i + 2) ≤ y
    · exact hrow1 (i + 1) h1
    · have h0 : c i ⊓ c (i + 1) ≤ y := (hgap i).resolve_right h1
      have h2 : c (i + 2) ⊓ c (i + 2 + 1) ≤ y := (hgap (i + 1)).resolve_left h1
      have hA : c (i + 1) ⊓ c (i + 2) ≤ F y T := inf_le_left.trans (hrow1 i h0)
      have hB : c (i + 2) ⊓ c (i + 2 + 1) ≤ F y T := inf_le_right.trans (hrow1 (i + 2) h2)
      have e := sup_eq_of_atoms_out_in hn (hat (i + 1)) (hat (i + 2)) (hk (i + 2)) inf_le_right inf_le_left h1 h2
      rw [← e]; exact sup_le hA hB
  have hrow : ∀ j, c j ≤ F y T := by
    intro j
    rw [← per_mul' hper j 2]
    have hge : 2 ≤ j + n * 2 := by have := Nat.le_mul_of_pos_left 2 hn0; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
    rw [hd, add_comm]; exact hrow2 d
  have hline : ∀ j, L (c j) ≤ F y T := fun j => by
    rw [line_eq_succ_sup hn hk hL hself hedge hne j]; exact sup_le (hrow j) (hrow (j + 1))
  have hG : F y T ∈ P := ⟨hline, hyG, (F y).mono hφT⟩
  have hTT : T ≤ F y T := hTP _ hG
  exact fun i => (hLT i).trans (le_a hTT)

/-- The gfp of a row `z ≤ a F z` is diagonal post-fixed. -/
theorem a_le_diag_of_le_a {z : α} (hza : z ≤ a F z) : a F z ≤ F (a F z) (a F z) :=
  (row_a z).symm.le.trans ((F.mono hza) _)

/-- **GapOneGfp ⟹ CycleGfpARoute (hence CycleGfpStage).** A flat `z` (any `z ∈ R_1`) with `z ≤ a F z` whose gfp has
gap ≤ 1 gives `s = a F z ∈ R_2` with every line below `a F s`. -/
theorem cga_of_gapOne {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu : HU F H 2 1) {z : α} (hz : z ∈ Rk F 1) (hza : z ≤ a F z)
    (hgap : ∀ i, c i ⊓ c (i + 1) ≤ a F z ∨ c (i + 1) ⊓ c (i + 2) ≤ a F z) :
    a F z ∈ Rk F 2 ∧ ∀ i, L (c i) ≤ a F (a F z) :=
  ⟨mem_succ_of_a hz le_rfl,
    gapOne_gfp hn c L n hn0 hper hk hL hself hedge hne hat hcl hu (a_le_diag_of_le_a hza) hgap⟩

/-- **GapOneGfp(2) ⟹ C1 (world)**, in the abstract-cycle form of `c1World_of_cycleGfpStage`: if under `HU_1` every
cycle yields a cycle datum with a flat `z ≤ a F z` of gap ≤ 1, there is no cycle when `R_3` is tight. -/
theorem c1World_of_gapOneGfp {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hGO : HU F H 2 1 → Cyc → ∃ (c : ℕ → α) (L : α → α) (n : ℕ), 0 < n ∧ (∀ i, c (i + n) = c i) ∧
      (∀ i, height H (c i) = 2) ∧ (∀ i, height H (L (c i)) = 3) ∧
      (∀ i, c i ≤ L (c i)) ∧ (∀ i, c (i + 1) ≤ L (c i)) ∧ (∀ i, L (c (i + 1)) ≠ L (c i)) ∧
      (∀ i, height H (c i ⊓ c (i + 1)) = 1) ∧
      (∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i)) ∧
      ∃ z ∈ Rk F 1, z ≤ a F z ∧ ∀ i, c i ⊓ c (i + 1) ≤ a F z ∨ c (i + 1) ⊓ c (i + 2) ≤ a F z)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc := by
  refine c1World_of_cycleGfpStage IH hn Cyc ?_ hk1
  intro hu hc
  obtain ⟨c, L, n, hn0, hper, hk, hL, hself, hedge, hne, hat, hcl, z, hz, hza, hgap⟩ := hGO hu hc
  obtain ⟨hs2, hall⟩ := cga_of_gapOne hn c L n hn0 hper hk hL hself hedge hne hat hcl hu hz hza hgap
  exact ⟨L (c 0), L (c 1), hL 0, hL 1, hne 0, a F z, hs2, sup_le (hall 0) (hall 1)⟩



/-- **The hinge-cover gfp lemma** (generalizes `gapOne_gfp`).  If `y ≤ F y y` and every upper bound of `y` and of the
rows `c (i+1)` whose in-atom `c i ⊓ c (i+1)` lies below `y` is above every line (i.e.
`J_C ≤ y ⊔ ⨆ {c (i+1) | c i ⊓ c (i+1) ≤ y}`), then every line is below `a F y`.  No height argument on the rows. -/
theorem hingeCover_gfp {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu : HU F H 2 1)
    {y : α} (hdiag : y ≤ F y y)
    (hcov : ∀ x, y ≤ x → (∀ i, c i ⊓ c (i + 1) ≤ y → c (i + 1) ≤ x) → ∀ i, L (c i) ≤ x) :
    ∀ i, L (c i) ≤ a F y := by
  classical
  let P : Set α := {T | (∀ i, L (c i) ≤ T) ∧ y ≤ T ∧ F y T ≤ T}
  have hTP : ∀ E ∈ P, sInf P ≤ E := fun E hE => sInf_le hE
  have hLT : ∀ i, L (c i) ≤ sInf P := fun i => le_sInf fun E hE => hE.1 i
  have hyT : y ≤ sInf P := le_sInf fun E hE => hE.2.1
  have hφT : F y (sInf P) ≤ sInf P := le_sInf fun E hE => ((F y).mono (hTP E hE)).trans hE.2.2
  set T := sInf P with hTdef
  have hyG : y ≤ F y T := hdiag.trans ((F y).mono hyT)
  have hrow1 : ∀ i, c i ⊓ c (i + 1) ≤ y → c (i + 1) ≤ F y T := by
    intro i hmy
    set m := c i ⊓ c (i + 1) with hm
    have hmB : ∀ B, L (c i) ≤ B → m ≤ B := fun B hB => inf_le_left.trans ((hself i).trans hB)
    have hnle : ¬ L (c (i + 1)) ≤ L (c i) := fun h =>
      hne i (eq_of_le_of_height_ge hn h (by rw [hL, hL]))
    have hmT : F m T ≤ F y T := (F.mono hmy) T
    have h := hingeK_U (k := 2) hn (s := m) (L₀ := L (c i)) (L₁ := L (c (i + 1))) (b := c (i + 1))
      (by rw [hat i])
      (fun B hB hLB _ => hu m (by rw [hat i]) B (hmB B hLB) hB)
      (hcl i m inf_le_left) (hcl (i + 1) m inf_le_right) (hL i) (le_of_eq (hL (i + 1))) (hk (i + 1))
      inf_le_right (hedge i) (hself (i + 1)) hnle (hLT i) (hLT (i + 1)) (hmT.trans hφT)
    exact h.trans (sup_le hmT (hmy.trans hyG))
  have hline := hcov (F y T) hyG hrow1
  have hG : F y T ∈ P := ⟨hline, hyG, (F y).mono hφT⟩
  have hTT : T ≤ F y T := hTP _ hG
  exact fun i => (hLT i).trans (le_a hTT)

/-- Gap ≤ 1 implies the hinge cover (placement GapOneGfp ⟹ HingeCoverGfp, by the two-atom height argument). -/
theorem hcov_of_gapOne {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1) {y : α}
    (hgap : ∀ i, c i ⊓ c (i + 1) ≤ y ∨ c (i + 1) ⊓ c (i + 2) ≤ y) :
    ∀ x, y ≤ x → (∀ i, c i ⊓ c (i + 1) ≤ y → c (i + 1) ≤ x) → ∀ i, L (c i) ≤ x := by
  intro x _ hrow1
  have hrow2 : ∀ i, c (i + 2) ≤ x := by
    intro i
    by_cases h1 : c (i + 1) ⊓ c (i + 2) ≤ y
    · exact hrow1 (i + 1) h1
    · have h0 : c i ⊓ c (i + 1) ≤ y := (hgap i).resolve_right h1
      have h2 : c (i + 2) ⊓ c (i + 2 + 1) ≤ y := (hgap (i + 1)).resolve_left h1
      have hA : c (i + 1) ⊓ c (i + 2) ≤ x :=
        inf_le_left.trans (hrow1 i h0)
      have hB : c (i + 2) ⊓ c (i + 2 + 1) ≤ x := inf_le_right.trans (hrow1 (i + 2) h2)
      have e := sup_eq_of_atoms_out_in hn (hat (i + 1)) (hat (i + 2)) (hk (i + 2)) inf_le_right inf_le_left h1 h2
      rw [← e]; exact sup_le hA hB
  have hrow : ∀ j, c j ≤ x := by
    intro j
    rw [← per_mul' hper j 2]
    have hge : 2 ≤ j + n * 2 := by have := Nat.le_mul_of_pos_left 2 hn0; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
    rw [hd, add_comm]; exact hrow2 d
  intro j
  rw [line_eq_succ_sup hn hk hL hself hedge hne j]; exact sup_le (hrow j) (hrow (j + 1))

/-- **HingeCoverGfp ⟹ CycleGfpARoute (hence CycleGfpStage).** -/
theorem cga_of_hingeCover {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu : HU F H 2 1) {z : α} (hz : z ∈ Rk F 1) (hza : z ≤ a F z)
    (hcov : ∀ x, a F z ≤ x → (∀ i, c i ⊓ c (i + 1) ≤ a F z → c (i + 1) ≤ x) → ∀ i, L (c i) ≤ x) :
    a F z ∈ Rk F 2 ∧ ∀ i, L (c i) ≤ a F (a F z) :=
  ⟨mem_succ_of_a hz le_rfl,
    hingeCover_gfp hn c L hk hL hself hedge hne hat hcl hu (a_le_diag_of_le_a hza) hcov⟩


/-- **HingeCoverStage ⟹ CycleGfpStage.** A `y ∈ R_2` with `y ≤ F y y` and the hinge cover has every line below `a F y`. -/
theorem cgs_of_hingeCoverStage {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu : HU F H 2 1) {y : α} (hy : y ∈ Rk F 2) (hdiag : y ≤ F y y)
    (hcov : ∀ x, y ≤ x → (∀ i, c i ⊓ c (i + 1) ≤ y → c (i + 1) ≤ x) → ∀ i, L (c i) ≤ x) :
    ∃ y ∈ Rk F 2, ∀ i, L (c i) ≤ a F y :=
  ⟨y, hy, hingeCover_gfp hn c L hk hL hself hedge hne hat hcl hu hdiag hcov⟩

/-- **HingeCoverStage(2) ⟹ C1 (world)**, in the abstract-cycle form of `c1World_of_cycleGfpStage`. -/
theorem c1World_of_hingeCoverStage {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hHC : HU F H 2 1 → Cyc → ∃ (c : ℕ → α) (L : α → α),
      (∀ i, height H (c i) = 2) ∧ (∀ i, height H (L (c i)) = 3) ∧
      (∀ i, c i ≤ L (c i)) ∧ (∀ i, c (i + 1) ≤ L (c i)) ∧ (∀ i, L (c (i + 1)) ≠ L (c i)) ∧
      (∀ i, height H (c i ⊓ c (i + 1)) = 1) ∧
      (∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i)) ∧
      ∃ y ∈ Rk F 2, y ≤ F y y ∧
        ∀ x, y ≤ x → (∀ i, c i ⊓ c (i + 1) ≤ y → c (i + 1) ≤ x) → ∀ i, L (c i) ≤ x)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc := by
  refine c1World_of_cycleGfpStage IH hn Cyc ?_ hk1
  intro hu hc
  obtain ⟨c, L, hk, hL, hself, hedge, hne, hat, hcl, y, hy, hdiag, hcov⟩ := hHC hu hc
  have hall := hingeCover_gfp hn c L hk hL hself hedge hne hat hcl hu hdiag hcov
  exact ⟨L (c 0), L (c 1), hL 0, hL 1, hne 0, y, hy, sup_le (hall 0) (hall 1)⟩


/-- **Hinge-cover lemma, cycle-free form** (lead of brief run 67).  Let `y` be a row value with `y ≤ F y (Jt ⊔ y)`, and let
`b0 e → b1 e` (`e : ι`) be any family of row pairs with an atom `s e = b0 e ⊓ b1 e ≤ y`, lines `L0 e ≥ b1 e` (height 3) and
`L1 e ≥ b1 e` (height ≤ 3), `¬ L1 e ≤ L0 e`, both closed for `F (s e)`, and both below `Jt ⊔ y`.  If every upper bound of
`y` and of all the `b1 e` is above `Jt`, then `Jt ≤ a F y`.  (No cycle, no join-prime start, no distributivity; with
`Jt = J_C` and the cycle's own edges this is `hingeCover_gfp`.) -/
theorem hingeCoverX_gfp {H : ℕ} (hn : NoChain α (H + 1)) {ι : Sort*} (b0 b1 L0 L1 : ι → α) (Jt y : α)
    (hu : HU F H 2 1)
    (hs : ∀ e, height H (b0 e ⊓ b1 e) = 1) (hsy : ∀ e, b0 e ⊓ b1 e ≤ y)
    (hL0 : ∀ e, height H (L0 e) = 3) (hL1 : ∀ e, height H (L1 e) ≤ 3) (hb : ∀ e, height H (b1 e) = 2)
    (hbL0 : ∀ e, b1 e ≤ L0 e) (hbL1 : ∀ e, b1 e ≤ L1 e) (hnle : ∀ e, ¬ L1 e ≤ L0 e)
    (hcl0 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L0 e → A ≤ L0 e)
    (hcl1 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L1 e → A ≤ L1 e)
    (hLJ : ∀ e, L0 e ⊔ L1 e ≤ Jt ⊔ y)
    (hpre : y ≤ F y (Jt ⊔ y))
    (hcov : ∀ x, y ≤ x → (∀ e, b1 e ≤ x) → Jt ≤ x) : Jt ≤ a F y := by
  classical
  let P : Set α := {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}
  have hTP : ∀ E ∈ P, sInf P ≤ E := fun E hE => sInf_le hE
  have hJT : Jt ⊔ y ≤ sInf P := le_sInf fun E hE => hE.1
  have hφT : F y (sInf P) ≤ sInf P := le_sInf fun E hE => ((F y).mono (hTP E hE)).trans hE.2
  set T := sInf P with hTdef
  have hyG : y ≤ F y T := hpre.trans ((F y).mono hJT)
  have hrow : ∀ e, b1 e ≤ F y T := by
    intro e
    set m := b0 e ⊓ b1 e with hm
    have hmb : m ≤ b1 e := inf_le_right
    have hmT : F m T ≤ F y T := (F.mono (hsy e)) T
    have hLT : L0 e ⊔ L1 e ≤ T := (hLJ e).trans hJT
    have h := hingeK_U (k := 2) hn (s := m) (L₀ := L0 e) (L₁ := L1 e) (b := b1 e)
      (by rw [hs e])
      (fun B hB hLB _ => hu m (by rw [hs e]) B (hmb.trans ((hbL0 e).trans hLB)) hB)
      (hcl0 e) (hcl1 e) (hL0 e) (hL1 e) (hb e)
      hmb (hbL0 e) (hbL1 e) (hnle e) (le_sup_left.trans hLT) (le_sup_right.trans hLT) (hmT.trans hφT)
    exact h.trans (sup_le hmT ((hsy e).trans hyG))
  have hJG : Jt ≤ F y T := hcov (F y T) hyG hrow
  have hG : F y T ∈ P := ⟨sup_le hJG hyG, (F y).mono hφT⟩
  have hTT : T ≤ F y T := hTP _ hG
  exact (le_sup_left.trans hJT).trans (le_a hTT)

/-- **HingeCoverStage-X ⟹ CycleGfpStage**: a `y ∈ R_2` carrying the cycle-free hinge cover of `J_C` (any row pairs, not
only the cycle's edges) has every line of the cycle below `a F y`. -/
theorem cgs_of_hingeCoverX {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) {ι : Sort*}
    (b0 b1 L0 L1 : ι → α) (Jt y : α) (hu : HU F H 2 1) (hy : y ∈ Rk F 2)
    (hJ : ∀ i, L (c i) ≤ Jt)
    (hs : ∀ e, height H (b0 e ⊓ b1 e) = 1) (hsy : ∀ e, b0 e ⊓ b1 e ≤ y)
    (hL0 : ∀ e, height H (L0 e) = 3) (hL1 : ∀ e, height H (L1 e) ≤ 3) (hb : ∀ e, height H (b1 e) = 2)
    (hbL0 : ∀ e, b1 e ≤ L0 e) (hbL1 : ∀ e, b1 e ≤ L1 e) (hnle : ∀ e, ¬ L1 e ≤ L0 e)
    (hcl0 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L0 e → A ≤ L0 e)
    (hcl1 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L1 e → A ≤ L1 e)
    (hLJ : ∀ e, L0 e ⊔ L1 e ≤ Jt ⊔ y) (hpre : y ≤ F y (Jt ⊔ y))
    (hcov : ∀ x, y ≤ x → (∀ e, b1 e ≤ x) → Jt ≤ x) :
    ∃ y ∈ Rk F 2, ∀ i, L (c i) ≤ a F y :=
  ⟨y, hy, fun i => (hJ i).trans
    (hingeCoverX_gfp hn b0 b1 L0 L1 Jt y hu hs hsy hL0 hL1 hb hbL0 hbL1 hnle hcl0 hcl1 hLJ hpre hcov)⟩

/-- **Joint-atom-row normal form** (brief run 67, programme C).  Let `Φ T = ⨆ i, F (c i ⊓ c (i+1)) T` (the join of the
edge-atom rows).  The least bound `T` of the lines that is `F m`-prefixed at every edge atom is a fixed point of `Φ`,
and every row `s` dominating the edge-atom rows at that one column has `T ≤ a F s`.  (`cycleAtom_gfp_dom` asks the
domination at the least `F s`-prefixed bound instead.) -/
theorem jointAtom_gfp {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu : HU F H 2 1)
    (hstart : ∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x) :
    ∃ T, (∀ i, L (c i) ≤ T) ∧ (⨆ i, F (c i ⊓ c (i + 1)) T) = T ∧
      ∀ s, (∀ i, F (c i ⊓ c (i + 1)) T ≤ F s T) → T ≤ a F s := by
  classical
  let P : Set α := {T | (∀ i, L (c i) ≤ T) ∧ ∀ i, F (c i ⊓ c (i + 1)) T ≤ T}
  have hTP : ∀ E ∈ P, sInf P ≤ E := fun E hE => sInf_le hE
  have hLT : ∀ i, L (c i) ≤ sInf P := fun i => le_sInf fun E hE => hE.1 i
  have hmT : ∀ i, F (c i ⊓ c (i + 1)) (sInf P) ≤ sInf P := fun i =>
    le_sInf fun E hE => ((F (c i ⊓ c (i + 1))).mono (hTP E hE)).trans (hE.2 i)
  set T := sInf P with hTdef
  set Φ := ⨆ i, F (c i ⊓ c (i + 1)) T with hΦ
  have hΦT : Φ ≤ T := iSup_le hmT
  have hle : ∀ i, F (c i ⊓ c (i + 1)) T ≤ Φ := fun i => le_iSup (fun i => F (c i ⊓ c (i + 1)) T) i
  have hcap : ∀ i, c (i + 1) ≤ Φ ⊔ (c i ⊓ c (i + 1)) := by
    intro i
    set m := c i ⊓ c (i + 1) with hm
    have hmB : ∀ B, L (c i) ≤ B → m ≤ B := fun B hB => inf_le_left.trans ((hself i).trans hB)
    have hnle : ¬ L (c (i + 1)) ≤ L (c i) := fun h =>
      hne i (eq_of_le_of_height_ge hn h (by rw [hL, hL]))
    have h := hingeK_U (k := 2) hn (s := m) (L₀ := L (c i)) (L₁ := L (c (i + 1))) (b := c (i + 1))
      (by rw [hat i])
      (fun B hB hLB _ => hu m (by rw [hat i]) B (hmB B hLB) hB)
      (hcl i m inf_le_left) (hcl (i + 1) m inf_le_right) (hL i) (le_of_eq (hL (i + 1))) (hk (i + 1))
      inf_le_right (hedge i) (hself (i + 1)) hnle (hLT i) (hLT (i + 1)) (hmT i)
    exact h.trans (sup_le_sup_right (hle i) m)
  have hprop : ∀ i, c i ⊓ c (i + 1) ≤ Φ → c (i + 1) ≤ Φ := fun i hi => (hcap i).trans (sup_le le_rfl hi)
  obtain ⟨i₀, hi₀⟩ := hstart
  have hP1 : c (i₀ + 1) ⊓ c (i₀ + 2) ≤ Φ := hi₀ _ (inf_le_left.trans (hcap i₀))
  have hall : ∀ d, c (i₀ + 2 + d) ≤ Φ ∧ c (i₀ + 2 + d) ⊓ c (i₀ + 2 + d + 1) ≤ Φ := by
    intro d
    induction d with
    | zero =>
      have h0 : c (i₀ + 2) ≤ Φ := hprop (i₀ + 1) hP1
      exact ⟨by simpa using h0, by simpa using inf_le_left.trans h0⟩
    | succ d ih =>
      have h1 : c (i₀ + 2 + d + 1) ≤ Φ := hprop (i₀ + 2 + d) ih.2
      have e : i₀ + 2 + (d + 1) = i₀ + 2 + d + 1 := by ring
      rw [e]
      exact ⟨h1, inf_le_left.trans h1⟩
  have hrow : ∀ j, c j ≤ Φ := by
    intro j
    rw [← per_mul' hper j (i₀ + 2)]
    have hge : i₀ + 2 ≤ j + n * (i₀ + 2) := by
      have := Nat.le_mul_of_pos_left (i₀ + 2) hn0; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
    rw [hd]; exact (hall d).1
  have hline : ∀ j, L (c j) ≤ Φ := fun j => by
    rw [line_eq_succ_sup hn hk hL hself hedge hne j]; exact sup_le (hrow j) (hrow (j + 1))
  have hG : Φ ∈ P := ⟨hline, fun i => ((F (c i ⊓ c (i + 1))).mono hΦT).trans (hle i)⟩
  have hTΦ : T ≤ Φ := hTP _ hG
  refine ⟨T, hLT, le_antisymm hΦT hTΦ, fun s hdom => ?_⟩
  exact le_a (hTΦ.trans (iSup_le hdom))

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.gapOne_gfp
#print axioms Mordor.OrbitHeight.cga_of_gapOne
#print axioms Mordor.OrbitHeight.c1World_of_gapOneGfp
#print axioms Mordor.OrbitHeight.jointAtom_gfp
#print axioms Mordor.OrbitHeight.hingeCover_gfp
#print axioms Mordor.OrbitHeight.hcov_of_gapOne
#print axioms Mordor.OrbitHeight.cga_of_hingeCover
#print axioms Mordor.OrbitHeight.cgs_of_hingeCoverStage
#print axioms Mordor.OrbitHeight.c1World_of_hingeCoverStage
#print axioms Mordor.OrbitHeight.hingeCoverX_gfp
#print axioms Mordor.OrbitHeight.cgs_of_hingeCoverX
