import Mordor.HingeCover
import Mordor.EdgeJoinStage

/-!
# HingeDom (§34.3z⁴²⁵, from brief run 68): dominated hinge covers, the generator normal form of HJ2, GfpStage(2)

* `hingeCoverT_gfp`: `hingeCoverX_gfp` with the line bound relaxed from `Jt ⊔ y` to the least `F y`-prefixed bound
  `T` of `Jt ⊔ y`, and the diagonal relaxed from `y ≤ F y (Jt ⊔ y)` to `y ≤ F y T` (HJ2T payoff).
* `hingeCoverX_of_T`: `hingeCoverX_gfp` re-derived from it (so HJ2 ⟹ HJ2T).
* `diag_sSup`, `diagHull`, `diagHull_le`, `diagHull_diag`, `le_diagHull`, `diagHull_mono`: the diagonal
  `y ≤ F y (Jt ⊔ y)` is closed under arbitrary joins, so every `g` has a largest diagonal point `d g ≤ g`.
* `hingeCoverX_gen`: an HJ2 witness `y ∈ R_2` may be replaced by `d g` for a generator `g ≥ y` of `R_2`
  (`g ∈ R_1`, `g = a x` with `x ∈ R_1`, or `b g ∈ R_1`): the canonical witness is the diagonal hull of a generator.
* `hingeCoverX_split`: an HJ2 witness is flat, lies below `a x` for a flat `x` (HJ2A), or has `b y ∈ R_1` (HJ2B).
* `cga_of_hingeCoverA`: an HJ2A witness gives CycleGfpARoute's conclusion `Jt ≤ a (a x)`.
-/

namespace Mordor.OrbitHeight

open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **HingeCover with the T-bound** (HJ2T payoff). The cover may use every row pair whose lines lie below the least
`F y`-prefixed bound `T` of `Jt ⊔ y`; the diagonal is needed only at `T`. -/
theorem hingeCoverT_gfp {H : ℕ} (hn : NoChain α (H + 1)) {ι : Sort*} (b0 b1 L0 L1 : ι → α) (Jt y : α)
    (hu : HU F H 2 1)
    (hs : ∀ e, height H (b0 e ⊓ b1 e) = 1) (hsy : ∀ e, b0 e ⊓ b1 e ≤ y)
    (hL0 : ∀ e, height H (L0 e) = 3) (hL1 : ∀ e, height H (L1 e) ≤ 3) (hb : ∀ e, height H (b1 e) = 2)
    (hbL0 : ∀ e, b1 e ≤ L0 e) (hbL1 : ∀ e, b1 e ≤ L1 e) (hnle : ∀ e, ¬ L1 e ≤ L0 e)
    (hcl0 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L0 e → A ≤ L0 e)
    (hcl1 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L1 e → A ≤ L1 e)
    (hLT : ∀ e, L0 e ⊔ L1 e ≤ sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T})
    (hpre : y ≤ F y (sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}))
    (hcov : ∀ x, y ≤ x → (∀ e, b1 e ≤ x) → Jt ≤ x) : Jt ≤ a F y := by
  classical
  let P : Set α := {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}
  have hTP : ∀ E ∈ P, sInf P ≤ E := fun E hE => sInf_le hE
  have hJT : Jt ⊔ y ≤ sInf P := le_sInf fun E hE => hE.1
  have hφT : F y (sInf P) ≤ sInf P := le_sInf fun E hE => ((F y).mono (hTP E hE)).trans hE.2
  have hrow : ∀ e, b1 e ≤ F y (sInf P) := by
    intro e
    have hmb : b0 e ⊓ b1 e ≤ b1 e := inf_le_right
    have hmT : F (b0 e ⊓ b1 e) (sInf P) ≤ F y (sInf P) := (F.mono (hsy e)) (sInf P)
    have h := hingeK_U (k := 2) hn (s := b0 e ⊓ b1 e) (L₀ := L0 e) (L₁ := L1 e) (b := b1 e)
      (by rw [hs e])
      (fun B hB hLB _ => hu (b0 e ⊓ b1 e) (by rw [hs e]) B (hmb.trans ((hbL0 e).trans hLB)) hB)
      (hcl0 e) (hcl1 e) (hL0 e) (hL1 e) (hb e)
      hmb (hbL0 e) (hbL1 e) (hnle e) (le_sup_left.trans (hLT e)) (le_sup_right.trans (hLT e)) (hmT.trans hφT)
    exact h.trans (sup_le hmT ((hsy e).trans hpre))
  have hJG : Jt ≤ F y (sInf P) := hcov (F y (sInf P)) hpre hrow
  have hG : F y (sInf P) ∈ P := ⟨sup_le hJG hpre, (F y).mono hφT⟩
  have hTT : sInf P ≤ F y (sInf P) := hTP _ hG
  exact (le_sup_left.trans hJT).trans (le_a hTT)

/-- **Dominated hinge cover** (HJD payoff, lead of brief425). The edge atoms used by the cover need not lie below `y`:
it suffices that each is dominated at the least `F y`-prefixed bound `T` of `Jt ⊔ y`, i.e. `m ⊔ F m T ≤ F y T`. -/
theorem hingeCoverD_gfp {H : ℕ} (hn : NoChain α (H + 1)) {ι : Sort*} (b0 b1 L0 L1 : ι → α) (Jt y : α)
    (hu : HU F H 2 1)
    (hs : ∀ e, height H (b0 e ⊓ b1 e) = 1)
    (hL0 : ∀ e, height H (L0 e) = 3) (hL1 : ∀ e, height H (L1 e) ≤ 3) (hb : ∀ e, height H (b1 e) = 2)
    (hbL0 : ∀ e, b1 e ≤ L0 e) (hbL1 : ∀ e, b1 e ≤ L1 e) (hnle : ∀ e, ¬ L1 e ≤ L0 e)
    (hcl0 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L0 e → A ≤ L0 e)
    (hcl1 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L1 e → A ≤ L1 e)
    (hLT : ∀ e, L0 e ⊔ L1 e ≤ sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T})
    (hdom : ∀ e, b0 e ⊓ b1 e ⊔ F (b0 e ⊓ b1 e) (sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}) ≤
      F y (sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}))
    (hpre : y ≤ F y (sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}))
    (hcov : ∀ x, y ≤ x → (∀ e, b1 e ≤ x) → Jt ≤ x) : Jt ≤ a F y := by
  classical
  let P : Set α := {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}
  have hTP : ∀ E ∈ P, sInf P ≤ E := fun E hE => sInf_le hE
  have hJT : Jt ⊔ y ≤ sInf P := le_sInf fun E hE => hE.1
  have hφT : F y (sInf P) ≤ sInf P := le_sInf fun E hE => ((F y).mono (hTP E hE)).trans hE.2
  have hrow : ∀ e, b1 e ≤ F y (sInf P) := by
    intro e
    have hmb : b0 e ⊓ b1 e ≤ b1 e := inf_le_right
    have hmT : F (b0 e ⊓ b1 e) (sInf P) ≤ F y (sInf P) := le_sup_right.trans (hdom e)
    have h := hingeK_U (k := 2) hn (s := b0 e ⊓ b1 e) (L₀ := L0 e) (L₁ := L1 e) (b := b1 e)
      (by rw [hs e])
      (fun B hB hLB _ => hu (b0 e ⊓ b1 e) (by rw [hs e]) B (hmb.trans ((hbL0 e).trans hLB)) hB)
      (hcl0 e) (hcl1 e) (hL0 e) (hL1 e) (hb e)
      hmb (hbL0 e) (hbL1 e) (hnle e) (le_sup_left.trans (hLT e)) (le_sup_right.trans (hLT e)) (hmT.trans hφT)
    exact h.trans (sup_le hmT (le_sup_left.trans (hdom e)))
  have hJG : Jt ≤ F y (sInf P) := hcov (F y (sInf P)) hpre hrow
  have hG : F y (sInf P) ∈ P := ⟨sup_le hJG hpre, (F y).mono hφT⟩
  have hTT : sInf P ≤ F y (sInf P) := hTP _ hG
  exact (le_sup_left.trans hJT).trans (le_a hTT)

/-- HJ2T's certificate is a dominated one: an atom below `y` with `y ≤ F y T` is dominated at `T`. -/
theorem dom_of_le {y m T : α} (hmy : m ≤ y) (hpre : y ≤ F y T) : m ⊔ F m T ≤ F y T :=
  sup_le (hmy.trans hpre) ((F.mono hmy) T)

/-- **HJDa ⟹ CycleGfpARoute's conclusion**: a dominated hinge cover at `y = a z` gives `Jt ≤ a (a z)`. -/
theorem cga_of_hingeCoverD {H : ℕ} (hn : NoChain α (H + 1)) {ι : Sort*} (b0 b1 L0 L1 : ι → α) (Jt z : α)
    (hu : HU F H 2 1)
    (hs : ∀ e, height H (b0 e ⊓ b1 e) = 1)
    (hL0 : ∀ e, height H (L0 e) = 3) (hL1 : ∀ e, height H (L1 e) ≤ 3) (hb : ∀ e, height H (b1 e) = 2)
    (hbL0 : ∀ e, b1 e ≤ L0 e) (hbL1 : ∀ e, b1 e ≤ L1 e) (hnle : ∀ e, ¬ L1 e ≤ L0 e)
    (hcl0 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L0 e → A ≤ L0 e)
    (hcl1 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L1 e → A ≤ L1 e)
    (hLT : ∀ e, L0 e ⊔ L1 e ≤ sInf {T | Jt ⊔ a F z ≤ T ∧ F (a F z) T ≤ T})
    (hdom : ∀ e, b0 e ⊓ b1 e ⊔ F (b0 e ⊓ b1 e) (sInf {T | Jt ⊔ a F z ≤ T ∧ F (a F z) T ≤ T}) ≤
      F (a F z) (sInf {T | Jt ⊔ a F z ≤ T ∧ F (a F z) T ≤ T}))
    (hpre : a F z ≤ F (a F z) (sInf {T | Jt ⊔ a F z ≤ T ∧ F (a F z) T ≤ T}))
    (hcov : ∀ x, a F z ≤ x → (∀ e, b1 e ≤ x) → Jt ≤ x) : Jt ≤ a F (a F z) :=
  hingeCoverD_gfp hn b0 b1 L0 L1 Jt (a F z) hu hs hL0 hL1 hb hbL0 hbL1 hnle hcl0 hcl1 hLT hdom hpre hcov

/-- `hingeCoverX_gfp` is the special case of `hingeCoverT_gfp` with lines below `Jt ⊔ y` and the diagonal at
`Jt ⊔ y` (so HJ2 ⟹ HJ2T). -/
theorem hingeCoverX_of_T {H : ℕ} (hn : NoChain α (H + 1)) {ι : Sort*} (b0 b1 L0 L1 : ι → α) (Jt y : α)
    (hu : HU F H 2 1)
    (hs : ∀ e, height H (b0 e ⊓ b1 e) = 1) (hsy : ∀ e, b0 e ⊓ b1 e ≤ y)
    (hL0 : ∀ e, height H (L0 e) = 3) (hL1 : ∀ e, height H (L1 e) ≤ 3) (hb : ∀ e, height H (b1 e) = 2)
    (hbL0 : ∀ e, b1 e ≤ L0 e) (hbL1 : ∀ e, b1 e ≤ L1 e) (hnle : ∀ e, ¬ L1 e ≤ L0 e)
    (hcl0 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L0 e → A ≤ L0 e)
    (hcl1 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L1 e → A ≤ L1 e)
    (hLJ : ∀ e, L0 e ⊔ L1 e ≤ Jt ⊔ y)
    (hpre : y ≤ F y (Jt ⊔ y))
    (hcov : ∀ x, y ≤ x → (∀ e, b1 e ≤ x) → Jt ≤ x) : Jt ≤ a F y := by
  have hJT : Jt ⊔ y ≤ sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T} := le_sInf fun E hE => hE.1
  exact hingeCoverT_gfp hn b0 b1 L0 L1 Jt y hu hs hsy hL0 hL1 hb hbL0 hbL1 hnle hcl0 hcl1
    (fun e => (hLJ e).trans hJT) (hpre.trans ((F y).mono hJT)) hcov

/-- The diagonal `y ≤ F y (Jt ⊔ y)` is closed under arbitrary joins. -/
theorem diag_sSup (Jt : α) (D : Set α) (hD : ∀ y ∈ D, y ≤ F y (Jt ⊔ y)) :
    sSup D ≤ F (sSup D) (Jt ⊔ sSup D) := by
  refine sSup_le fun y hy => (hD y hy).trans ?_
  exact ((F.mono (le_sSup hy)) (Jt ⊔ y)).trans ((F (sSup D)).mono (sup_le_sup_left (le_sSup hy) Jt))

/-- The diagonal hull of `g`: the largest `y ≤ g` with `y ≤ F y (Jt ⊔ y)`. -/
noncomputable def diagHull (F : α →o α →o α) (Jt g : α) : α := sSup {y | y ≤ g ∧ y ≤ F y (Jt ⊔ y)}

theorem diagHull_le (Jt g : α) : diagHull F Jt g ≤ g := sSup_le fun _ hy => hy.1

theorem diagHull_diag (Jt g : α) : diagHull F Jt g ≤ F (diagHull F Jt g) (Jt ⊔ diagHull F Jt g) :=
  diag_sSup Jt _ fun _ hy => hy.2

theorem le_diagHull {Jt g y : α} (hyg : y ≤ g) (hy : y ≤ F y (Jt ⊔ y)) : y ≤ diagHull F Jt g :=
  le_sSup ⟨hyg, hy⟩

theorem diagHull_mono (Jt : α) {g g' : α} (h : g ≤ g') : diagHull F Jt g ≤ diagHull F Jt g' :=
  sSup_le_sSup fun _ hy => ⟨hy.1.trans h, hy.2⟩

/-- **Generator normal form of HJ2.** If `y ∈ R_2` carries the HingeCoverX data (atoms below `y`, lines below
`Jt ⊔ y`, diagonal, cover), then for some generator `g` of `R_2` (`g ∈ R_1`, `g = a x` with `x ∈ R_1`, or
`b g ∈ R_1`) the diagonal hull `d = diagHull F Jt g` lies in `R_2` and carries the same data. -/
theorem hingeCoverX_gen {ι : Sort*} (b0 b1 L0 L1 : ι → α) (Jt y : α) (hy : y ∈ Rk F 2)
    (hsy : ∀ e, b0 e ⊓ b1 e ≤ y) (hLJ : ∀ e, L0 e ⊔ L1 e ≤ Jt ⊔ y) (hpre : y ≤ F y (Jt ⊔ y))
    (hcov : ∀ x, y ≤ x → (∀ e, b1 e ≤ x) → Jt ≤ x) :
    ∃ g, (g ∈ Rk F 1 ∨ (∃ x ∈ Rk F 1, g = a F x) ∨ b F g ∈ Rk F 1) ∧
      diagHull F Jt g ∈ Rk F 2 ∧ (∀ e, b0 e ⊓ b1 e ≤ diagHull F Jt g) ∧
      (∀ e, L0 e ⊔ L1 e ≤ Jt ⊔ diagHull F Jt g) ∧
      diagHull F Jt g ≤ F (diagHull F Jt g) (Jt ⊔ diagHull F Jt g) ∧
      (∀ x, diagHull F Jt g ≤ x → (∀ e, b1 e ≤ x) → Jt ≤ x) := by
  have hy' : y ∈ step F (Rk F 1) := by rw [← Rk_succ]; exact hy
  obtain ⟨g, hyg, hgen⟩ := hy'
  have hg2 : g ∈ Rk F 2 := by
    show g ∈ Rk F (1 + 1)
    rw [Rk_succ]; exact ⟨g, le_rfl, hgen⟩
  have hyd : y ≤ diagHull F Jt g := le_diagHull hyg hpre
  refine ⟨g, hgen, Rk_down 2 (diagHull_le Jt g) hg2, fun e => (hsy e).trans hyd,
    fun e => (hLJ e).trans (sup_le_sup_left hyd Jt), diagHull_diag Jt g, fun x hx hb => hcov x (hyd.trans hx) hb⟩

/-- **The three routes of an HJ2 witness** (`mem_succ_iff`): it is flat (HJF, refuted as a statement), lies below
`a x` for a flat `x` (HJ2A), or has `b y ∈ R_1` (HJ2B). -/
theorem hingeCoverX_split {y : α} (hy : y ∈ Rk F 2) :
    y ∈ Rk F 1 ∨ (∃ x ∈ Rk F 1, y ≤ a F x) ∨ b F y ∈ Rk F 1 :=
  mem_succ_iff.1 hy

/-- **HJ2A ⟹ CycleGfpARoute's conclusion.** A HingeCoverX witness below `a x` has `Jt ≤ a (a x)`. -/
theorem cga_of_hingeCoverA {H : ℕ} (hn : NoChain α (H + 1)) {ι : Sort*} (b0 b1 L0 L1 : ι → α) (Jt y x : α)
    (hyx : y ≤ a F x) (hu : HU F H 2 1)
    (hs : ∀ e, height H (b0 e ⊓ b1 e) = 1) (hsy : ∀ e, b0 e ⊓ b1 e ≤ y)
    (hL0 : ∀ e, height H (L0 e) = 3) (hL1 : ∀ e, height H (L1 e) ≤ 3) (hb : ∀ e, height H (b1 e) = 2)
    (hbL0 : ∀ e, b1 e ≤ L0 e) (hbL1 : ∀ e, b1 e ≤ L1 e) (hnle : ∀ e, ¬ L1 e ≤ L0 e)
    (hcl0 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L0 e → A ≤ L0 e)
    (hcl1 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L1 e → A ≤ L1 e)
    (hLJ : ∀ e, L0 e ⊔ L1 e ≤ Jt ⊔ y) (hpre : y ≤ F y (Jt ⊔ y))
    (hcov : ∀ x, y ≤ x → (∀ e, b1 e ≤ x) → Jt ≤ x) : Jt ≤ a F (a F x) :=
  (hingeCoverX_gfp hn b0 b1 L0 L1 Jt y hu hs hsy hL0 hL1 hb hbL0 hbL1 hnle hcl0 hcl1 hLJ hpre hcov).trans
    ((a F).mono hyx)

/-- **HJ2A normal form.** A HingeCoverX witness `y ≤ a x` with `x ∈ R_1` may be replaced by the diagonal hull of
`a x'` for any `x' ∈ R_1` above `x` (in particular a maximal flat point): that hull lies in `R_2` and carries the
same data. So HJ2A is decided by the finitely many maximal flat points. -/
theorem hingeCoverA_gen {ι : Sort*} (b0 b1 L0 L1 : ι → α) (Jt y x x' : α) (hx' : x' ∈ Rk F 1) (hxx : x ≤ x')
    (hyx : y ≤ a F x)
    (hsy : ∀ e, b0 e ⊓ b1 e ≤ y) (hLJ : ∀ e, L0 e ⊔ L1 e ≤ Jt ⊔ y) (hpre : y ≤ F y (Jt ⊔ y))
    (hcov : ∀ x, y ≤ x → (∀ e, b1 e ≤ x) → Jt ≤ x) :
    diagHull F Jt (a F x') ∈ Rk F 2 ∧ (∀ e, b0 e ⊓ b1 e ≤ diagHull F Jt (a F x')) ∧
      (∀ e, L0 e ⊔ L1 e ≤ Jt ⊔ diagHull F Jt (a F x')) ∧
      diagHull F Jt (a F x') ≤ F (diagHull F Jt (a F x')) (Jt ⊔ diagHull F Jt (a F x')) ∧
      (∀ w, diagHull F Jt (a F x') ≤ w → (∀ e, b1 e ≤ w) → Jt ≤ w) := by
  have hyd : y ≤ diagHull F Jt (a F x') := le_diagHull (hyx.trans ((a F).mono hxx)) hpre
  exact ⟨mem_succ_of_a hx' (diagHull_le Jt _), fun e => (hsy e).trans hyd,
    fun e => (hLJ e).trans (sup_le_sup_left hyd Jt), diagHull_diag Jt _, fun w hw hb => hcov w (hyd.trans hw) hb⟩

/-- **GfpStage(2) ⟹ C1 (world)** (ladder audit). The step `c1World_of_cycleGfpStage` consumes only a point of height
`≥ 4` below `a s` for some `s ∈ R_2`; the cycle's lines play no role in the final step. -/
theorem c1World_of_gfpStage {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hG : HU F H 2 1 → Cyc → ∃ s ∈ Rk F 2, ∃ w, w ≤ a F s ∧ 3 < height H w)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc := fun hc => by
  obtain ⟨s, hs, w, hw, hh⟩ := hG (hu_of_world IH hn (by omega) hk1) hc
  have := hk1 _ (mem_succ_of_a hs hw)
  omega

/-- The hypothesis of `c1World_of_cycleGfpStage` (two distinct height-3 points below `a s`, `s ∈ R_2`) gives the
GfpStage hypothesis; so GfpStage(2) sits between CycleGfpStage(2) and C1 (world). -/
theorem gfpStage_of_cycleGfpStage {H : ℕ} (hn : NoChain α (H + 1)) {x y s : α} (hx : height H x = 3)
    (hy : height H y = 3) (hne : y ≠ x) (hle : x ⊔ y ≤ a F s) : ∃ w, w ≤ a F s ∧ 3 < height H w :=
  ⟨x ⊔ y, hle, height_lt_sup_of_ne hn hx hy hne⟩

/-- **FlatGfp's witness gives GfpStage's** (`R_1 ⊆ R_2`): GfpStage(2) is also implied by the FlatGfp(2) contrapositive. -/
theorem gfpStage_of_flat {H : ℕ} {s w : α} (hs : s ∈ Rk F 1) (hw : w ≤ a F s) (hh : 3 < height H w) :
    ∃ s' ∈ Rk F 2, ∃ w', w' ≤ a F s' ∧ 3 < height H w' :=
  ⟨s, Rk_mono (by omega) hs, w, hw, hh⟩

/-- **GfpStage(2) ⟹ AHC1(2)** (ladder audit): the hypothesis of `c1World_of_ahc1` at `k = 2` (TK on `R_2`, every
`a x` with `x ∈ R_2` of height `≤ 3`) gives HU_1 (`htUp_of_tk_ohBelow`) and contradicts GfpStage's high point. So
GfpStage(2) lies between CycleGfpStage(2) / FlatGfp(2) and AHC1(2). -/
theorem ahc1_of_gfpStage {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hG : HU F H 2 1 → Cyc → ∃ s ∈ Rk F 2, ∃ w, w ≤ a F s ∧ 3 < height H w) :
    TK F H 2 2 → (∀ x ∈ Rk F 2, height H (a F x) ≤ 2 + 1) → ¬ Cyc := fun htk ha hc => by
  have htk1 : TK F H 2 1 := fun x hx y hy => htk x (Rk_mono (by omega) hx) y hy
  have hu : HU F H 2 1 := fun s hs B hsB hB => htUp_of_tk_ohBelow IH hn htk1 hs hsB hB
  obtain ⟨s, hs, w, hw, hh⟩ := hG hu hc
  have h1 := (height_strictMono (H := H) hn).monotone hw
  have h2 := ha s hs
  omega


/-- **Dominated hinge cover with landings ⟹ C1 (world)** (§34.3z⁴²⁵): `hingeCoverD_gfp` with every line a landing of
its row (closure by `landing_closed` at the atom `b0 ⊓ b1`), fed to `c1World_of_cycleGfpStage`. The witness `y ∈ R_2`
is arbitrary; HJDa is the case `y = a z`, `z` flat. -/
theorem c1World_of_hingeCoverD_land {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hHD : HU F H 2 1 → Cyc → ∃ x₀ x₁ : α, height H x₀ = 3 ∧ height H x₁ = 3 ∧ x₁ ≠ x₀ ∧
      ∃ Jt : α, x₀ ⊔ x₁ ≤ Jt ∧ ∃ (ι : Type u) (b0 b1 : ι → α) (i0 i1 : ι → ℕ) (y : α), y ∈ Rk F 2 ∧
        (∀ e, height H (b0 e ⊓ b1 e) = 1) ∧
        (∀ e, height H ((F (b0 e))^[i0 e] ⊤) = 3) ∧ (∀ e, height H ((F (b1 e))^[i1 e] ⊤) ≤ 3) ∧
        (∀ e, height H (b1 e) = 2) ∧
        (∀ e, b1 e ≤ (F (b0 e))^[i0 e] ⊤) ∧ (∀ e, b1 e ≤ (F (b1 e))^[i1 e] ⊤) ∧
        (∀ e, ¬ (F (b1 e))^[i1 e] ⊤ ≤ (F (b0 e))^[i0 e] ⊤) ∧
        (∀ e, (F (b0 e))^[i0 e] ⊤ ⊔ (F (b1 e))^[i1 e] ⊤ ≤ sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}) ∧
        (∀ e, b0 e ⊓ b1 e ⊔ F (b0 e ⊓ b1 e) (sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}) ≤
          F y (sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T})) ∧
        y ≤ F y (sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T}) ∧
        (∀ x, y ≤ x → (∀ e, b1 e ≤ x) → Jt ≤ x))
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc := by
  refine c1World_of_cycleGfpStage IH hn Cyc ?_ hk1
  intro hu hc
  obtain ⟨x₀, x₁, h0, h1, hne, Jt, hJt, ι, b0, b1, i0, i1, y, hy, hs, hL0, hL1, hb, hbL0, hbL1, hnle,
    hLT, hdom, hpre, hcov⟩ := hHD hu hc
  exact ⟨x₀, x₁, h0, h1, hne, y, hy,
    hJt.trans (hingeCoverD_gfp hn b0 b1 (fun e => (F (b0 e))^[i0 e] ⊤) (fun e => (F (b1 e))^[i1 e] ⊤) Jt y hu hs
      hL0 hL1 hb hbL0 hbL1 hnle (fun _ _ hA => landing_closed inf_le_left hA)
      (fun _ _ hA => landing_closed inf_le_right hA) hLT hdom hpre hcov)⟩


/-- **D1 is automatic for a rising witness** (§34.3z⁴²⁶): if `z ≤ a z` and `a z ≤ T`, then `a z ≤ F (a z) T`
(`a z = F z (a z)`). In HJDa with `z ≤ a z` only the cover condition remains. -/
theorem diag_of_rise {z T : α} (hz : z ≤ a F z) (hT : a F z ≤ T) : a F z ≤ F (a F z) T := by
  calc a F z = F z (a F z) := (row_a z).symm
    _ ≤ F (a F z) (a F z) := (F.mono hz) _
    _ ≤ F (a F z) T := (F (a F z)).mono hT

/-- **Atoms below a rising witness are dominated** (§34.3z⁴²⁶): `m ≤ z ≤ a z ≤ T` gives `m ⊔ F m T ≤ F (a z) T`. -/
theorem dom_of_le_rise {z m T : α} (hz : z ≤ a F z) (hT : a F z ≤ T) (hm : m ≤ z) :
    m ⊔ F m T ≤ F (a F z) T :=
  dom_of_le (hm.trans hz) (diag_of_rise hz hT)

/-- The least `F y`-prefixed bound of `Jt ⊔ y` lies above `y`. -/
theorem le_sInf_prefixed (Jt y : α) : y ≤ sInf {T | Jt ⊔ y ≤ T ∧ F y T ≤ T} :=
  le_sInf fun _ hE => le_sup_right.trans hE.1


/-- **HJDa at a rising witness needs no diagonal** (§34.3z⁴²⁷): with `z ≤ a z` the hypothesis
`a z ≤ F (a z) T_{a z}` of `cga_of_hingeCoverD` holds by `diag_of_rise`, so the rising form of HJDa (the form HDX
uses) asks only for the dominated cover. -/
theorem cga_of_hingeCoverD_rise {H : ℕ} (hn : NoChain α (H + 1)) {ι : Sort*} (b0 b1 L0 L1 : ι → α) (Jt z : α)
    (hu : HU F H 2 1) (hz : z ≤ a F z)
    (hs : ∀ e, height H (b0 e ⊓ b1 e) = 1)
    (hL0 : ∀ e, height H (L0 e) = 3) (hL1 : ∀ e, height H (L1 e) ≤ 3) (hb : ∀ e, height H (b1 e) = 2)
    (hbL0 : ∀ e, b1 e ≤ L0 e) (hbL1 : ∀ e, b1 e ≤ L1 e) (hnle : ∀ e, ¬ L1 e ≤ L0 e)
    (hcl0 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L0 e → A ≤ L0 e)
    (hcl1 : ∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L1 e → A ≤ L1 e)
    (hLT : ∀ e, L0 e ⊔ L1 e ≤ sInf {T | Jt ⊔ a F z ≤ T ∧ F (a F z) T ≤ T})
    (hdom : ∀ e, b0 e ⊓ b1 e ⊔ F (b0 e ⊓ b1 e) (sInf {T | Jt ⊔ a F z ≤ T ∧ F (a F z) T ≤ T}) ≤
      F (a F z) (sInf {T | Jt ⊔ a F z ≤ T ∧ F (a F z) T ≤ T}))
    (hcov : ∀ x, a F z ≤ x → (∀ e, b1 e ≤ x) → Jt ≤ x) : Jt ≤ a F (a F z) :=
  cga_of_hingeCoverD hn b0 b1 L0 L1 Jt z hu hs hL0 hL1 hb hbL0 hbL1 hnle hcl0 hcl1 hLT hdom
    (diag_of_rise hz (le_sInf_prefixed Jt (a F z))) hcov

end Mordor.OrbitHeight
