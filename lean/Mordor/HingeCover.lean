import Mordor.CycleAtom

/-!
# HingeCover (§34.3z⁴²³; brief run 67): certifying the cycle's gfp by the hinge's action

* `hingeCoverX_gfp`: let `y` satisfy `y ≤ F y (Jt ⊔ y)`, and let `b0 e → b1 e` be any family of row pairs whose atom
  `b0 e ⊓ b1 e` lies below `y` and whose lines lie below `Jt ⊔ y` (each closed for its atom's row). If `Jt` lies below
  `y ⊔ ⨆ e, b1 e`, then `Jt ≤ a F y`. The least `F y`-prefixed bound `T` of `Jt ⊔ y` is `F m`-prefixed at each atom
  `m ≤ y`, so the hinge (`hingeK_U`) puts each `b1 e` below `F y T`; then `F y T` is itself a prefixed bound and `T` is
  post-fixed. No cycle, no join-prime start, no distributivity.
* `cgs_of_hingeCoverX`, `c1World_of_hingeCoverX`: HingeCoverX at some `y ∈ R_2` (HJ2) ⟹ CycleGfpStage(2) ⟹ C1 (world).
* `jointAtom_gfp`: the joint edge-atom row `Φ T = ⨆ i, F (c i ⊓ c (i+1)) T` has its least prefixed bound of the lines
  as a fixed point, and every row dominating the edge-atom rows at that column has it below its gfp (normal form).

The brief's gap-one and cycle-edge forms (`gapOne_gfp`, `hingeCover_gfp` and their wrappers) stay in
`experiments/amalgamation/brief423/GapOne423.lean`: the stage statements they feed (GOA, HCA, HC2) are refuted.
-/

namespace Mordor.OrbitHeight

open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **Hinge-cover lemma, cycle-free form** (§34.3z⁴²³, lead of brief run 67).  Let `y` be a row value with `y ≤ F y (Jt ⊔ y)`, and let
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

/-- **HingeCoverStage-X(2) ⟹ C1 (world)** (§34.3z⁴²³). If under `HU_1` every cycle yields two distinct height-3 points
below some `Jt` that a `y ∈ R_2` hinge-covers (`hingeCoverX_gfp`'s hypotheses), there is no cycle when `R_3` is tight. -/
theorem c1World_of_hingeCoverX {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hHX : HU F H 2 1 → Cyc → ∃ x₀ x₁ : α, height H x₀ = 3 ∧ height H x₁ = 3 ∧ x₁ ≠ x₀ ∧
      ∃ Jt : α, x₀ ⊔ x₁ ≤ Jt ∧ ∃ (ι : Type u) (b0 b1 L0 L1 : ι → α) (y : α), y ∈ Rk F 2 ∧
        (∀ e, height H (b0 e ⊓ b1 e) = 1) ∧ (∀ e, b0 e ⊓ b1 e ≤ y) ∧
        (∀ e, height H (L0 e) = 3) ∧ (∀ e, height H (L1 e) ≤ 3) ∧ (∀ e, height H (b1 e) = 2) ∧
        (∀ e, b1 e ≤ L0 e) ∧ (∀ e, b1 e ≤ L1 e) ∧ (∀ e, ¬ L1 e ≤ L0 e) ∧
        (∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L0 e → A ≤ L0 e) ∧
        (∀ e, ∀ A, A ≤ F (b0 e ⊓ b1 e) A ⊔ L1 e → A ≤ L1 e) ∧
        (∀ e, L0 e ⊔ L1 e ≤ Jt ⊔ y) ∧ y ≤ F y (Jt ⊔ y) ∧
        (∀ x, y ≤ x → (∀ e, b1 e ≤ x) → Jt ≤ x))
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc := by
  refine c1World_of_cycleGfpStage IH hn Cyc ?_ hk1
  intro hu hc
  obtain ⟨x₀, x₁, h0, h1, hne, Jt, hJt, ι, b0, b1, L0, L1, y, hy, hs, hsy, hL0, hL1, hb, hbL0, hbL1, hnle,
    hcl0, hcl1, hLJ, hpre, hcov⟩ := hHX hu hc
  exact ⟨x₀, x₁, h0, h1, hne, y, hy,
    hJt.trans (hingeCoverX_gfp hn b0 b1 L0 L1 Jt y hu hs hsy hL0 hL1 hb hbL0 hbL1 hnle hcl0 hcl1 hLJ hpre hcov)⟩

/-- **Joint-atom-row normal form** (§34.3z⁴²³, brief run 67 programme D).  Let `Φ T = ⨆ i, F (c i ⊓ c (i+1)) T` (the join of the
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

/-- **Lines are closed** (§34.3z⁴²⁴; from `land_capture_row`). A landing `(F x)^[i] ⊤` of `x` is closed for the row of
every `s ≤ x`: `A ≤ F s A ⊔ (F x)^[i] ⊤` forces `A ≤ (F x)^[i] ⊤`. So the line-closure hypotheses of the cycle gfp
lemmas (`hcl` of `cycleAtom_gfp`, `hcl0`/`hcl1` of `hingeCoverX_gfp`) hold whenever the lines are landings of their
rows, as the line λ_c is by definition. -/
theorem landing_closed {s x A : α} {i : ℕ} (hsx : s ≤ x) (hA : A ≤ F s A ⊔ (F x)^[i] (⊤ : α)) :
    A ≤ (F x)^[i] (⊤ : α) :=
  land_capture_row hsx le_rfl hA

/-- The cycle form of `landing_closed`: if every line `L (c i)` is a landing of its row, `hcl` holds. -/
theorem hcl_of_landing (c : ℕ → α) (L : α → α) (ν : ℕ → ℕ) (hland : ∀ i, L (c i) = (F (c i))^[ν i] (⊤ : α)) :
    ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i) := fun i t ht A hA => by
  rw [hland i] at hA ⊢; exact landing_closed ht hA

/-- **`hingeCoverX_gfp` with landings** (§34.3z⁴²⁴): when each line is a landing of its row, the closure hypotheses are
discharged. -/
theorem hingeCoverX_gfp_land {H : ℕ} (hn : NoChain α (H + 1)) {ι : Sort*} (b0 b1 : ι → α) (i0 i1 : ι → ℕ) (Jt y : α)
    (hu : HU F H 2 1)
    (hs : ∀ e, height H (b0 e ⊓ b1 e) = 1) (hsy : ∀ e, b0 e ⊓ b1 e ≤ y)
    (hL0 : ∀ e, height H ((F (b0 e))^[i0 e] ⊤) = 3) (hL1 : ∀ e, height H ((F (b1 e))^[i1 e] ⊤) ≤ 3)
    (hb : ∀ e, height H (b1 e) = 2)
    (hbL0 : ∀ e, b1 e ≤ (F (b0 e))^[i0 e] ⊤) (hbL1 : ∀ e, b1 e ≤ (F (b1 e))^[i1 e] ⊤)
    (hnle : ∀ e, ¬ (F (b1 e))^[i1 e] ⊤ ≤ (F (b0 e))^[i0 e] ⊤)
    (hLJ : ∀ e, (F (b0 e))^[i0 e] ⊤ ⊔ (F (b1 e))^[i1 e] ⊤ ≤ Jt ⊔ y)
    (hpre : y ≤ F y (Jt ⊔ y))
    (hcov : ∀ x, y ≤ x → (∀ e, b1 e ≤ x) → Jt ≤ x) : Jt ≤ a F y :=
  hingeCoverX_gfp hn b0 b1 (fun e => (F (b0 e))^[i0 e] ⊤) (fun e => (F (b1 e))^[i1 e] ⊤) Jt y hu hs hsy hL0 hL1 hb
    hbL0 hbL1 hnle (fun _ _ hA => landing_closed inf_le_left hA) (fun _ _ hA => landing_closed inf_le_right hA)
    hLJ hpre hcov

/-- **HJ2 with landings ⟹ C1 (world)** (§34.3z⁴²⁴): `c1World_of_hingeCoverX` with every line a landing of its row, so
no closure hypothesis remains. -/
theorem c1World_of_hingeCoverX_land {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hHX : HU F H 2 1 → Cyc → ∃ x₀ x₁ : α, height H x₀ = 3 ∧ height H x₁ = 3 ∧ x₁ ≠ x₀ ∧
      ∃ Jt : α, x₀ ⊔ x₁ ≤ Jt ∧ ∃ (ι : Type u) (b0 b1 : ι → α) (i0 i1 : ι → ℕ) (y : α), y ∈ Rk F 2 ∧
        (∀ e, height H (b0 e ⊓ b1 e) = 1) ∧ (∀ e, b0 e ⊓ b1 e ≤ y) ∧
        (∀ e, height H ((F (b0 e))^[i0 e] ⊤) = 3) ∧ (∀ e, height H ((F (b1 e))^[i1 e] ⊤) ≤ 3) ∧
        (∀ e, height H (b1 e) = 2) ∧
        (∀ e, b1 e ≤ (F (b0 e))^[i0 e] ⊤) ∧ (∀ e, b1 e ≤ (F (b1 e))^[i1 e] ⊤) ∧
        (∀ e, ¬ (F (b1 e))^[i1 e] ⊤ ≤ (F (b0 e))^[i0 e] ⊤) ∧
        (∀ e, (F (b0 e))^[i0 e] ⊤ ⊔ (F (b1 e))^[i1 e] ⊤ ≤ Jt ⊔ y) ∧ y ≤ F y (Jt ⊔ y) ∧
        (∀ x, y ≤ x → (∀ e, b1 e ≤ x) → Jt ≤ x))
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc := by
  refine c1World_of_cycleGfpStage IH hn Cyc ?_ hk1
  intro hu hc
  obtain ⟨x₀, x₁, h0, h1, hne, Jt, hJt, ι, b0, b1, i0, i1, y, hy, hs, hsy, hL0, hL1, hb, hbL0, hbL1, hnle,
    hLJ, hpre, hcov⟩ := hHX hu hc
  exact ⟨x₀, x₁, h0, h1, hne, y, hy,
    hJt.trans (hingeCoverX_gfp_land hn b0 b1 i0 i1 Jt y hu hs hsy hL0 hL1 hb hbL0 hbL1 hnle hLJ hpre hcov)⟩

end Mordor.OrbitHeight
