import Mordor.PlaneCap

/-!
# HeadGap (brief run 56, §34.3z³⁹⁵): the head output at `J` is the only thing the triangle payoff reads

Setting of `Mordor.OrbitHeight` (HingeRegion.lean, TwoAtom.lean, PlaneCap.lean).

* `sup_prefixed_of_prefixed`: if `F t J ≤ J` and `x ≤ J`, then `F t J ⊔ x` is `F t`-prefixed.
* `headGap_of_cap`: the FJ conclusion at `t` (a point `y` of height `≤ k + 1` above `F t J ⊔ t` and above both
  junctions `j`, `j'` of the run `j → a → j'`) makes the head output at `J` fail: `¬ a ≤ F t J ⊔ t`.
  So FJ ⟹ HeadGap on a run whose two ends lie below `Π`.
* `Q_top_of_headGap`: region HT at the head `j → a` over `t`, QJ at `t` (`Q_t ≠ ⊤ → Q_t = J`) and HeadGap at `t`
  (`F t J ≤ J → ¬ a ≤ F t J ⊔ t`) give `Q_t = ⊤`. No plane, no junction and no height cap is used.
* `Q_top_of_headGapQ`, `headGapQ_of_headGap`: the same with the head output at `Q_t` (HeadGapQ), which needs no QJ;
  HeadGap ∧ QJ ⟹ HeadGapQ.
* `jointPrefixTop_of_headGap`: hence JointPrefixTop (the input of `hubPrefixTop_of_jointPrefixTop`).
* `junction_capture`: closure at a row above two atoms reads `F t A ⊔ F t' A` in one step.
* `triangle6_jointPrefixTop_of_FJ`: the 6-cycle payoff from QJ and FJ at `t₁` through HeadGap (an alternative to
  `planeCapQ_of_split` + `triangle6_jointPrefixTop`).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- `F t J ⊔ x` is `F t`-prefixed when `J` is and `x ≤ J`. -/
theorem sup_prefixed_of_prefixed {t J x : α} (hJ : F t J ≤ J) (hx : x ≤ J) :
    F t (F t J ⊔ x) ≤ F t J ⊔ x :=
  ((F t).monotone (sup_le hJ hx)).trans le_sup_left

/-- **FJ ⟹ HeadGap on a run.** If `F t J ⊔ t` lies below a point `y` of height `≤ k + 1` that lies above both ends
`j`, `j'` of the run `j → a → j'` (lines `Lj ∋ j, a`, `La ∋ a, j'`, `La ≠ Lj`), the head output at `J` fails. -/
theorem headGap_of_cap {H k : ℕ} (hn : NoChain α (H + 1)) {t J j a j' Lj La y : α}
    (hj : height H j = k) (ha : height H a = k) (hj' : height H j' = k) (hja : j ≠ a) (haj' : a ≠ j')
    (hjL : j ≤ Lj) (haL : a ≤ Lj) (hLj : height H Lj ≤ k + 1)
    (haL' : a ≤ La) (hj'L : j' ≤ La) (hLa : height H La ≤ k + 1) (hne : La ≠ Lj)
    (hcap : F t J ⊔ t ≤ y) (hjy : j ≤ y) (hj'y : j' ≤ y) (hy : height H y ≤ k + 1) :
    ¬ a ≤ F t J ⊔ t := fun h =>
  interior_row_not_le_plane hn hj ha hj' hja haj' hjL haL hLj haL' hj'L hLa hne hjy hj'y hy (h.trans hcap)

/-- **HeadGap closes the head.** Region HT on the hinge region of the head `j → a` over `t` (landing lines), QJ at `t`
and HeadGap at `t` force `Q_t = ⊤`, where `Q_t` is the least `F t`-prefixed bound of the lines of a set `R ∋ j, a`. -/
theorem Q_top_of_headGap {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (R : Set α) {t j a J : α}
    (ht : height H t + 1 = k) (htj : t ≤ j) (hta : t ≤ a) (hjR : j ∈ R) (haR : a ∈ R)
    (hne : ∀ B, k + 1 < height H B → (F j)^[idx j] (⊤ : α) ≤ B →
      B ≤ hingeTop F t ((F j)^[idx j] (⊤ : α)) ((F a)^[idx a] (⊤ : α)) → ¬ F t B ≤ t)
    (hLj : height H ((F j)^[idx j] (⊤ : α)) = k + 1) (hLa : height H ((F a)^[idx a] (⊤ : α)) ≤ k + 1)
    (ha : height H a = k) (haL : a ≤ (F j)^[idx j] (⊤ : α)) (haL' : a ≤ (F a)^[idx a] (⊤ : α))
    (h10 : ¬ (F a)^[idx a] (⊤ : α) ≤ (F j)^[idx j] (⊤ : α))
    (hQJ : sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t T ≤ T} ≠ ⊤ →
      sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t T ≤ T} = J)
    (hgap : F t J ≤ J → ¬ a ≤ F t J ⊔ t) :
    sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t T ≤ T} = ⊤ := by
  by_contra hQ
  set Q := sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t T ≤ T} with hQdef
  have hQl : ∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ Q := fun q hq => le_sInf fun T hT => hT.1 q hq
  have hQp : F t Q ≤ Q := le_sInf fun T hT => ((F t).monotone (sInf_le hT)).trans hT.2
  have hQe : Q = J := hQJ hQ
  have hout : a ≤ F t Q ⊔ t :=
    hingeK_U hn ht hne (fun _ hA => land_capture_row htj le_rfl hA) (fun _ hA => land_capture_row hta le_rfl hA)
      hLj hLa ha hta haL haL' h10 (hQl j hjR) (hQl a haR) hQp
  rw [hQe] at hQp hout
  exact hgap hQp hout

/-- **HeadGapQ closes the head** (no QJ needed). If the head output at `Q_t` fails whenever `Q_t ≠ ⊤`, region HT at the
head `j → a` over `t` forces `Q_t = ⊤`. HeadGap at `J` plus QJ gives this hypothesis (`headGapQ_of_headGap`). -/
theorem Q_top_of_headGapQ {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (R : Set α) {t j a : α}
    (ht : height H t + 1 = k) (htj : t ≤ j) (hta : t ≤ a) (hjR : j ∈ R) (haR : a ∈ R)
    (hne : ∀ B, k + 1 < height H B → (F j)^[idx j] (⊤ : α) ≤ B →
      B ≤ hingeTop F t ((F j)^[idx j] (⊤ : α)) ((F a)^[idx a] (⊤ : α)) → ¬ F t B ≤ t)
    (hLj : height H ((F j)^[idx j] (⊤ : α)) = k + 1) (hLa : height H ((F a)^[idx a] (⊤ : α)) ≤ k + 1)
    (ha : height H a = k) (haL : a ≤ (F j)^[idx j] (⊤ : α)) (haL' : a ≤ (F a)^[idx a] (⊤ : α))
    (h10 : ¬ (F a)^[idx a] (⊤ : α) ≤ (F j)^[idx j] (⊤ : α))
    (hgapQ : sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t T ≤ T} ≠ ⊤ →
      ¬ a ≤ F t (sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t T ≤ T}) ⊔ t) :
    sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t T ≤ T} = ⊤ := by
  by_contra hQ
  set Q := sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t T ≤ T} with hQdef
  have hQl : ∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ Q := fun q hq => le_sInf fun T hT => hT.1 q hq
  have hQp : F t Q ≤ Q := le_sInf fun T hT => ((F t).monotone (sInf_le hT)).trans hT.2
  exact hgapQ hQ (hingeK_U hn ht hne (fun _ hA => land_capture_row htj le_rfl hA)
    (fun _ hA => land_capture_row hta le_rfl hA) hLj hLa ha hta haL haL' h10 (hQl j hjR) (hQl a haR) hQp)

/-- HeadGap at `J` and QJ give HeadGapQ. -/
theorem headGapQ_of_headGap (R : Set α) (L : α → α) {t a J : α}
    (hQJ : sInf {T | (∀ q ∈ R, L q ≤ T) ∧ F t T ≤ T} ≠ ⊤ → sInf {T | (∀ q ∈ R, L q ≤ T) ∧ F t T ≤ T} = J)
    (hgap : F t J ≤ J → ¬ a ≤ F t J ⊔ t) :
    sInf {T | (∀ q ∈ R, L q ≤ T) ∧ F t T ≤ T} ≠ ⊤ → ¬ a ≤ F t (sInf {T | (∀ q ∈ R, L q ≤ T) ∧ F t T ≤ T}) ⊔ t := by
  intro hne
  have hp : F t (sInf {T | (∀ q ∈ R, L q ≤ T) ∧ F t T ≤ T}) ≤ sInf {T | (∀ q ∈ R, L q ≤ T) ∧ F t T ≤ T} :=
    le_sInf fun T hT => ((F t).monotone (sInf_le hT)).trans hT.2
  rw [hQJ hne] at hp ⊢
  exact hgap hp

/-- **HeadGap gives the read rung.** With `R ⊆ S` and `t ∈ A`, region HT at the head `j → a` over `t`, QJ and HeadGap
at `t` give JointPrefixTop for `S` and `A`. -/
theorem jointPrefixTop_of_headGap {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (S R A : Set α) {t j a J : α}
    (hRS : R ⊆ S) (htA : t ∈ A)
    (ht : height H t + 1 = k) (htj : t ≤ j) (hta : t ≤ a) (hjR : j ∈ R) (haR : a ∈ R)
    (hne : ∀ B, k + 1 < height H B → (F j)^[idx j] (⊤ : α) ≤ B →
      B ≤ hingeTop F t ((F j)^[idx j] (⊤ : α)) ((F a)^[idx a] (⊤ : α)) → ¬ F t B ≤ t)
    (hLj : height H ((F j)^[idx j] (⊤ : α)) = k + 1) (hLa : height H ((F a)^[idx a] (⊤ : α)) ≤ k + 1)
    (ha : height H a = k) (haL : a ≤ (F j)^[idx j] (⊤ : α)) (haL' : a ≤ (F a)^[idx a] (⊤ : α))
    (h10 : ¬ (F a)^[idx a] (⊤ : α) ≤ (F j)^[idx j] (⊤ : α))
    (hQJ : sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t T ≤ T} ≠ ⊤ →
      sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t T ≤ T} = J)
    (hgap : F t J ≤ J → ¬ a ≤ F t J ⊔ t) :
    ∀ T, (∀ c ∈ S, (F c)^[idx c] (⊤ : α) ≤ T) → (∀ t' ∈ A, F t' T ≤ T) → T = ⊤ :=
  jointPrefixTop_of_Q_top (F := F) S R A (fun c => (F c)^[idx c] (⊤ : α)) hRS htA
    (Q_top_of_headGap hn idx R ht htj hta hjR haR hne hLj hLa ha haL haL' h10 hQJ hgap)

/-- **6-cycle payoff through HeadGap.** On the run `j₃₁ → a → j₁₂` over `t₁` of the 6-cycle triangle, FJ at `t₁` in the
tested form (`F t₁ J ⊔ t₁ ⊔ Π ≤ y`, `h y ≤ k + 1`, `Π = t₁ ⊔ t₂ ⊔ t₃`), QJ at `t₁` and region HT at the head give
JointPrefixTop. -/
theorem triangle6_jointPrefixTop_of_FJ {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (S R A : Set α)
    {t₁ t₂ t₃ j₃₁ a j₁₂ J : α} (hRS : R ⊆ S) (ht₁A : t₁ ∈ A)
    (h₁ : height H t₁ + 1 = k) (h₂ : height H t₂ + 1 = k) (h₃ : height H t₃ + 1 = k) (h31 : t₃ ≠ t₁) (h12 : t₁ ≠ t₂)
    (ht3j : t₃ ≤ j₃₁) (ht1j : t₁ ≤ j₃₁) (ht1a : t₁ ≤ a) (ht1j' : t₁ ≤ j₁₂) (ht2j' : t₂ ≤ j₁₂)
    (hjR : j₃₁ ∈ R) (haR : a ∈ R)
    (hne : ∀ B, k + 1 < height H B → (F j₃₁)^[idx j₃₁] (⊤ : α) ≤ B →
      B ≤ hingeTop F t₁ ((F j₃₁)^[idx j₃₁] (⊤ : α)) ((F a)^[idx a] (⊤ : α)) → ¬ F t₁ B ≤ t₁)
    (hLj : height H ((F j₃₁)^[idx j₃₁] (⊤ : α)) = k + 1) (hLa : height H ((F a)^[idx a] (⊤ : α)) ≤ k + 1)
    (hj : height H j₃₁ = k) (ha : height H a = k) (hj' : height H j₁₂ = k) (hja : j₃₁ ≠ a) (haj' : a ≠ j₁₂)
    (hjL : j₃₁ ≤ (F j₃₁)^[idx j₃₁] (⊤ : α)) (haL : a ≤ (F j₃₁)^[idx j₃₁] (⊤ : α))
    (haL' : a ≤ (F a)^[idx a] (⊤ : α)) (hj'L : j₁₂ ≤ (F a)^[idx a] (⊤ : α))
    (h10 : ¬ (F a)^[idx a] (⊤ : α) ≤ (F j₃₁)^[idx j₃₁] (⊤ : α))
    (hQJ : sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T} ≠ ⊤ →
      sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T} = J)
    (hFJ : F t₁ J ≤ J → ∃ y, F t₁ J ⊔ t₁ ⊔ (t₁ ⊔ t₂ ⊔ t₃) ≤ y ∧ height H y ≤ k + 1) :
    ∀ T, (∀ c ∈ S, (F c)^[idx c] (⊤ : α) ≤ T) → (∀ t' ∈ A, F t' T ≤ T) → T = ⊤ := by
  have hj31 : j₃₁ = t₃ ⊔ t₁ := junction_eq_sup hn h₃ h₁ h31 hj ht3j ht1j
  have hj12 : j₁₂ = t₁ ⊔ t₂ := junction_eq_sup hn h₁ h₂ h12 hj' ht1j' ht2j'
  have hgap : F t₁ J ≤ J → ¬ a ≤ F t₁ J ⊔ t₁ := by
    intro hp
    obtain ⟨y, hcap, hy⟩ := hFJ hp
    have hPy : t₁ ⊔ t₂ ⊔ t₃ ≤ y := le_sup_right.trans hcap
    have hjy : j₃₁ ≤ y := by
      rw [hj31]; exact sup_le (le_sup_right.trans hPy) ((le_sup_left.trans le_sup_left).trans hPy)
    have hj'y : j₁₂ ≤ y := by rw [hj12]; exact le_sup_left.trans hPy
    have hneL : (F a)^[idx a] (⊤ : α) ≠ (F j₃₁)^[idx j₃₁] (⊤ : α) := fun h => h10 (le_of_eq h)
    exact headGap_of_cap hn hj ha hj' hja haj' hjL haL hLj.le haL' hj'L hLa hneL (le_sup_left.trans hcap) hjy hj'y hy
  exact jointPrefixTop_of_headGap hn idx S R A hRS ht₁A h₁ ht1j ht1a hjR haR hne hLj hLa ha haL haL' h10 hQJ hgap

/-- **Junction capture** (the two-atom closure tool): at a row `x` above two points `t`, `t'`, a point `A` with
`A ≤ F t A ⊔ F t' A ⊔ c` and `c` below the landing of `x` lies below that landing (`land_capture_row` at `s = t ⊔ t'`).
One closure step that reads `F` at two atoms at once. -/
theorem junction_capture {x t t' c A : α} {i : ℕ} (ht : t ≤ x) (ht' : t' ≤ x) (hci : c ≤ (F x)^[i] (⊤ : α))
    (hA : A ≤ F t A ⊔ F t' A ⊔ c) : A ≤ (F x)^[i] (⊤ : α) := by
  have h1 : F t A ⊔ F t' A ≤ F (t ⊔ t') A := sup_le ((F.mono le_sup_left) A) ((F.mono le_sup_right) A)
  exact land_capture_row (sup_le ht ht') hci (hA.trans (sup_le_sup_right h1 c))

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.sup_prefixed_of_prefixed
#print axioms Mordor.OrbitHeight.headGap_of_cap
#print axioms Mordor.OrbitHeight.Q_top_of_headGap
#print axioms Mordor.OrbitHeight.jointPrefixTop_of_headGap
#print axioms Mordor.OrbitHeight.triangle6_jointPrefixTop_of_FJ
#print axioms Mordor.OrbitHeight.junction_capture
#print axioms Mordor.OrbitHeight.Q_top_of_headGapQ
#print axioms Mordor.OrbitHeight.headGapQ_of_headGap
