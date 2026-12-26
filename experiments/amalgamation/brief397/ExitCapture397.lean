import Mordor.HeadGap

/-!
# Exit-junction capture (brief run 57)

Setting of `Mordor.OrbitHeight` (HingeRegion.lean, TwoAtom.lean, PlaneCap.lean, HeadGap.lean).

On the run `j₃₁ → a → j₁₂` over `t₁` of the 6-cycle triangle, with exit junction `j₁₂ ≥ t₁, t₂` and next junction
`j₂₃ ≥ t₂, t₃` (`j₃₁ ≥ t₃, t₁`):

* `headGap_of_nextOut` (pure order theory): if `Q ≤ F t₁ Q ⊔ L₃₁ ⊔ L_a ⊔ λ₁₂` (true for the least `F t₁`-prefixed bound
  of the three lines over `t₁`), the next atom's carried output holds AT `Q` (`j₂₃ ≤ F t₂ Q ⊔ t₂`), and `L_a ≰ λ₁₂`,
  then the head output at `Q` fails: `¬ a ≤ F t₁ Q ⊔ t₁`. One `junction_capture` step at `j₁₂`; no input at `t₁`.
* `headGapQ_of_nextOutQ`: the same with `Q = Q_{t₁}` (`sInf` form), the lines `L₃₁ = j₃₁ ⊔ a`, `L_a = a ⊔ j₁₂` derived from
  heights and the junction `j₃₁ = t₃ ⊔ t₁` from `junction_eq_sup`: HeadGapQ(t₁) ⟸ NextOutQ (the next atom's output at
  `Q_{t₁}` whenever `Q_{t₁} ≠ ⊤`).
* `headGapQ_of_QJ_nextOutJ`: QJ at `t₁`, `J` `F t₂`-prefixed and the next atom's output at `J` give HeadGapQ(t₁) (no
  input at `t₁`'s own edges).
* `jointPrefixTop_of_nextOutQ`: region HT at the head `j₃₁ → a` over `t₁` and NextOutQ give JointPrefixTop.
* `jointPrefixTop_of_QJ_region`: head HT at `t₁`, carried region HT at the next atom `t₂`, QJ at `t₁` and `F t₂ J ≤ J`
  give JointPrefixTop (the next output at `J` by `hingeK_U`): the payoff of SomeQJP.
* `someQJP_of_pairHigh`: PairHigh at the three atoms (one of each two consecutive atoms has `Q ∈ {J, ⊤}`) gives SomeQJP.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **Exit-junction capture, abstract form.** -/
theorem headGap_of_nextOut {t₁ t₂ t₃ j₃₁ a j₁₂ j₂₃ L₃₁ La Q : α} {i : ℕ}
    (hQ : Q ≤ F t₁ Q ⊔ (L₃₁ ⊔ La ⊔ (F j₁₂)^[i] (⊤ : α)))
    (hL₃₁ : L₃₁ ≤ j₃₁ ⊔ a) (hj₃₁ : j₃₁ ≤ t₃ ⊔ t₁) (hLa : La ≤ a ⊔ j₁₂) (hLaQ : La ≤ Q)
    (ht₁ : t₁ ≤ j₁₂) (ht₂ : t₂ ≤ j₁₂) (hj₁₂L : j₁₂ ≤ (F j₁₂)^[i] (⊤ : α))
    (ht₃ : t₃ ≤ j₂₃) (hout : j₂₃ ≤ F t₂ Q ⊔ t₂) (hne : ¬ La ≤ (F j₁₂)^[i] (⊤ : α)) :
    ¬ a ≤ F t₁ Q ⊔ t₁ := by
  intro ha
  set L := (F j₁₂)^[i] (⊤ : α)
  set c := F t₁ Q ⊔ F t₂ Q ⊔ L with hc
  have ht₁c : t₁ ≤ c := (ht₁.trans hj₁₂L).trans le_sup_right
  have ht₂c : t₂ ≤ c := (ht₂.trans hj₁₂L).trans le_sup_right
  have hj₁₂c : j₁₂ ≤ c := hj₁₂L.trans le_sup_right
  have hac : a ≤ c := ha.trans (sup_le (le_sup_left.trans le_sup_left) ht₁c)
  have ht₃c : t₃ ≤ c := (ht₃.trans hout).trans (sup_le ((le_sup_right : F t₂ Q ≤ F t₁ Q ⊔ F t₂ Q).trans le_sup_left) ht₂c)
  have hj₃₁c : j₃₁ ≤ c := hj₃₁.trans (sup_le ht₃c ht₁c)
  have hL₃₁c : L₃₁ ≤ c := hL₃₁.trans (sup_le hj₃₁c hac)
  have hLac : La ≤ c := hLa.trans (sup_le hac hj₁₂c)
  have hQc : Q ≤ F t₁ Q ⊔ F t₂ Q ⊔ L := by
    refine hQ.trans (sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le hL₃₁c hLac) le_sup_right))
  have hQL : Q ≤ L := junction_capture ht₁ ht₂ le_rfl hQc
  exact hne (hLaQ.trans hQL)

/-- A height-`k + 1` point above two distinct height-`k` points is their join (the line of an edge). -/
theorem line_eq_join {H k : ℕ} (hn : NoChain α (H + 1)) {x y L : α} (hx : height H x = k) (hy : height H y = k)
    (hxy : x ≠ y) (hxL : x ≤ L) (hyL : y ≤ L) (hL : height H L ≤ k + 1) : L = x ⊔ y := by
  have hlt : x < x ⊔ y := by
    refine lt_of_le_of_ne le_sup_left (fun h => hxy ?_)
    have hyx : y ≤ x := le_sup_right.trans h.symm.le
    exact (eq_of_le_of_height_ge hn hyx (by omega)).symm
  have hh := height_strictMono hn hlt
  exact (eq_of_le_of_height_ge hn (sup_le hxL hyL) (by omega)).symm

/-- **HeadGapQ from the next atom's output at `Q_{t₁}`.** `R` is a set of rows containing `j₃₁, a, j₁₂` whose lines
`(F q)^[idx q] ⊤` are all below `L₃₁ ⊔ L_a ⊔ λ₁₂` (on the 6-cycle, `R` = the S-rows above `t₁`). -/
theorem headGapQ_of_nextOutQ {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (R : Set α)
    {t₁ t₂ t₃ j₃₁ a j₁₂ j₂₃ : α}
    (h₁ : height H t₁ + 1 = k) (h₃ : height H t₃ + 1 = k) (h31 : t₃ ≠ t₁)
    (hj : height H j₃₁ = k) (ha : height H a = k) (hj' : height H j₁₂ = k) (hja : j₃₁ ≠ a) (haj' : a ≠ j₁₂)
    (ht3j : t₃ ≤ j₃₁) (ht1j : t₁ ≤ j₃₁) (ht1j' : t₁ ≤ j₁₂) (ht2j' : t₂ ≤ j₁₂) (ht3j'' : t₃ ≤ j₂₃)
    (hjR : j₃₁ ∈ R) (haR : a ∈ R) (hj'R : j₁₂ ∈ R)
    (hR : ∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤
      (F j₃₁)^[idx j₃₁] (⊤ : α) ⊔ (F a)^[idx a] (⊤ : α) ⊔ (F j₁₂)^[idx j₁₂] (⊤ : α))
    (hjL : j₃₁ ≤ (F j₃₁)^[idx j₃₁] (⊤ : α)) (haL : a ≤ (F j₃₁)^[idx j₃₁] (⊤ : α))
    (hLj : height H ((F j₃₁)^[idx j₃₁] (⊤ : α)) ≤ k + 1)
    (haL' : a ≤ (F a)^[idx a] (⊤ : α)) (hj'L : j₁₂ ≤ (F a)^[idx a] (⊤ : α))
    (hLa : height H ((F a)^[idx a] (⊤ : α)) ≤ k + 1)
    (hj'L' : j₁₂ ≤ (F j₁₂)^[idx j₁₂] (⊤ : α))
    (h10 : ¬ (F a)^[idx a] (⊤ : α) ≤ (F j₁₂)^[idx j₁₂] (⊤ : α))
    (hout : sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T} ≠ ⊤ →
      j₂₃ ≤ F t₂ (sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T}) ⊔ t₂) :
    sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T} ≠ ⊤ →
      ¬ a ≤ F t₁ (sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T}) ⊔ t₁ := by
  intro hQne
  set Q := sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T} with hQdef
  set L₃₁ := (F j₃₁)^[idx j₃₁] (⊤ : α)
  set La := (F a)^[idx a] (⊤ : α)
  set L₁₂ := (F j₁₂)^[idx j₁₂] (⊤ : α)
  have hQl : ∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ Q := fun q hq => le_sInf fun T hT => hT.1 q hq
  have hQp : F t₁ Q ≤ Q := le_sInf fun T hT => ((F t₁).monotone (sInf_le hT)).trans hT.2
  -- `Q` is the least prefixed bound, so `Q ≤ F t₁ Q ⊔ (L₃₁ ⊔ La ⊔ L₁₂)`
  have hEQ : F t₁ Q ⊔ (L₃₁ ⊔ La ⊔ L₁₂) ≤ Q :=
    sup_le hQp (sup_le (sup_le (hQl j₃₁ hjR) (hQl a haR)) (hQl j₁₂ hj'R))
  have hQ : Q ≤ F t₁ Q ⊔ (L₃₁ ⊔ La ⊔ L₁₂) :=
    sInf_le ⟨fun q hq => (hR q hq).trans le_sup_right, ((F t₁).monotone hEQ).trans le_sup_left⟩
  have e31 : L₃₁ = j₃₁ ⊔ a := line_eq_join hn hj ha hja hjL haL hLj
  have ea : La = a ⊔ j₁₂ := line_eq_join hn ha hj' haj' haL' hj'L hLa
  have ej : j₃₁ = t₃ ⊔ t₁ := junction_eq_sup hn h₃ h₁ h31 hj ht3j ht1j
  exact headGap_of_nextOut (i := idx j₁₂) hQ e31.le ej.le ea.le (hQl a haR) ht1j' ht2j' hj'L' ht3j'' (hout hQne) h10

/-- **QJ and the next atom's output at `J`** give HeadGapQ at `t₁` (no input at `t₁`'s own edges). -/
theorem headGapQ_of_QJ_nextOutJ {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (R : Set α)
    {t₁ t₂ t₃ j₃₁ a j₁₂ j₂₃ J : α}
    (h₁ : height H t₁ + 1 = k) (h₃ : height H t₃ + 1 = k) (h31 : t₃ ≠ t₁)
    (hj : height H j₃₁ = k) (ha : height H a = k) (hj' : height H j₁₂ = k) (hja : j₃₁ ≠ a) (haj' : a ≠ j₁₂)
    (ht3j : t₃ ≤ j₃₁) (ht1j : t₁ ≤ j₃₁) (ht1j' : t₁ ≤ j₁₂) (ht2j' : t₂ ≤ j₁₂) (ht3j'' : t₃ ≤ j₂₃)
    (hjR : j₃₁ ∈ R) (haR : a ∈ R) (hj'R : j₁₂ ∈ R)
    (hR : ∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤
      (F j₃₁)^[idx j₃₁] (⊤ : α) ⊔ (F a)^[idx a] (⊤ : α) ⊔ (F j₁₂)^[idx j₁₂] (⊤ : α))
    (hjL : j₃₁ ≤ (F j₃₁)^[idx j₃₁] (⊤ : α)) (haL : a ≤ (F j₃₁)^[idx j₃₁] (⊤ : α))
    (hLj : height H ((F j₃₁)^[idx j₃₁] (⊤ : α)) ≤ k + 1)
    (haL' : a ≤ (F a)^[idx a] (⊤ : α)) (hj'L : j₁₂ ≤ (F a)^[idx a] (⊤ : α))
    (hLa : height H ((F a)^[idx a] (⊤ : α)) ≤ k + 1)
    (hj'L' : j₁₂ ≤ (F j₁₂)^[idx j₁₂] (⊤ : α))
    (h10 : ¬ (F a)^[idx a] (⊤ : α) ≤ (F j₁₂)^[idx j₁₂] (⊤ : α))
    (hQJ : sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T} ≠ ⊤ →
      sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T} = J)
    (hJ2 : F t₂ J ≤ J → j₂₃ ≤ F t₂ J ⊔ t₂) (hJp : F t₂ J ≤ J) :
    sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T} ≠ ⊤ →
      ¬ a ≤ F t₁ (sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T}) ⊔ t₁ :=
  headGapQ_of_nextOutQ hn idx R h₁ h₃ h31 hj ha hj' hja haj' ht3j ht1j ht1j' ht2j' ht3j'' hjR haR hj'R hR hjL haL
    hLj haL' hj'L hLa hj'L' h10 (fun hne => by rw [hQJ hne]; exact hJ2 hJp)

/-- **Payoff.** Region HT at the head `j₃₁ → a` over `t₁` and NextOutQ (the next atom's carried output at `Q_{t₁}`
whenever `Q_{t₁} ≠ ⊤`) give JointPrefixTop for `S ⊇ R` and `A ∋ t₁`. -/
theorem jointPrefixTop_of_nextOutQ {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (S R A : Set α)
    {t₁ t₂ t₃ j₃₁ a j₁₂ j₂₃ : α} (hRS : R ⊆ S) (ht₁A : t₁ ∈ A)
    (h₁ : height H t₁ + 1 = k) (h₃ : height H t₃ + 1 = k) (h31 : t₃ ≠ t₁)
    (hj : height H j₃₁ = k) (ha : height H a = k) (hj' : height H j₁₂ = k) (hja : j₃₁ ≠ a) (haj' : a ≠ j₁₂)
    (ht3j : t₃ ≤ j₃₁) (ht1j : t₁ ≤ j₃₁) (ht1a : t₁ ≤ a) (ht1j' : t₁ ≤ j₁₂) (ht2j' : t₂ ≤ j₁₂) (ht3j'' : t₃ ≤ j₂₃)
    (hjR : j₃₁ ∈ R) (haR : a ∈ R) (hj'R : j₁₂ ∈ R)
    (hR : ∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤
      (F j₃₁)^[idx j₃₁] (⊤ : α) ⊔ (F a)^[idx a] (⊤ : α) ⊔ (F j₁₂)^[idx j₁₂] (⊤ : α))
    (hne : ∀ B, k + 1 < height H B → (F j₃₁)^[idx j₃₁] (⊤ : α) ≤ B →
      B ≤ hingeTop F t₁ ((F j₃₁)^[idx j₃₁] (⊤ : α)) ((F a)^[idx a] (⊤ : α)) → ¬ F t₁ B ≤ t₁)
    (hjL : j₃₁ ≤ (F j₃₁)^[idx j₃₁] (⊤ : α)) (haL : a ≤ (F j₃₁)^[idx j₃₁] (⊤ : α))
    (hLjE : height H ((F j₃₁)^[idx j₃₁] (⊤ : α)) = k + 1)
    (haL' : a ≤ (F a)^[idx a] (⊤ : α)) (hj'L : j₁₂ ≤ (F a)^[idx a] (⊤ : α))
    (hLa : height H ((F a)^[idx a] (⊤ : α)) ≤ k + 1)
    (hj'L' : j₁₂ ≤ (F j₁₂)^[idx j₁₂] (⊤ : α))
    (h10 : ¬ (F a)^[idx a] (⊤ : α) ≤ (F j₃₁)^[idx j₃₁] (⊤ : α))
    (h10' : ¬ (F a)^[idx a] (⊤ : α) ≤ (F j₁₂)^[idx j₁₂] (⊤ : α))
    (hout : sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T} ≠ ⊤ →
      j₂₃ ≤ F t₂ (sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T}) ⊔ t₂) :
    ∀ T, (∀ c ∈ S, (F c)^[idx c] (⊤ : α) ≤ T) → (∀ t' ∈ A, F t' T ≤ T) → T = ⊤ :=
  jointPrefixTop_of_Q_top (F := F) S R A (fun c => (F c)^[idx c] (⊤ : α)) hRS ht₁A
    (Q_top_of_headGapQ hn idx R h₁ ht1j ht1a hjR haR hne hLjE hLa ha haL haL' h10
      (headGapQ_of_nextOutQ hn idx R h₁ h₃ h31 hj ha hj' hja haj' ht3j ht1j ht1j' ht2j' ht3j'' hjR haR hj'R hR hjL
        haL hLjE.le haL' hj'L hLa hj'L' h10' hout))

/-- **SomeQJP payoff (lead programme of brief run 57).** On the run `j₃₁ → a → j₁₂` over `t₁`: region HT at the head
`j₃₁ → a` over `t₁`, region HT at the next atom's carried edge `b → j₂₃` over `t₂` (with the line captures `hc₀, hc₁`
that `hingeK_U` needs), `QJ` at `t₁` (`Q_{t₁} ≠ ⊤ → Q_{t₁} = J`), `J` above both lines of `b → j₂₃` and
`F t₂`-prefixed give JointPrefixTop. The next atom's output at `J` comes from `hingeK_U`. -/
theorem jointPrefixTop_of_QJ_region {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (S R A : Set α)
    {t₁ t₂ t₃ j₃₁ a j₁₂ b j₂₃ J : α} (hRS : R ⊆ S) (ht₁A : t₁ ∈ A)
    (h₁ : height H t₁ + 1 = k) (h₂ : height H t₂ + 1 = k) (h₃ : height H t₃ + 1 = k) (h31 : t₃ ≠ t₁)
    (hj : height H j₃₁ = k) (ha : height H a = k) (hj' : height H j₁₂ = k) (hja : j₃₁ ≠ a) (haj' : a ≠ j₁₂)
    (ht3j : t₃ ≤ j₃₁) (ht1j : t₁ ≤ j₃₁) (ht1a : t₁ ≤ a) (ht1j' : t₁ ≤ j₁₂) (ht2j' : t₂ ≤ j₁₂) (ht3j'' : t₃ ≤ j₂₃)
    (hjR : j₃₁ ∈ R) (haR : a ∈ R) (hj'R : j₁₂ ∈ R)
    (hR : ∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤
      (F j₃₁)^[idx j₃₁] (⊤ : α) ⊔ (F a)^[idx a] (⊤ : α) ⊔ (F j₁₂)^[idx j₁₂] (⊤ : α))
    (hne : ∀ B, k + 1 < height H B → (F j₃₁)^[idx j₃₁] (⊤ : α) ≤ B →
      B ≤ hingeTop F t₁ ((F j₃₁)^[idx j₃₁] (⊤ : α)) ((F a)^[idx a] (⊤ : α)) → ¬ F t₁ B ≤ t₁)
    (hjL : j₃₁ ≤ (F j₃₁)^[idx j₃₁] (⊤ : α)) (haL : a ≤ (F j₃₁)^[idx j₃₁] (⊤ : α))
    (hLjE : height H ((F j₃₁)^[idx j₃₁] (⊤ : α)) = k + 1)
    (haL' : a ≤ (F a)^[idx a] (⊤ : α)) (hj'L : j₁₂ ≤ (F a)^[idx a] (⊤ : α))
    (hLa : height H ((F a)^[idx a] (⊤ : α)) ≤ k + 1)
    (hj'L' : j₁₂ ≤ (F j₁₂)^[idx j₁₂] (⊤ : α))
    (h10 : ¬ (F a)^[idx a] (⊤ : α) ≤ (F j₃₁)^[idx j₃₁] (⊤ : α))
    (h10' : ¬ (F a)^[idx a] (⊤ : α) ≤ (F j₁₂)^[idx j₁₂] (⊤ : α))
    -- the next atom's carried edge `b → j₂₃` over `t₂`, region HT there
    (hne₂ : ∀ B, k + 1 < height H B → (F b)^[idx b] (⊤ : α) ≤ B →
      B ≤ hingeTop F t₂ ((F b)^[idx b] (⊤ : α)) ((F j₂₃)^[idx j₂₃] (⊤ : α)) → ¬ F t₂ B ≤ t₂)
    (hc₀ : ∀ X, X ≤ F t₂ X ⊔ (F b)^[idx b] (⊤ : α) → X ≤ (F b)^[idx b] (⊤ : α))
    (hc₁ : ∀ X, X ≤ F t₂ X ⊔ (F j₂₃)^[idx j₂₃] (⊤ : α) → X ≤ (F j₂₃)^[idx j₂₃] (⊤ : α))
    (hLb : height H ((F b)^[idx b] (⊤ : α)) = k + 1) (hL23 : height H ((F j₂₃)^[idx j₂₃] (⊤ : α)) ≤ k + 1)
    (hj23 : height H j₂₃ = k) (ht2j23 : t₂ ≤ j₂₃) (hj23b : j₂₃ ≤ (F b)^[idx b] (⊤ : α))
    (hj23L : j₂₃ ≤ (F j₂₃)^[idx j₂₃] (⊤ : α)) (h10₂ : ¬ (F j₂₃)^[idx j₂₃] (⊤ : α) ≤ (F b)^[idx b] (⊤ : α))
    -- QJ at `t₁`, `J` above the next atom's lines and `F t₂`-prefixed
    (hQJ : sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T} ≠ ⊤ →
      sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T} = J)
    (hJb : (F b)^[idx b] (⊤ : α) ≤ J) (hJ23 : (F j₂₃)^[idx j₂₃] (⊤ : α) ≤ J) (hJp : F t₂ J ≤ J) :
    ∀ T, (∀ c ∈ S, (F c)^[idx c] (⊤ : α) ≤ T) → (∀ t' ∈ A, F t' T ≤ T) → T = ⊤ :=
  jointPrefixTop_of_nextOutQ hn idx S R A hRS ht₁A h₁ h₃ h31 hj ha hj' hja haj' ht3j ht1j ht1a ht1j' ht2j' ht3j''
    hjR haR hj'R hR hne hjL haL hLjE haL' hj'L hLa hj'L' h10 h10'
    (fun hQne => by
      rw [hQJ hQne]
      exact hingeK_U hn h₂ hne₂ hc₀ hc₁ hLb hL23 hj23 ht2j23 hj23b hj23L h10₂ hJb hJ23 hJp)

/-- **PairHigh ⟹ SomeQJP (bookkeeping).** Write `high Q` for `Q = J ∨ Q = ⊤`. If of each two consecutive atoms of the
triangle `t₁ → t₂ → t₃ → t₁` one is high (PairHigh at the three atoms), and each `Q_i` is `F t_i`-prefixed, then some
atom `t_i` has `Q_i = ⊤`, or `Q_i = J` with `J` prefixed for the next atom `t_{i+1}` (SomeQJP). -/
theorem someQJP_of_pairHigh {t₁ t₂ t₃ Q₁ Q₂ Q₃ J : α}
    (hp₁ : F t₁ Q₁ ≤ Q₁) (hp₂ : F t₂ Q₂ ≤ Q₂) (hp₃ : F t₃ Q₃ ≤ Q₃)
    (h12 : (Q₁ = J ∨ Q₁ = ⊤) ∨ (Q₂ = J ∨ Q₂ = ⊤))
    (h23 : (Q₂ = J ∨ Q₂ = ⊤) ∨ (Q₃ = J ∨ Q₃ = ⊤))
    (h31 : (Q₃ = J ∨ Q₃ = ⊤) ∨ (Q₁ = J ∨ Q₁ = ⊤)) :
    (Q₁ = ⊤ ∨ (Q₁ = J ∧ F t₂ J ≤ J)) ∨ (Q₂ = ⊤ ∨ (Q₂ = J ∧ F t₃ J ≤ J)) ∨
      (Q₃ = ⊤ ∨ (Q₃ = J ∧ F t₁ J ≤ J)) := by
  by_cases e₁ : Q₁ = ⊤
  · exact Or.inl (Or.inl e₁)
  by_cases e₂ : Q₂ = ⊤
  · exact Or.inr (Or.inl (Or.inl e₂))
  by_cases e₃ : Q₃ = ⊤
  · exact Or.inr (Or.inr (Or.inl e₃))
  have a₁₂ : Q₁ = J ∨ Q₂ = J := by
    rcases h12 with (h | h) | (h | h)
    · exact Or.inl h
    · exact absurd h e₁
    · exact Or.inr h
    · exact absurd h e₂
  have a₂₃ : Q₂ = J ∨ Q₃ = J := by
    rcases h23 with (h | h) | (h | h)
    · exact Or.inl h
    · exact absurd h e₂
    · exact Or.inr h
    · exact absurd h e₃
  have a₃₁ : Q₃ = J ∨ Q₁ = J := by
    rcases h31 with (h | h) | (h | h)
    · exact Or.inl h
    · exact absurd h e₃
    · exact Or.inr h
    · exact absurd h e₁
  rcases a₁₂ with q₁ | q₂
  · rcases a₂₃ with q₂ | q₃
    · exact Or.inl (Or.inr ⟨q₁, by rw [← q₂]; exact hp₂⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨q₃, by rw [← q₁]; exact hp₁⟩))
  · rcases a₃₁ with q₃ | q₁
    · exact Or.inr (Or.inl (Or.inr ⟨q₂, by rw [← q₃]; exact hp₃⟩))
    · exact Or.inl (Or.inr ⟨q₁, by rw [← q₂]; exact hp₂⟩)

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.headGap_of_nextOut
#print axioms Mordor.OrbitHeight.line_eq_join
#print axioms Mordor.OrbitHeight.headGapQ_of_nextOutQ
#print axioms Mordor.OrbitHeight.headGapQ_of_QJ_nextOutJ
#print axioms Mordor.OrbitHeight.jointPrefixTop_of_nextOutQ
#print axioms Mordor.OrbitHeight.jointPrefixTop_of_QJ_region
#print axioms Mordor.OrbitHeight.someQJP_of_pairHigh
