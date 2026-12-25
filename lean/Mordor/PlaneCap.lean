import Mordor.TwoAtom

/-!
# PlaneCap: the conditional payoff of the PlaneCap programme (brief run 55, §34.3z³⁹³)

Setting of `Mordor.OrbitHeight` (HingeRegion.lean, TwoAtom.lean): a complete lattice with no chain of length `H + 1`,
`height H`, and `F : α →o α →o α`.

* `two_rows_line_eq`: two distinct height-`k` points below a point `L` of height `≤ k + 1` and below a point `P` of
  height `≤ k + 1` force `L = P` (both are their join).
* `interior_row_not_le_plane`: an interior row `a` of a run `j → a → j'` (lines `Lj ∋ j, a` and `La ∋ a, j'`, both of
  height `≤ k + 1`, `La ≠ Lj`) is not below a point `Π` of height `≤ k + 1` that lies above both junctions.
* `planeCap_head_false` (the payoff): region HT on the hinge region of the head edge `j → a` over `t`, the two line
  closures, and the PlaneCap conclusion `F t Q ⊔ t ≤ Π` at an `F t`-prefixed `Q` above both lines, give `False`:
  `hingeK_U` (HingeRegion.lean) puts `a ≤ F t Q ⊔ t ≤ Π`, and `interior_row_not_le_plane` refutes that.
* `planeCap_head_false_land`: the same with landing lines `(F q)^[idx q] ⊤` (closures by `land_capture_row`) and
  `Q = sInf {T | (∀ q ∈ R, line q ≤ T) ∧ F t T ≤ T}` for a set `R` of rows containing `j` and `a` (with `R` the S-rows
  above `t`, this is `Q_t`).
* `triangle6_head_false`: the 6-cycle instance: junctions are joins of atoms (`junction_eq_sup`), so they lie below
  `Π = t₁ ⊔ t₂ ⊔ t₃`; PlaneCap at `t₁` in the tested form plus region HT at the head `j₃₁ → a` give `False`.
* `jointPrefixTop_of_Q_top`: `Q_t = ⊤` for one `t ∈ A` gives JointPrefixTop (the input of
  `hubPrefixTop_of_jointPrefixTop`, HingeRegion.lean).
* `triangle6_jointPrefixTop`: the dichotomy. PlaneCapQ at `t₁` (the cap whenever `Q_{t₁} ≠ ⊤`) and region HT at the
  head `j₃₁ → a` give JointPrefixTop for `S`: either `Q_{t₁} = ⊤`, or the cap holds and `triangle6_head_false` applies.

At `k = 2`, for the 6-cycle triangle `j₃₁ → a → j₁₂ → b → j₂₃ → c → j₃₁` with edge atoms `t₁, t₂, t₃`,
`Π = t₁ ⊔ t₂ ⊔ t₃` has height 3 and lies above every junction (`junction_eq_sup`), `Q = Q_{t₁}` lies above `J_{t₁}`,
hence above `λ_{j₃₁}` and `λ_a`, and is `F t₁`-prefixed. So PlaneCap at `t₁` together with region HT at the head
`j₃₁ → a` is contradictory: TriangleRegion(2) for the 6-cycle triangle follows from PlaneCap at one edge atom.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- Two distinct height-`k` points below two points of height `≤ k + 1` make those points equal (both are the join). -/
theorem two_rows_line_eq {H k : ℕ} (hn : NoChain α (H + 1)) {x y L P : α}
    (hx : height H x = k) (hy : height H y = k) (hxy : x ≠ y)
    (hxL : x ≤ L) (hyL : y ≤ L) (hL : height H L ≤ k + 1)
    (hxP : x ≤ P) (hyP : y ≤ P) (hP : height H P ≤ k + 1) : L = P := by
  have hlt : x < x ⊔ y := by
    refine lt_of_le_of_ne le_sup_left (fun h => hxy ?_)
    have hyx : y ≤ x := le_sup_right.trans h.symm.le
    exact (eq_of_le_of_height_ge hn hyx (by omega)).symm
  have hh := height_strictMono hn hlt
  have h1 : x ⊔ y = L := eq_of_le_of_height_ge hn (sup_le hxL hyL) (by omega)
  have h2 : x ⊔ y = P := eq_of_le_of_height_ge hn (sup_le hxP hyP) (by omega)
  rw [← h1, h2]

/-- **Interior row.** On a run `j → a → j'` the interior row `a` is not below a point `Pl` of height `≤ k + 1` that is
above both junctions: otherwise both lines equal `Pl`, against `La ≠ Lj`. -/
theorem interior_row_not_le_plane {H k : ℕ} (hn : NoChain α (H + 1)) {j a j' Lj La Pl : α}
    (hj : height H j = k) (ha : height H a = k) (hj' : height H j' = k) (hja : j ≠ a) (haj' : a ≠ j')
    (hjL : j ≤ Lj) (haL : a ≤ Lj) (hLj : height H Lj ≤ k + 1)
    (haL' : a ≤ La) (hj'L : j' ≤ La) (hLa : height H La ≤ k + 1) (hne : La ≠ Lj)
    (hjP : j ≤ Pl) (hj'P : j' ≤ Pl) (hP : height H Pl ≤ k + 1) : ¬ a ≤ Pl := by
  intro haP
  have e1 : Lj = Pl := two_rows_line_eq hn hj ha hja hjL haL hLj hjP haP hP
  have e2 : La = Pl := two_rows_line_eq hn ha hj' haj' haL' hj'L hLa haP hj'P hP
  exact hne (e2.trans e1.symm)

/-- **PlaneCap payoff.** Region HT on the hinge region of the head edge `j → a` over `t` (`hingeK_U`'s hypotheses with
`L₀ = Lj`, `L₁ = La`, `b = a`), an `F t`-prefixed `Q` above both lines, and the PlaneCap conclusion `F t Q ⊔ t ≤ Pl`
with `Pl` above both junctions and of height `≤ k + 1`, are contradictory. -/
theorem planeCap_head_false {H k : ℕ} (hn : NoChain α (H + 1)) {t j a j' Lj La Pl Q : α}
    (ht : height H t + 1 = k)
    (hne : ∀ B, k + 1 < height H B → Lj ≤ B → B ≤ hingeTop F t Lj La → ¬ F t B ≤ t)
    (hc₀ : ∀ A, A ≤ F t A ⊔ Lj → A ≤ Lj) (hc₁ : ∀ A, A ≤ F t A ⊔ La → A ≤ La)
    (hLj : height H Lj = k + 1) (hLa : height H La ≤ k + 1)
    (hj : height H j = k) (ha : height H a = k) (hj' : height H j' = k) (hja : j ≠ a) (haj' : a ≠ j')
    (hta : t ≤ a) (hjL : j ≤ Lj) (haL : a ≤ Lj) (haL' : a ≤ La) (hj'L : j' ≤ La) (h10 : ¬ La ≤ Lj)
    (hQ₀ : Lj ≤ Q) (hQ₁ : La ≤ Q) (hQp : F t Q ≤ Q)
    (hcap : F t Q ⊔ t ≤ Pl) (hjP : j ≤ Pl) (hj'P : j' ≤ Pl) (hP : height H Pl ≤ k + 1) : False := by
  have hout : a ≤ F t Q ⊔ t :=
    hingeK_U hn ht hne hc₀ hc₁ hLj hLa ha hta haL haL' h10 hQ₀ hQ₁ hQp
  have hneL : La ≠ Lj := fun h => h10 (le_of_eq h)
  exact interior_row_not_le_plane hn hj ha hj' hja haj' hjL haL hLj.le haL' hj'L hLa hneL hjP hj'P hP
    (hout.trans hcap)

/-- **PlaneCap payoff, landing form.** Lines are landings `(F q)^[idx q] ⊤`; the closures come from
`land_capture_row`; `Q` is the least `F t`-prefixed bound of the lines of a set `R` of rows (the S-rows above `t`)
containing the head row `j` and the interior row `a`. PlaneCap at `t` (`F t Q ⊔ t ≤ y`, `h y ≤ k + 1`, both junctions
below `y`) and region HT at the head edge `j → a` are contradictory. -/
theorem planeCap_head_false_land {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (R : Set α) {t j a j' y : α}
    (ht : height H t + 1 = k) (htj : t ≤ j) (hta : t ≤ a) (hjR : j ∈ R) (haR : a ∈ R)
    (hne : ∀ B, k + 1 < height H B → (F j)^[idx j] (⊤ : α) ≤ B →
      B ≤ hingeTop F t ((F j)^[idx j] (⊤ : α)) ((F a)^[idx a] (⊤ : α)) → ¬ F t B ≤ t)
    (hLj : height H ((F j)^[idx j] (⊤ : α)) = k + 1) (hLa : height H ((F a)^[idx a] (⊤ : α)) ≤ k + 1)
    (hj : height H j = k) (ha : height H a = k) (hj' : height H j' = k) (hja : j ≠ a) (haj' : a ≠ j')
    (hjL : j ≤ (F j)^[idx j] (⊤ : α)) (haL : a ≤ (F j)^[idx j] (⊤ : α))
    (haL' : a ≤ (F a)^[idx a] (⊤ : α)) (hj'L : j' ≤ (F a)^[idx a] (⊤ : α))
    (h10 : ¬ (F a)^[idx a] (⊤ : α) ≤ (F j)^[idx j] (⊤ : α))
    (hcap : F t (sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t T ≤ T}) ⊔ t ≤ y)
    (hjy : j ≤ y) (hj'y : j' ≤ y) (hy : height H y ≤ k + 1) : False := by
  set Q := sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t T ≤ T} with hQdef
  have hQl : ∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ Q := fun q hq => le_sInf fun T hT => hT.1 q hq
  have hQp : F t Q ≤ Q := le_sInf fun T hT => ((F t).monotone (sInf_le hT)).trans hT.2
  exact planeCap_head_false (F := F) hn ht hne (fun _ hA => land_capture_row htj le_rfl hA)
    (fun _ hA => land_capture_row hta le_rfl hA) hLj hLa hj ha hj' hja haj' hta hjL haL haL' hj'L h10
    (hQl j hjR) (hQl a haR) hQp hcap hjy hj'y hy

/-- **6-cycle triangle, conditional on PlaneCap at `t₁`.** Run 1 of the 6-cycle `j₃₁ → a → j₁₂ → ⋯` has edge atom `t₁`;
the junctions lie above two distinct atoms each, so they are joins of atoms (`junction_eq_sup`) and lie below
`Π = t₁ ⊔ t₂ ⊔ t₃`. PlaneCap at `t₁` in the tested form (`F t₁ Q ⊔ t₁ ⊔ Π ≤ y` with `h y ≤ k + 1`, `Q = Q_{t₁}` for
`R` the S-rows above `t₁`) and region HT at the head edge `j₃₁ → a` are contradictory. -/
theorem triangle6_head_false {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (R : Set α)
    {t₁ t₂ t₃ j₃₁ a j₁₂ y : α}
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
    (hcap : F t₁ (sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T}) ⊔ t₁ ⊔ (t₁ ⊔ t₂ ⊔ t₃) ≤ y)
    (hy : height H y ≤ k + 1) : False := by
  have hPy : t₁ ⊔ t₂ ⊔ t₃ ≤ y := le_sup_right.trans hcap
  have hj31 : j₃₁ = t₃ ⊔ t₁ := junction_eq_sup hn h₃ h₁ h31 hj ht3j ht1j
  have hj12 : j₁₂ = t₁ ⊔ t₂ := junction_eq_sup hn h₁ h₂ h12 hj' ht1j' ht2j'
  have hjy : j₃₁ ≤ y := by
    rw [hj31]; exact sup_le (le_sup_right.trans hPy) ((le_sup_left.trans le_sup_left).trans hPy)
  have hj'y : j₁₂ ≤ y := by
    rw [hj12]; exact le_sup_left.trans hPy
  exact planeCap_head_false_land (F := F) hn idx R h₁ ht1j ht1a hjR haR hne hLj hLa hj ha hj' hja haj' hjL haL
    haL' hj'L h10 (le_sup_left.trans hcap) hjy hj'y hy

/-- **Dichotomy, first half.** If the least `F t`-prefixed bound `Q_t` of the lines of `R ⊆ S` is `⊤` for one `t ∈ A`,
then JointPrefixTop holds for `S` and `A` (the hypothesis of `hubPrefixTop_of_jointPrefixTop`). -/
theorem jointPrefixTop_of_Q_top (S R A : Set α) (L : α → α) {t : α} (hRS : R ⊆ S) (htA : t ∈ A)
    (hQ : sInf {T | (∀ q ∈ R, L q ≤ T) ∧ F t T ≤ T} = ⊤) :
    ∀ T, (∀ c ∈ S, L c ≤ T) → (∀ t' ∈ A, F t' T ≤ T) → T = ⊤ := by
  intro T hT hA
  have h : sInf {T | (∀ q ∈ R, L q ≤ T) ∧ F t T ≤ T} ≤ T := sInf_le ⟨fun q hq => hT q (hRS hq), hA t htA⟩
  rw [hQ] at h
  exact top_le_iff.mp h

/-- **6-cycle triangle, conditional on PlaneCapQ at `t₁`.** If PlaneCap holds at `t₁` whenever `Q_{t₁} ≠ ⊤`, then
region HT at the head `j₃₁ → a` forces JointPrefixTop for `S` (with `R ⊆ S` the S-rows above `t₁`, `t₁ ∈ A`), hence
HubPrefixTop by `hubPrefixTop_of_jointPrefixTop` when `A` lies below `u`. -/
theorem triangle6_jointPrefixTop {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (S R A : Set α)
    {t₁ t₂ t₃ j₃₁ a j₁₂ : α} (hRS : R ⊆ S) (ht₁A : t₁ ∈ A)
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
    (hcapQ : sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T} ≠ ⊤ →
      ∃ y, F t₁ (sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T}) ⊔ t₁ ⊔ (t₁ ⊔ t₂ ⊔ t₃) ≤ y ∧
        height H y ≤ k + 1) :
    ∀ T, (∀ c ∈ S, (F c)^[idx c] (⊤ : α) ≤ T) → (∀ t' ∈ A, F t' T ≤ T) → T = ⊤ := by
  by_cases hQ : sInf {T | (∀ q ∈ R, (F q)^[idx q] (⊤ : α) ≤ T) ∧ F t₁ T ≤ T} = ⊤
  · exact jointPrefixTop_of_Q_top (F := F) S R A (fun c => (F c)^[idx c] (⊤ : α)) hRS ht₁A hQ
  · obtain ⟨y, hcap, hy⟩ := hcapQ hQ
    exact (triangle6_head_false (F := F) hn idx R h₁ h₂ h₃ h31 h12 ht3j ht1j ht1a ht1j' ht2j' hjR haR hne hLj hLa
      hj ha hj' hja haj' hjL haL haL' hj'L h10 hcap hy).elim

/-- **CarriedCap split (§34.3z³⁹⁴).** PlaneCapQ at `t` (the cap at `Q_t` whenever `Q_t ≠ ⊤`) follows from (a) `Q_t ≠ ⊤ → Q_t = J`
and (b) `F t J ≤ J → F t J ⊔ t ⊔ Π` lies below a point of height `≤ k + 1`: `Q_t` is `F t`-prefixed, so (a) makes `J`
prefixed and (b) applies at `Q_t = J`. -/
theorem planeCapQ_of_split {H k : ℕ} (R : Set α) (L : α → α) {t J Pl : α}
    (hQJ : sInf {T | (∀ q ∈ R, L q ≤ T) ∧ F t T ≤ T} ≠ ⊤ → sInf {T | (∀ q ∈ R, L q ≤ T) ∧ F t T ≤ T} = J)
    (hFJ : F t J ≤ J → ∃ y, F t J ⊔ t ⊔ Pl ≤ y ∧ height H y ≤ k + 1) :
    sInf {T | (∀ q ∈ R, L q ≤ T) ∧ F t T ≤ T} ≠ ⊤ →
      ∃ y, F t (sInf {T | (∀ q ∈ R, L q ≤ T) ∧ F t T ≤ T}) ⊔ t ⊔ Pl ≤ y ∧ height H y ≤ k + 1 := by
  intro hne
  have hp : F t (sInf {T | (∀ q ∈ R, L q ≤ T) ∧ F t T ≤ T}) ≤ sInf {T | (∀ q ∈ R, L q ≤ T) ∧ F t T ≤ T} :=
    le_sInf fun T hT => ((F t).monotone (sInf_le hT)).trans hT.2
  rw [hQJ hne] at hp ⊢
  exact hFJ hp

end Mordor.OrbitHeight
