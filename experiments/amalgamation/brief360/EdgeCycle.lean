import Mordor.MeetCycleMin

/-!
# EdgeCycle: depth split of C1, the level-`k` pendant, and the line-image dichotomy (brief run 43)

Setting of `TightCycle.lean` / `MeetCycleMin.lean`.  The DEPTH of a chordless cycle `C` of height-`k` rows is
`k − h(⨅ C)`.  Depth 1 is `noCycleK_cover`.  Exact per-configuration runs (brief run 43, edge.py): at depth 2 HT at the
meet AND at the edge meets `c ⊓ e` excludes every open configuration (k = 2: 89/89; k = 3: 22/22), HT at the meet
alone (MCcK) or at the edge meets alone does not; at depth 3 (k = 3, meet `⊥`) even HT at EVERY element of height
`≤ k` does not (cex/b43_lmcc_k3_h6.json): `LMCcK` is false at k = 3.

* `EdgeMCcK` (def, CONJECTURAL): no minimal successor-closed set of height-`k` rows of depth `≤ 2` has HT at its meet
  and at every edge meet `c ⊓ e` (`e` a successor of `c`).
* `noCycleK_world_of_edge`: on a finite lattice, `EdgeMCcK` + **DepthBound** (every minimal successor-closed subset
  of the family has depth `≤ 2`) excludes every successor-closed family of rows of `R_k` in the level-`k` world (C1).
* `exists_pendantK`: the level-1 `exists_pendant` relativised to a row `s` of height `k − 1` (points of height `k`
  above `s`, `F s`-closed elements of height `k + 1`, HT at `s`): some member of the family has at most one hinge point.
* `lowCell_of_secondLine`, `good_of_secondLine_ohBelow` / `_le_four` (programme C): an on-time exit row lying on a
  second descent point `D ≠ λ_q` of height `k + 1` of some row `x ≥ q` is fed, hence good.
* `image_le_of_closed`, `line_image_le_edge`: if the two rows `c, c'` of a line `L = c ⊔ c'` are `φ`-closed and
  `φ L ≤ L`, then `φ L ≤ c ⊓ c'`.  With `φ = F s`, `s` the meet of a cycle: every cycle line is FLAT (`F s L ≤ s`) or
  points into its own edge meet; every failure of the level-`(k−1)` hinge found on stored models is a flat line.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **Chordless MeetCycle at depth ≤ 2 with edge HT** (CONJECTURAL). -/
def EdgeMCcK (H k : ℕ) (F : α →o α →o α) : Prop :=
  ∀ (idx : α → ℕ) (C : Set α), C.Nonempty →
    (∀ c ∈ C, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1) →
    (∀ c ∈ C, height H c = k) → (∀ c ∈ C, c ≤ (F c)^[idx c] (⊤ : α)) →
    SuccClosedK F idx C →
    (∀ C' ⊆ C, C'.Nonempty → SuccClosedK F idx C' → C' = C) →
    k ≤ height H (sInf C) + 2 →
    (∀ B, k + 1 < height H B → ¬ F (sInf C) B ≤ sInf C) →
    (∀ c ∈ C, ∀ e ∈ C, e ≤ (F c)^[idx c] (⊤ : α) → (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α) →
      ∀ B, k + 1 < height H B → ¬ F (c ⊓ e) B ≤ c ⊓ e) → False

/-- `LMCcK` (HT below every row) implies `EdgeMCcK`'s conclusion on its hypotheses whenever HT holds on the whole
down-set; conversely `EdgeMCcK` needs only the meet and the edge meets. Stated as: `EdgeMCcK` gives `LMCcK` at
depth `≤ 2`. -/
theorem lmcc_depth_of_edge {H k : ℕ} (hE : EdgeMCcK H k F) (idx : α → ℕ) (C : Set α) (hne : C.Nonempty)
    (hlow : ∀ c ∈ C, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1)
    (hk : ∀ c ∈ C, height H c = k) (hself : ∀ c ∈ C, c ≤ (F c)^[idx c] (⊤ : α))
    (hsc : SuccClosedK F idx C) (hmin : ∀ C' ⊆ C, C'.Nonempty → SuccClosedK F idx C' → C' = C)
    (hdepth : k ≤ height H (sInf C) + 2)
    (hHT : ∀ t, (∃ c ∈ C, t ≤ c) → ∀ B, k + 1 < height H B → ¬ F t B ≤ t) : False :=
  hE idx C hne hlow hk hself hsc hmin hdepth (hHT _ (hne.elim fun c hc => ⟨c, hc, sInf_le hc⟩))
    (fun c hc _ _ _ _ => hHT _ ⟨c, hc, inf_le_left⟩)

/-- **C1 in the world from EdgeMCc and DepthBound** (finite lattice). -/
theorem noCycleK_world_of_edge [Finite α] {H k : ℕ} (hE : EdgeMCcK H k F)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    (idx : α → ℕ) (S : Set α) (hSR : S ⊆ Rk F k) (hSne : S.Nonempty)
    (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1)
    (hk : ∀ c ∈ S, height H c = k) (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : SuccClosedK F idx S)
    (hdepth : ∀ C ⊆ S, C.Nonempty → SuccClosedK F idx C →
      (∀ C' ⊆ C, C'.Nonempty → SuccClosedK F idx C' → C' = C) → k ≤ height H (sInf C) + 2) : False := by
  classical
  have hex : ∃ n, ∃ C ⊆ S, C.Nonempty ∧ SuccClosedK F idx C ∧ C.ncard = n := ⟨_, S, le_rfl, hSne, hsucc, rfl⟩
  obtain ⟨C, hCS, hCne, hCsc, hCn⟩ := Nat.find_spec hex
  have hmin : ∀ C' ⊆ C, C'.Nonempty → SuccClosedK F idx C' → C' = C := by
    intro C' hC' hC'ne hC'sc
    have := Nat.find_min' hex ⟨C', hC'.trans hCS, hC'ne, hC'sc, rfl⟩
    exact Set.eq_of_subset_of_ncard_le hC' (by omega) (Set.toFinite C)
  exact lmcc_depth_of_edge hE idx C hCne (fun c hc => hlow c (hCS hc)) (fun c hc => hk c (hCS hc))
    (fun c hc => hself c (hCS hc)) hCsc hmin (hdepth C hCS hCne hCsc hmin)
    (fun t ⟨c, hc, htc⟩ B hB => tbK hk1 (Rk_down k htc (hSR (hCS hc))) hB)

/-- **Pendant at level `k`** (relativised `exists_pendant`). -/
theorem exists_pendantK {H k : ℕ} (hn : NoChain α (H + 1)) {s : α} (hs : height H s + 1 = k)
    (hne : ∀ B, k + 1 < height H B → ¬ F s B ≤ s)
    (𝓕 : Set α) (hcl : ∀ ℓ ∈ 𝓕, ∀ A, A ≤ F s A ⊔ ℓ → A ≤ ℓ) (h2 : ∀ ℓ ∈ 𝓕, height H ℓ = k + 1)
    {ℓ₁ ℓ₂ : α} (h₁ : ℓ₁ ∈ 𝓕) (h₂ : ℓ₂ ∈ 𝓕) (h12 : ℓ₁ ≠ ℓ₂) (hs₁ : s ≤ ℓ₁) :
    ∃ ℓ ∈ 𝓕, ∀ a b, height H a = k → height H b = k → s ≤ a → s ≤ b → a ≠ b → a ≤ ℓ → b ≤ ℓ →
      (∃ ℓ' ∈ 𝓕, ℓ' ≠ ℓ ∧ a ≤ ℓ') → (∃ ℓ' ∈ 𝓕, ℓ' ≠ ℓ ∧ b ≤ ℓ') → False := by
  classical
  by_contra hno
  push_neg at hno
  let P : Set α := {T | (∀ ℓ ∈ 𝓕, ℓ ≤ T) ∧ F s T ≤ T}
  have hTP : ∀ E ∈ P, sInf P ≤ E := fun E hE => sInf_le hE
  have hLT : ∀ ℓ ∈ 𝓕, ℓ ≤ sInf P := fun ℓ hℓ => le_sInf fun E hE => hE.1 ℓ hℓ
  have hφT : F s (sInf P) ≤ sInf P := le_sInf fun E hE => ((F s).mono (hTP E hE)).trans hE.2
  set T := sInf P with hTdef
  have hinge' : ∀ ℓ ∈ 𝓕, ∀ a, height H a = k → s ≤ a → a ≤ ℓ → (∃ ℓ' ∈ 𝓕, ℓ' ≠ ℓ ∧ a ≤ ℓ') →
      a ≤ F s T ⊔ s := by
    intro ℓ hℓ a ha hsa haℓ ⟨ℓ', hℓ', hne', haℓ'⟩
    have hnle : ¬ ℓ ≤ ℓ' := fun h => hne' (eq_of_le_of_height_ge hn h (by rw [h2 ℓ hℓ, h2 ℓ' hℓ'])).symm
    exact hingeK hn hs (fun B hB _ => hne B hB) (hcl ℓ' hℓ') (hcl ℓ hℓ) (h2 ℓ' hℓ') (le_of_eq (h2 ℓ hℓ)) ha
      hsa haℓ' haℓ hnle (hLT ℓ' hℓ') (hLT ℓ hℓ) hφT
  have hLφ : ∀ ℓ ∈ 𝓕, ℓ ≤ F s T ⊔ s := by
    intro ℓ hℓ
    obtain ⟨a, b, ha, hb, hsa, hsb, hab, haℓ, hbℓ, hA, hB, -⟩ := hno ℓ hℓ
    rw [line_eq_sup hn ha hb hab haℓ hbℓ (h2 ℓ hℓ)]
    exact sup_le (hinge' ℓ hℓ a ha hsa haℓ hA) (hinge' ℓ hℓ b hb hsb hbℓ hB)
  have hsT : s ≤ T := hs₁.trans (hLT ℓ₁ h₁)
  have hTφ : T ≤ F s T ⊔ s :=
    hTP _ ⟨hLφ, ((F s).mono (sup_le hφT hsT)).trans le_sup_left⟩
  have hT1 : T ≤ ℓ₁ := hcl ℓ₁ h₁ T (hTφ.trans (sup_le le_sup_left (hs₁.trans le_sup_right)))
  exact h12 (eq_of_le_of_height_ge hn ((hLT ℓ₂ h₂).trans hT1) (by rw [h2 ℓ₁ h₁, h2 ℓ₂ h₂])).symm

/-- A `φ`-closed element `c` of height `k` below a `φ`-prefixed `L` of height `k + 1` contains `φ L`. -/
theorem image_le_of_closed {H k : ℕ} (hn : NoChain α (H + 1)) {φ : α →o α} {c L : α}
    (hc : height H c = k) (hL : height H L = k + 1) (hcL : c ≤ L) (hpre : φ L ≤ L)
    (hcc : ∀ A, A ≤ φ A ⊔ c → A ≤ c) : φ L ≤ c := by
  by_contra hnot
  have hlt : c < φ L ⊔ c := lt_of_le_of_ne le_sup_right (fun e => hnot (e ▸ le_sup_left))
  have h1 := height_strictMono hn hlt
  have e : φ L ⊔ c = L := eq_of_le_of_height_ge hn (sup_le hpre hcL) (by omega)
  have hLc : L ≤ c := hcc L (le_of_eq e.symm)
  have := (height_strictMono hn).monotone hLc
  omega

/-- **Line-image dichotomy.** For a line `L` of height `k + 1` through two `φ`-closed rows `c, c'` of height `k`,
`φ L ≤ L` forces `φ L ≤ c ⊓ c'`. With `φ = F s` (`s` the meet of a cycle; rows closed by `closed_point`): each
cycle line is flat (`F s L ≤ s`) or `s < F s L ⊔ s ≤ c ⊓ c'`. -/
theorem line_image_le_edge {H k : ℕ} (hn : NoChain α (H + 1)) {φ : α →o α} {c c' L : α}
    (hc : height H c = k) (hc' : height H c' = k) (hL : height H L = k + 1) (hcL : c ≤ L) (hc'L : c' ≤ L)
    (hpre : φ L ≤ L) (hcc : ∀ A, A ≤ φ A ⊔ c → A ≤ c) (hcc' : ∀ A, A ≤ φ A ⊔ c' → A ≤ c') :
    φ L ≤ c ⊓ c' :=
  le_inf (image_le_of_closed hn hc hL hcL hpre hcc) (image_le_of_closed hn hc' hL hc'L hpre hcc')

/-- **Second line ⟹ fed** (lattice part). A row `q` of height `k` lying on its own descent point `λ` (height `k + 1`)
and on a DIFFERENT descent point `D` (height `k + 1`) of some row `x ≥ q` has the lower cell `F q λ ≤ q`: both points
are `F q`-closed (`land_capture_row`), so the point `q = λ ⊓ D` is `F q`-closed (`closed_point`), and
`image_le_of_closed`. -/
theorem lowCell_of_secondLine {H k : ℕ} (hn : NoChain α (H + 1)) {q x : α} {i j : ℕ}
    (hq : height H q = k) (hl : height H ((F q)^[i] (⊤ : α)) = k + 1) (hD : height H ((F x)^[j] (⊤ : α)) = k + 1)
    (hqx : q ≤ x) (hql : q ≤ (F q)^[i] (⊤ : α)) (hqD : q ≤ (F x)^[j] (⊤ : α))
    (hne : (F q)^[i] (⊤ : α) ≠ (F x)^[j] (⊤ : α)) : F q ((F q)^[i] (⊤ : α)) ≤ q := by
  have hcl : ∀ A, A ≤ F q A ⊔ (F q)^[i] (⊤ : α) → A ≤ (F q)^[i] (⊤ : α) :=
    fun A hA => land_capture_row le_rfl le_rfl hA
  have hcD : ∀ A, A ≤ F q A ⊔ (F x)^[j] (⊤ : α) → A ≤ (F x)^[j] (⊤ : α) :=
    fun A hA => land_capture_row hqx le_rfl hA
  have hcq : ∀ A, A ≤ F q A ⊔ q → A ≤ q := closed_point hn hq hl hD hne hql hqD hcl hcD
  have hpre : F q ((F q)^[i] (⊤ : α)) ≤ (F q)^[i] (⊤ : α) := by
    have := rowIter_succ_le (F := F) (x := q) (s := ⊤) le_top i
    rwa [Function.iterate_succ_apply'] at this
  exact image_le_of_closed (φ := F q) hn hq hl hql hpre hcq

/-- **SecondLine ⟹ good** (given OHAt below `k`): an on-time exit row `q ∈ R_k` (landing point `λ` of height `k + 1`
outside `R_k`) that lies on a second descent point `D ≠ λ` of height `k + 1` of some row `x ≥ q` is FED, hence good.
No digraph, no sink, no named landing: the certificate is the incidence `q = λ ⊓ D`. -/
theorem good_of_secondLine_ohBelow {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1))
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) {q x : α} {i j : ℕ} (hqR : q ∈ Rk F k) (hq : height H q = k)
    (hl : height H ((F q)^[i] (⊤ : α)) = k + 1) (hex : (F q)^[i] (⊤ : α) ∉ Rk F k)
    (hD : height H ((F x)^[j] (⊤ : α)) = k + 1) (hqx : q ≤ x) (hql : q ≤ (F q)^[i] (⊤ : α))
    (hqD : q ≤ (F x)^[j] (⊤ : α)) (hne : (F q)^[i] (⊤ : α) ≠ (F x)^[j] (⊤ : α)) : IsGood F q := by
  have hlow := lowCell_of_secondLine hn hq hl hD hqx hql hqD hne
  rcases exitUp_trichotomy_ohBelow IH hn hqR hq hl.le hex hql with ⟨hF, -⟩ | ⟨hF, -⟩ | ⟨-, hnl, -⟩
  · exfalso
    have hlq : (F q)^[i] (⊤ : α) ≤ q := hF ▸ hlow
    have := (height_strictMono hn).monotone hlq
    omega
  · exact isGood_of_landCell hn hk1 hqR hq hl.le hF.ge
  · exact absurd hlow hnl

theorem good_of_secondLine_le_four {H k : ℕ} (hk4 : k ≤ 4) (hn : NoChain α (H + 1))
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) {q x : α} {i j : ℕ} (hqR : q ∈ Rk F k) (hq : height H q = k)
    (hl : height H ((F q)^[i] (⊤ : α)) = k + 1) (hex : (F q)^[i] (⊤ : α) ∉ Rk F k)
    (hD : height H ((F x)^[j] (⊤ : α)) = k + 1) (hqx : q ≤ x) (hql : q ≤ (F q)^[i] (⊤ : α))
    (hqD : q ≤ (F x)^[j] (⊤ : α)) (hne : (F q)^[i] (⊤ : α) ≠ (F x)^[j] (⊤ : α)) : IsGood F q :=
  good_of_secondLine_ohBelow (fun H' h => ohAt_lt_four H' (by omega)) hn hk1 hqR hq hl hex hD hqx hql hqD hne

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.noCycleK_world_of_edge
#print axioms Mordor.OrbitHeight.exists_pendantK
#print axioms Mordor.OrbitHeight.line_image_le_edge
#print axioms Mordor.OrbitHeight.good_of_secondLine_ohBelow
#print axioms Mordor.OrbitHeight.good_of_secondLine_le_four
