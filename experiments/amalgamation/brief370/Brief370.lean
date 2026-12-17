import Mordor

/-!
# Brief run 46 (brief370): the two-level hinge (gap descent)

A cycle of height-`k` rows whose meet `t` has height `k − 2` (gap 2) carries a level-`(k−1)` polygon: its points are
the edge meets of height `k − 1`, its lines are the junction rows (cycle rows lying on two distinct cycle lines), and
every junction row is `F t`-closed (a meet of two closed lines). `noClosedCycleK_up` at level `k − 1` excludes the
polygon as soon as HT holds at `t` over the band one column height LOWER than usual (`h B ≥ k + 1`, above `t`).

* `noEdgePolygon`: the abstract statement (junction rows given as meets of two `F t`-closed lines).
* `noEdgePolygon_rows`: the same with the lines taken to be descent points of rows above `t` and the junction rows
  taken to be rows of height `k` lying on two distinct lines of height `k + 1` (closedness by `land_capture_row`,
  `meet_lines`, `closed_inf`).
* `noClosedCycleK_upL` / `noEdgePolygonL`: the same with HT-up at `t` needed only at columns above a junction row
  (the hinge `hingeK` is only ever called on columns `B ≥ L p`).
* `noClosedCycleK_upI` / `noRunPolygon`: indexed points (one index per RUN of equal consecutive edge meets), so an edge
  meet that recurs in several runs is allowed; this is the exact interface a chordless cycle with meet `t` and no free
  edge provides (glue left on paper in brief.md).
* `flat_of_not_ht_band`: the only gap between `noEdgePolygon`'s hypothesis and HT-up at `t` (high band `h B ≥ k + 2`)
  is a FLAT column of height exactly `k + 1` over `t`.
* `flat_bot_iff_b`: at `t = ⊥` a flat column is a column with `b B = ⊥` (so it lies in `R_1`, `bridge_mem_one`).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **Two-level hinge, abstract form.** Points `a ∈ P` of height `k − 1` above `t` (`h t + 2 = k`), each with a
junction row `J a` of height `≤ k` that is the meet of two `F t`-closed elements; successor and predecessor in the
point relation `e ≤ J a`, `J e ≠ J a`. HT-up at `t` over every column of height `≥ k + 1` above `t` excludes it. -/
theorem noEdgePolygon {H k : ℕ} (hn : NoChain α (H + 1)) {t : α} (ht : height H t + 2 = k)
    (hne : ∀ B, k < height H B → t ≤ B → ¬ F t B ≤ t)
    (P : Set α) (J : α → α) (hPne : P.Nonempty)
    (hcl : ∀ a ∈ P, ∃ E₁ E₂ : α, J a = E₁ ⊓ E₂ ∧ (∀ A, A ≤ F t A ⊔ E₁ → A ≤ E₁) ∧ (∀ A, A ≤ F t A ⊔ E₂ → A ≤ E₂))
    (hJh : ∀ a ∈ P, height H (J a) ≤ k) (hPh : ∀ a ∈ P, height H a + 1 = k) (htP : ∀ a ∈ P, t ≤ a)
    (haJ : ∀ a ∈ P, a ≤ J a)
    (hsucc : ∀ a ∈ P, ∃ e ∈ P, e ≤ J a ∧ J e ≠ J a)
    (hpred : ∀ a ∈ P, ∃ p ∈ P, a ≤ J p ∧ J a ≠ J p) : False := by
  refine noClosedCycleK_up (k := k - 1) hn (s := t) (by omega) (fun B hB hsB => hne B (by omega) hsB) J P hPne
    ?_ (fun a ha => by have := hJh a ha; omega) (fun a ha => by have := hPh a ha; omega) htP haJ hsucc hpred
  intro a ha
  obtain ⟨E₁, E₂, hJ, h₁, h₂⟩ := hcl a ha
  rw [hJ]
  exact closed_inf (φ := F t) h₁ h₂

/-- **Two-level hinge, row form.** Lines are descent points `(F c)^[idx c] ⊤` of rows `c ∈ S` above `t`; every
junction row `J a` (`a ∈ P`) has height `k` and lies on two distinct lines of height `k + 1`. -/
theorem noEdgePolygon_rows {H k : ℕ} (hn : NoChain α (H + 1)) {t : α} (ht : height H t + 2 = k)
    (hne : ∀ B, k < height H B → t ≤ B → ¬ F t B ≤ t)
    (idx : α → ℕ) (S : Set α) (htS : ∀ c ∈ S, t ≤ c)
    (P : Set α) (J : α → α) (hPne : P.Nonempty)
    (hJline : ∀ a ∈ P, ∃ c ∈ S, ∃ c' ∈ S, (F c)^[idx c] (⊤ : α) ≠ (F c')^[idx c'] (⊤ : α) ∧
      height H ((F c)^[idx c] (⊤ : α)) = k + 1 ∧ height H ((F c')^[idx c'] (⊤ : α)) = k + 1 ∧
      J a ≤ (F c)^[idx c] (⊤ : α) ∧ J a ≤ (F c')^[idx c'] (⊤ : α))
    (hJh : ∀ a ∈ P, height H (J a) = k) (hPh : ∀ a ∈ P, height H a + 1 = k) (htP : ∀ a ∈ P, t ≤ a)
    (haJ : ∀ a ∈ P, a ≤ J a)
    (hsucc : ∀ a ∈ P, ∃ e ∈ P, e ≤ J a ∧ J e ≠ J a)
    (hpred : ∀ a ∈ P, ∃ p ∈ P, a ≤ J p ∧ J a ≠ J p) : False := by
  refine noEdgePolygon hn ht hne P J hPne ?_ (fun a ha => (hJh a ha).le) hPh htP haJ hsucc hpred
  intro a ha
  obtain ⟨c, hc, c', hc', hne', h₁, h₂, hJ₁, hJ₂⟩ := hJline a ha
  refine ⟨(F c)^[idx c] (⊤ : α), (F c')^[idx c'] (⊤ : α),
    (meet_lines hn (hJh a ha) h₁ h₂ hne' hJ₁ hJ₂).symm, ?_, ?_⟩
  · exact fun A hA => land_capture_row (htS c hc) le_rfl hA
  · exact fun A hA => land_capture_row (htS c' hc') le_rfl hA

/-- `noClosedCycleK_up` with HT at `s` only at high columns above some LINE `L c` (the hinge never uses any other
column: `hingeK` is called with columns `B ≥ L p`). Copied proof, hypothesis narrowed. -/
theorem noClosedCycleK_upL {H k : ℕ} (hn : NoChain α (H + 1)) {s : α} (hs : height H s + 1 = k)
    (L : α → α) (S : Set α) (hSne : S.Nonempty)
    (hne : ∀ c ∈ S, ∀ B, k + 1 < height H B → L c ≤ B → ¬ F s B ≤ s)
    (hcl : ∀ c ∈ S, ∀ A, A ≤ F s A ⊔ L c → A ≤ L c) (hlow : ∀ c ∈ S, height H (L c) ≤ k + 1)
    (hk : ∀ c ∈ S, height H c = k) (hsc : ∀ c ∈ S, s ≤ c) (hself : ∀ c ∈ S, c ≤ L c)
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ L c ∧ L e ≠ L c)
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ L p ∧ L c ≠ L p) : False := by
  classical
  have hline : ∀ c ∈ S, ∃ e ∈ S, e ≤ L c ∧ L e ≠ L c ∧ L c = c ⊔ e ∧ height H (L c) = k + 1 := by
    intro c hc
    obtain ⟨e, he, heL, hne'⟩ := hsucc c hc
    have hec : c ≠ e := fun h => hne' (h ▸ rfl)
    have hlt : c < c ⊔ e := by
      refine lt_of_le_of_ne le_sup_left (fun h => hec ?_)
      exact (eq_of_le_of_height_ge hn (le_sup_right.trans h.symm.le) (by rw [hk c hc, hk e he])).symm
    have h1 := height_strictMono hn hlt
    have hle : c ⊔ e ≤ L c := sup_le (hself c hc) heL
    have hlc := hlow c hc
    have hkc := hk c hc
    have e2 := eq_of_le_of_height_ge hn hle (by omega)
    have h2 : height H (L c) = k + 1 := by rw [← e2]; have := (height_strictMono hn).monotone hle; omega
    exact ⟨e, he, heL, hne', e2.symm, h2⟩
  let P : Set α := {T | (∀ c ∈ S, L c ≤ T) ∧ F s T ≤ T}
  have hTP : ∀ E ∈ P, sInf P ≤ E := fun E hE => sInf_le hE
  have hLT : ∀ c ∈ S, L c ≤ sInf P := fun c hc => le_sInf fun E hE => hE.1 c hc
  have hφT : F s (sInf P) ≤ sInf P := le_sInf fun E hE => ((F s).mono (hTP E hE)).trans hE.2
  set T := sInf P with hTdef
  have hcφ : ∀ c ∈ S, c ≤ F s T ⊔ s := by
    intro c hc
    obtain ⟨p, hp, hcp, hcpne⟩ := hpred c hc
    obtain ⟨-, -, -, -, -, hp2⟩ := hline p hp
    obtain ⟨-, -, -, -, -, hc2⟩ := hline c hc
    have hnle : ¬ L c ≤ L p := fun h => hcpne (eq_of_le_of_height_ge hn h (by omega))
    have hsLp : s ≤ L p := (hsc c hc).trans hcp
    exact hingeK hn hs (fun B hB hLB => hne p hp B hB hLB) (hcl p hp) (hcl c hc) hp2 (hlow c hc)
      (hk c hc) (hsc c hc) hcp (hself c hc) hnle (hLT p hp) (hLT c hc) hφT
  have hLφ : ∀ c ∈ S, L c ≤ F s T ⊔ s := by
    intro c hc
    obtain ⟨e, he, -, -, hJ, -⟩ := hline c hc
    rw [hJ]; exact sup_le (hcφ c hc) (hcφ e he)
  obtain ⟨c₀, hc₀⟩ := hSne
  have hsT : s ≤ T := (hsc c₀ hc₀).trans ((hself c₀ hc₀).trans (hLT c₀ hc₀))
  have hφP : F s T ⊔ s ∈ P := ⟨hLφ, ((F s).mono (sup_le hφT hsT)).trans le_sup_left⟩
  have hTφ : T ≤ F s T ⊔ s := hTP _ hφP
  obtain ⟨e, he, -, hne', -, hc2⟩ := hline c₀ hc₀
  have hsL : s ≤ L c₀ := (hsc c₀ hc₀).trans (hself c₀ hc₀)
  have hTc : T ≤ L c₀ := hcl c₀ hc₀ T (hTφ.trans (sup_le le_sup_left (hsL.trans le_sup_right)))
  have heT : L e ≤ L c₀ := (hLT e he).trans hTc
  obtain ⟨-, -, -, -, -, he2⟩ := hline e he
  exact hne' (eq_of_le_of_height_ge hn heT (by omega))

/-- **Two-level hinge, narrowed.** As `noEdgePolygon`, with HT-up at `t` needed only at columns of height `≥ k + 1`
lying above a JUNCTION ROW `J a`. So the only obstruction left at gap 2 is a flat column `B` of height `≥ k + 1`
above a junction row (`F t B ≤ t`). -/
theorem noEdgePolygonL {H k : ℕ} (hn : NoChain α (H + 1)) {t : α} (ht : height H t + 2 = k)
    (P : Set α) (J : α → α) (hPne : P.Nonempty)
    (hne : ∀ a ∈ P, ∀ B, k < height H B → J a ≤ B → ¬ F t B ≤ t)
    (hcl : ∀ a ∈ P, ∃ E₁ E₂ : α, J a = E₁ ⊓ E₂ ∧ (∀ A, A ≤ F t A ⊔ E₁ → A ≤ E₁) ∧ (∀ A, A ≤ F t A ⊔ E₂ → A ≤ E₂))
    (hJh : ∀ a ∈ P, height H (J a) ≤ k) (hPh : ∀ a ∈ P, height H a + 1 = k) (htP : ∀ a ∈ P, t ≤ a)
    (haJ : ∀ a ∈ P, a ≤ J a)
    (hsucc : ∀ a ∈ P, ∃ e ∈ P, e ≤ J a ∧ J e ≠ J a)
    (hpred : ∀ a ∈ P, ∃ p ∈ P, a ≤ J p ∧ J a ≠ J p) : False := by
  refine noClosedCycleK_upL (k := k - 1) hn (s := t) (by omega) J P hPne
    (fun a ha B hB hJB => hne a ha B (by omega) hJB) ?_ (fun a ha => by have := hJh a ha; omega)
    (fun a ha => by have := hPh a ha; omega) htP haJ hsucc hpred
  intro a ha
  obtain ⟨E₁, E₂, hJ, h₁, h₂⟩ := hcl a ha
  rw [hJ]
  exact closed_inf (φ := F t) h₁ h₂

/-- `noClosedCycleK_upL` with INDEXED points (`pt i`, line `L i`): a point value may repeat with different lines,
as an edge meet of a cycle may recur in several runs. Successors carry a different point value. -/
theorem noClosedCycleK_upI {H k : ℕ} {ι : Type*} (hn : NoChain α (H + 1)) {s : α} (hs : height H s + 1 = k)
    (pt L : ι → α) (i₀ : ι)
    (hne : ∀ i, ∀ B, k + 1 < height H B → L i ≤ B → ¬ F s B ≤ s)
    (hcl : ∀ i, ∀ A, A ≤ F s A ⊔ L i → A ≤ L i) (hlow : ∀ i, height H (L i) ≤ k + 1)
    (hk : ∀ i, height H (pt i) = k) (hsc : ∀ i, s ≤ pt i) (hself : ∀ i, pt i ≤ L i)
    (hsucc : ∀ i, ∃ j, pt j ≤ L i ∧ L j ≠ L i ∧ pt j ≠ pt i)
    (hpred : ∀ i, ∃ j, pt i ≤ L j ∧ L i ≠ L j) : False := by
  classical
  have hline : ∀ i, ∃ j, pt j ≤ L i ∧ L j ≠ L i ∧ L i = pt i ⊔ pt j ∧ height H (L i) = k + 1 := by
    intro i
    obtain ⟨j, heL, hne', hec'⟩ := hsucc i
    have hec : pt i ≠ pt j := fun h => hec' h.symm
    have hlt : pt i < pt i ⊔ pt j := by
      refine lt_of_le_of_ne le_sup_left (fun h => hec ?_)
      exact (eq_of_le_of_height_ge hn (le_sup_right.trans h.symm.le) (by rw [hk i, hk j])).symm
    have h1 := height_strictMono hn hlt
    have hle : pt i ⊔ pt j ≤ L i := sup_le (hself i) heL
    have hlc := hlow i
    have hkc := hk i
    have e2 := eq_of_le_of_height_ge hn hle (by omega)
    have h2 : height H (L i) = k + 1 := by rw [← e2]; have := (height_strictMono hn).monotone hle; omega
    exact ⟨j, heL, hne', e2.symm, h2⟩
  let P : Set α := {T | (∀ i, L i ≤ T) ∧ F s T ≤ T}
  have hTP : ∀ E ∈ P, sInf P ≤ E := fun E hE => sInf_le hE
  have hLT : ∀ i, L i ≤ sInf P := fun i => le_sInf fun E hE => hE.1 i
  have hφT : F s (sInf P) ≤ sInf P := le_sInf fun E hE => ((F s).mono (hTP E hE)).trans hE.2
  set T := sInf P with hTdef
  have hcφ : ∀ i, pt i ≤ F s T ⊔ s := by
    intro i
    obtain ⟨p, hcp, hcpne⟩ := hpred i
    obtain ⟨-, -, -, -, hp2⟩ := hline p
    obtain ⟨-, -, -, -, hc2⟩ := hline i
    have hnle : ¬ L i ≤ L p := fun h => hcpne (eq_of_le_of_height_ge hn h (by omega))
    have hsLp : s ≤ L p := (hsc i).trans hcp
    exact hingeK hn hs (fun B hB hLB => hne p B hB hLB) (hcl p) (hcl i) hp2 (hlow i)
      (hk i) (hsc i) hcp (hself i) hnle (hLT p) (hLT i) hφT
  have hLφ : ∀ i, L i ≤ F s T ⊔ s := by
    intro i
    obtain ⟨j, -, -, hJ, -⟩ := hline i
    rw [hJ]; exact sup_le (hcφ i) (hcφ j)
  have hsT : s ≤ T := (hsc i₀).trans ((hself i₀).trans (hLT i₀))
  have hφP : F s T ⊔ s ∈ P := ⟨hLφ, ((F s).mono (sup_le hφT hsT)).trans le_sup_left⟩
  have hTφ : T ≤ F s T ⊔ s := hTP _ hφP
  obtain ⟨j, -, hne', -, hc2⟩ := hline i₀
  have hsL : s ≤ L i₀ := (hsc i₀).trans (hself i₀)
  have hTc : T ≤ L i₀ := hcl i₀ T (hTφ.trans (sup_le le_sup_left (hsL.trans le_sup_right)))
  have heT : L j ≤ L i₀ := (hLT j).trans hTc
  obtain ⟨-, -, -, -, he2⟩ := hline j
  exact hne' (eq_of_le_of_height_ge hn heT (by omega))

/-- **Two-level hinge, run form (the polygon glue).** A cyclic sequence of `R` runs (`r : Fin R`): run `r` has edge
meet value `pt r` (height `k − 1`, above `t`, `h t + 2 = k`) and end row `J r` (height `k`), and `J r` lies on two
distinct descent points of height `k + 1` of rows above `t`; the next run's value lies below `J r` and differs from
`pt r`; the end rows of consecutive runs differ. HT-up at `t` over columns of height `≥ k + 1` above an end row
excludes it. This is exactly what a chordless cycle with meet `t` and no free edge provides. -/
theorem noRunPolygon {H k : ℕ} {ι : Type*} (hn : NoChain α (H + 1)) {t : α} (ht : height H t + 2 = k)
    (pt J : ι → α) (i₀ : ι) (nx pv : ι → ι)
    (hne : ∀ i, ∀ B, k < height H B → J i ≤ B → ¬ F t B ≤ t)
    (hcl : ∀ i, ∃ E₁ E₂ : α, J i = E₁ ⊓ E₂ ∧ (∀ A, A ≤ F t A ⊔ E₁ → A ≤ E₁) ∧ (∀ A, A ≤ F t A ⊔ E₂ → A ≤ E₂))
    (hJh : ∀ i, height H (J i) ≤ k) (hPh : ∀ i, height H (pt i) + 1 = k) (htP : ∀ i, t ≤ pt i)
    (haJ : ∀ i, pt i ≤ J i)
    (hnx : ∀ i, pt (nx i) ≤ J i ∧ J (nx i) ≠ J i ∧ pt (nx i) ≠ pt i)
    (hpv : ∀ i, pt i ≤ J (pv i) ∧ J i ≠ J (pv i)) : False := by
  refine noClosedCycleK_upI (k := k - 1) hn (s := t) (by omega) pt J i₀
    (fun i B hB hJB => hne i B (by omega) hJB) ?_ (fun i => by have := hJh i; omega)
    (fun i => by have := hPh i; omega) htP haJ (fun i => ⟨nx i, hnx i⟩) (fun i => ⟨pv i, hpv i⟩)
  intro i A hA
  obtain ⟨E₁, E₂, hJ, h₁, h₂⟩ := hcl i
  rw [hJ] at hA ⊢
  exact closed_inf (φ := F t) h₁ h₂ A hA

/-- **The band gap is a flat column of height `k + 1`.** If HT-up holds at `t` over the high band (`h B ≥ k + 2`)
but fails over the widened band (`h B ≥ k + 1`), the failing column has height exactly `k + 1` and is flat over
`t`. -/
theorem flat_of_not_ht_band {H k : ℕ} {t : α}
    (hhigh : ∀ B, k + 1 < height H B → t ≤ B → ¬ F t B ≤ t)
    (hfail : ¬ ∀ B, k < height H B → t ≤ B → ¬ F t B ≤ t) :
    ∃ B, height H B = k + 1 ∧ t ≤ B ∧ F t B ≤ t := by
  push_neg at hfail
  obtain ⟨B, hB, htB, hle⟩ := hfail
  refine ⟨B, ?_, htB, hle⟩
  by_contra hne
  exact hhigh B (by omega) htB hle

/-- At `t = ⊥` a flat column is exactly a column whose least fixed point `b B` is `⊥` (so it lies in `R_1`). -/
theorem flat_bot_iff_b {B : α} : F ⊥ B ≤ ⊥ ↔ b F B = ⊥ := by
  constructor
  · intro h; exact le_bot_iff.1 (b_le h)
  · intro h
    have := col_b (F := F) B
    rw [h] at this
    exact this.le

/-- A flat column over `⊥` lies in `R_1` (via `bridge_mem_one`). -/
theorem flat_bot_mem_one {B : α} (h : F ⊥ B ≤ ⊥) : B ∈ Rk F 1 :=
  bridge_mem_one (le_bot_iff.1 h)

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.noEdgePolygon
#print axioms Mordor.OrbitHeight.noEdgePolygon_rows
#print axioms Mordor.OrbitHeight.flat_of_not_ht_band
#print axioms Mordor.OrbitHeight.flat_bot_iff_b
#print axioms Mordor.OrbitHeight.flat_bot_mem_one
#print axioms Mordor.OrbitHeight.noClosedCycleK_upL
#print axioms Mordor.OrbitHeight.noEdgePolygonL
#print axioms Mordor.OrbitHeight.noClosedCycleK_upI
#print axioms Mordor.OrbitHeight.noRunPolygon
