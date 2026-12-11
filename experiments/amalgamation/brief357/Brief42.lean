import Mordor.TightCycle

/-!
# Brief run 42: closed families, the line step, and tall caps

Setting of `TightCycle.lean`: `NoChain α (H+1)`, `F` monotone in both arguments, `φ = F s` for a row `s`.
An element `E` is **closed** (for `φ`) when `A ≤ φ A ⊔ E → A ≤ E`; every descent point of a row `x ≥ s` is closed
(`land_capture_row`).

* `closed_inf`, `closed_sInf`: closed elements form a Moore family (meets of closed elements are closed).
* `closed_point`: a point of height `k` lying on two distinct closed elements of height `k + 1` is closed. So the ROWS
  of a cycle of the exit-up digraph (each the meet of its two lines, `meet_lines`) are closed for `F s` whenever `s`
  lies below the rows owning the two lines; so are all meets of rows.
* `lineStep`: the inner step of `hingeK_gen`, for any `s` and with no second line: a closed `L₀` of height `k + 1`
  strictly below a prefixed `U` of height `> k + 1`, HT at `s` above `L₀`: some high `w ∈ [L₀, U]` has
  `φ w ≤ L₀` and `φ w ≰ s`.  `lineStep_point`: then `L₀ ≤ φ U ⊔ p` for every point `p ≤ L₀` of height `k` not above
  `φ w` (the "arrow" of the MeetCycle programme).
* `tallCap` (**no low cap**): a family of closed elements of height `k + 1` with two distinct members, every common
  lower bound of which lies below `s`, with HT at `s`: no `φ`-prefixed upper bound of the family has height
  `≤ k + 2`. No height condition on `s`; no cycle structure is used.
* `tallCap_world`: in the level-`k` world, for a family of descent points (height `k + 1`) of rows of `R_k` each of
  whose owner rows lies above the meet of the family (true for the lines of any cycle of the exit-up digraph), every
  upper bound prefixed for `F (⨅ family)` has height `≥ k + 3`.
* `covers_eq`, `splitClose_collapse` (audit of "different lower rows for different edges"): per-edge lower covers
  `s i ≤ c i ⊓ c (i+1)` of height `k - 1` whose join lies below one row of the cycle (what `land_capture_row` needs for
  the final closing step under `F (⨆ s i)`) all coincide, so the cycle is covered (`noCycleK_cover`).
* `exitRow_of_good`: every good on-time row of `R_k` is in `X` (first landing strictly above it, outside `R_k`). With
  GoodIsSink (every good member of `X` is a sink; probed, not proved) SinkCell is ResGood restated.
* `MeetCycle` (def, CONJECTURAL; implied on finite families by the chordless lead MCc), `meetCycle_cover_case` (its proved case: meet of height `k - 1`),
  `noCycleK_world_of_meetCycle` (payoff: MeetCycle excludes every successor/predecessor-closed family of exit rows of
  `R_k` in the level-`k` world, no common cover needed).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- Closed elements are closed under binary meets. -/
theorem closed_inf {φ : α →o α} {E₁ E₂ : α} (h₁ : ∀ A, A ≤ φ A ⊔ E₁ → A ≤ E₁)
    (h₂ : ∀ A, A ≤ φ A ⊔ E₂ → A ≤ E₂) : ∀ A, A ≤ φ A ⊔ (E₁ ⊓ E₂) → A ≤ E₁ ⊓ E₂ := fun A hA =>
  le_inf (h₁ A (hA.trans (sup_le_sup_left inf_le_left _))) (h₂ A (hA.trans (sup_le_sup_left inf_le_right _)))

/-- Closed elements are closed under arbitrary meets (a Moore family). -/
theorem closed_sInf {φ : α →o α} {𝓔 : Set α} (h : ∀ E ∈ 𝓔, ∀ A, A ≤ φ A ⊔ E → A ≤ E) :
    ∀ A, A ≤ φ A ⊔ sInf 𝓔 → A ≤ sInf 𝓔 := fun A hA =>
  le_sInf fun E hE => h E hE A (hA.trans (sup_le_sup_left (sInf_le hE) _))

/-- A point on two distinct closed lines is closed. -/
theorem closed_point {H k : ℕ} (hn : NoChain α (H + 1)) {φ : α →o α} {p L L' : α} (hp : height H p = k)
    (hL : height H L = k + 1) (hL' : height H L' = k + 1) (hLL : L ≠ L') (hpL : p ≤ L) (hpL' : p ≤ L')
    (hc : ∀ A, A ≤ φ A ⊔ L → A ≤ L) (hc' : ∀ A, A ≤ φ A ⊔ L' → A ≤ L') : ∀ A, A ≤ φ A ⊔ p → A ≤ p := by
  have e := meet_lines hn hp hL hL' hLL hpL hpL'
  rw [← e]; exact closed_inf hc hc'

/-- **Line step.** -/
theorem lineStep {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ U : α}
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → ¬ F s B ≤ s)
    (hc₀ : ∀ A, A ≤ F s A ⊔ L₀ → A ≤ L₀) (h₀ : height H L₀ = k + 1)
    (hL₀U : L₀ ≤ U) (hUh : k + 1 < height H U) (hφU : F s U ≤ U) :
    ∃ w, L₀ ≤ w ∧ w ≤ U ∧ k + 1 < height H w ∧ F s w ≤ L₀ ∧ ¬ F s w ≤ s := by
  classical
  have hex : ∃ n, ∃ w, L₀ ≤ w ∧ w ≤ U ∧ F s w ⊔ L₀ ≤ w ∧ k + 1 < height H w ∧ height H w = n :=
    ⟨_, U, hL₀U, le_rfl, sup_le hφU hL₀U, hUh, rfl⟩
  obtain ⟨w, hw1, hwU, hwp, hwh, hwn⟩ := Nat.find_spec hex
  have hvlow : height H (F s w ⊔ L₀) ≤ k + 1 := by
    by_contra hvh
    push_neg at hvh
    by_cases heq : F s w ⊔ L₀ = w
    · have := hc₀ w (le_of_eq heq.symm)
      have := (height_strictMono hn).monotone this; omega
    · have hlt := height_strictMono hn (lt_of_le_of_ne hwp heq)
      have hvp : F s (F s w ⊔ L₀) ⊔ L₀ ≤ F s w ⊔ L₀ :=
        sup_le (((F s).mono hwp).trans le_sup_left) le_sup_right
      have := Nat.find_min' hex ⟨F s w ⊔ L₀, le_sup_right, hwp.trans hwU, hvp, hvh, rfl⟩
      omega
  have hvL : L₀ = F s w ⊔ L₀ := eq_of_le_of_height_ge hn le_sup_right (by rw [h₀]; exact hvlow)
  exact ⟨w, hw1, hwU, hwh, hvL ▸ le_sup_left, hne w hwh hw1⟩

/-- **Arrow.** With `w` from `lineStep`: a point `p ≤ L₀` of height `k` not above `F s w` gives `L₀ ≤ F s U ⊔ p`. -/
theorem lineStep_point {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ U w p : α} (h₀ : height H L₀ = k + 1)
    (hwU : w ≤ U) (hφw : F s w ≤ L₀) (hp : height H p = k) (hpL : p ≤ L₀) (hnp : ¬ F s w ≤ p) :
    L₀ ≤ F s U ⊔ p := by
  have hlt : p < F s w ⊔ p := lt_of_le_of_ne le_sup_right (fun e => hnp (e ▸ le_sup_left))
  have h1 := height_strictMono hn hlt
  have e : F s w ⊔ p = L₀ := eq_of_le_of_height_ge hn (sup_le hφw hpL) (by omega)
  exact e ▸ sup_le_sup_right ((F s).mono hwU) p

/-- **No low cap** (`tallCap`). -/
theorem tallCap {H k : ℕ} (hn : NoChain α (H + 1)) {s : α} (𝓛 : Set α)
    (hcl : ∀ L ∈ 𝓛, ∀ A, A ≤ F s A ⊔ L → A ≤ L) (hh : ∀ L ∈ 𝓛, height H L = k + 1)
    {L₁ L₂ : α} (h₁ : L₁ ∈ 𝓛) (h₂ : L₂ ∈ 𝓛) (h12 : L₁ ≠ L₂)
    (hs : ∀ v, (∀ L ∈ 𝓛, v ≤ L) → v ≤ s)
    (hne : ∀ B, k + 1 < height H B → L₁ ≤ B → ¬ F s B ≤ s)
    {T : α} (hT : ∀ L ∈ 𝓛, L ≤ T) (hTp : F s T ≤ T) : k + 2 < height H T := by
  have hL₁T : L₁ < T := lt_of_le_of_ne (hT L₁ h₁) (fun e => h12
    (eq_of_le_of_height_ge hn (e ▸ hT L₂ h₂ : L₂ ≤ L₁) (by rw [hh L₁ h₁, hh L₂ h₂])).symm)
  have hT1 : k + 1 < height H T := by have := height_strictMono hn hL₁T; rw [hh L₁ h₁] at this; omega
  by_contra hTh
  push_neg at hTh
  apply hne T hT1 (hT L₁ h₁)
  apply hs
  intro L hL
  by_contra hnot
  have hlt : L < F s T ⊔ L := lt_of_le_of_ne le_sup_right (fun e => hnot (e ▸ le_sup_left))
  have hle : F s T ⊔ L ≤ T := sup_le hTp (hT L hL)
  have h1 := height_strictMono hn hlt
  rw [hh L hL] at h1
  have heq : F s T ⊔ L = T := eq_of_le_of_height_ge hn hle (by omega)
  have hTL : T ≤ L := hcl L hL T (le_of_eq heq.symm)
  have e1 : L₁ = L := eq_of_le_of_height_ge hn ((hT L₁ h₁).trans hTL) (by rw [hh L hL, hh L₁ h₁])
  have e2 : L₂ = L := eq_of_le_of_height_ge hn ((hT L₂ h₂).trans hTL) (by rw [hh L hL, hh L₂ h₂])
  exact h12 (e1.trans e2.symm)

/-- **Tall caps in the level-`k` world.** A family `𝓛` of descent points of height `k + 1`, each the `own i`-th
descent point of an owner row `own L ∈ R_k` lying above `⨅ 𝓛`, with two distinct members: every upper bound of `𝓛`
prefixed for `F (⨅ 𝓛)` has height `≥ k + 3`. (For the lines of a cycle of the exit-up digraph the owner condition
holds: each owner row is the meet of two lines of the cycle, `meet_lines`.) -/
theorem tallCap_world {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    (𝓛 : Set α) (own : α → α) (idx : α → ℕ) (hown : ∀ L ∈ 𝓛, (F (own L))^[idx L] (⊤ : α) = L)
    (hownR : ∀ L ∈ 𝓛, own L ∈ Rk F k) (hanch : ∀ L ∈ 𝓛, sInf 𝓛 ≤ own L)
    (hh : ∀ L ∈ 𝓛, height H L = k + 1) {L₁ L₂ : α} (h₁ : L₁ ∈ 𝓛) (h₂ : L₂ ∈ 𝓛) (h12 : L₁ ≠ L₂)
    {T : α} (hT : ∀ L ∈ 𝓛, L ≤ T) (hTp : F (sInf 𝓛) T ≤ T) : k + 2 < height H T := by
  have hsR : sInf 𝓛 ∈ Rk F k := Rk_down k (hanch L₁ h₁) (hownR L₁ h₁)
  refine tallCap hn 𝓛 (fun L hL A hA => ?_) hh h₁ h₂ h12 (fun v hv => le_sInf hv)
    (fun B hB _ => tbK hk1 hsR hB) hT hTp
  have := land_capture_row (x := own L) (i := idx L) (hanch L hL) (le_of_eq (hown L hL).symm) hA
  rwa [hown L hL] at this

/-- Two lower covers of two distinct height-`k` rows coincide. -/
theorem covers_eq {H k : ℕ} (hn : NoChain α (H + 1)) {c c₀ s s' : α} (hc : height H c = k)
    (hc₀ : height H c₀ = k) (hne : c ≠ c₀) (hs : height H s + 1 = k) (hs' : height H s' + 1 = k)
    (h1 : s ≤ c) (h2 : s ≤ c₀) (h3 : s' ≤ c) (h4 : s' ≤ c₀) : s = s' := by
  by_contra hss
  have hlt : s < s ⊔ s' := lt_of_le_of_ne le_sup_left (fun e => hss (le_antisymm
    (by have := (le_sup_right : s' ≤ s ⊔ s'); rw [← e] at this
        exact (eq_of_le_of_height_ge hn this (by omega)) ▸ le_rfl) (e ▸ le_sup_right)))
  have hh := height_strictMono hn hlt
  have e1 : s ⊔ s' = c := eq_of_le_of_height_ge hn (sup_le h1 h3) (by omega)
  have e2 : s ⊔ s' = c₀ := eq_of_le_of_height_ge hn (sup_le h2 h4) (by omega)
  exact hne (e1.symm.trans e2)

/-- **Split closing collapses** (audit of "a different lower row for each edge"). A cyclic sequence of height-`k`
rows `c 0, …, c (m-1)` (with `c m = c 0`, `c i ≠ c 0` for `0 < i < m`) and, for each edge `i`, a lower cover
`s i` (height `k - 1`) of both endpoints `c i`, `c (i+1)`. If all `s i` lie below the one row `c 0` (as the final
closing step needs when closedness comes from `land_capture_row` for `F (⨆ s i)`), then all `s i` coincide: the
cycle has a common lower cover and is already excluded by `noCycleK_cover`. -/
theorem splitClose_collapse {H k : ℕ} (hn : NoChain α (H + 1)) (c s : ℕ → α) (m : ℕ)
    (hc : ∀ i ≤ m, height H (c i) = k) (hcyc : c m = c 0) (hsimp : ∀ i, 0 < i → i < m → c i ≠ c 0)
    (hs : ∀ i < m, height H (s i) + 1 = k) (hsl : ∀ i < m, s i ≤ c i) (hsr : ∀ i < m, s i ≤ c (i + 1))
    (hjoin : ∀ i < m, s i ≤ c 0) : ∀ i < m, s i = s 0 := by
  intro i hi
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [← ih (by omega)]
    exact (covers_eq hn (hc (j + 1) (by omega)) (hc 0 (by omega)) (hsimp (j + 1) (by omega) hi)
      (hs (j + 1) hi) (hs j (by omega)) (hsl (j + 1) hi) (hjoin (j + 1) hi) (hsr j (by omega))
      (hjoin j (by omega)))

/-- **Good on-time rows are exit-up rows** (`X ⊇ good on-time rows`): a good on-time `q ∈ R_k` lands first at some
`λ` with `q < λ` and `λ ∉ R_k`. Hence, if every good member of `X` is a sink (GoodIsSink), SinkCell ("some sink of
`X` is good") is EQUIVALENT to ResGood at level `k`. -/
theorem exitRow_of_good {H k : ℕ} (hn : NoChain α (H + 1)) (htop : (⊤ : α) ∉ Rk F (k + 1))
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) {q : α} (hqR : q ∈ Rk F k) (hq : height H q = k)
    (hqt : q ≠ ⊤) (hg : IsGood F q) :
    ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ k + 1 ∧ (∀ j < i, k + 1 < height H ((F q)^[j] (⊤ : α))) ∧
      q < (F q)^[i] (⊤ : α) ∧ (F q)^[i] (⊤ : α) ∉ Rk F k := by
  obtain ⟨i, hl, hmin, hnot, hc⟩ := (isGood_iff_exitCell hn htop hk1 hqR hq hqt).1 hg
  have hdec : F q ((F q)^[i] (⊤ : α)) ≤ (F q)^[i] (⊤ : α) := by
    have := rowIter_succ_le (F := F) (x := q) (s := ⊤) le_top i
    rwa [Function.iterate_succ_apply'] at this
  have hne := (landExit_of_ownCell hn htop hk1 hqR hq hl hmin hc).2.1
  exact ⟨i, hl, hmin, lt_of_le_of_ne (hc.trans hdec) (Ne.symm hne), hnot⟩

/-- **MeetCycle** (hereditary set form; CONJECTURAL). A set `S` of height-`k` rows closed under successor and
predecessor in the exit-up digraph (lines `(F c)^[idx c] ⊤`), with HT at the meet of every nonempty subfamily, does
not exist. No height condition on any meet. On finite `S` this follows from the brief's lead, the CHORDLESS form
"no chordless simple cycle with HT at its meet" (a shortest cycle inside `S` is chordless, successor- and
predecessor-closed, and has HT at its meet by heredity). The plain simple-cycle form (HT at the meet only, chords
allowed) is REFUTED: cex/b42_meetcycle_k2_h8_w8.json (a 5-cycle with meet `⊥` and a chord closing a triangle covered
by an atom where HT fails). That model does not refute this hereditary form. -/
def MeetCycle (H k : ℕ) (F : α →o α →o α) : Prop :=
  ∀ (idx : α → ℕ) (S : Set α), S.Nonempty →
    (∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1) →
    (∀ c ∈ S, height H c = k) → (∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α)) →
    (∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α)) →
    (∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α)) →
    (∀ S' ⊆ S, S'.Nonempty → ∀ B, k + 1 < height H B → ¬ F (sInf S') B ≤ sInf S') → False

/-- **Proved case of MeetCycle**: the meet of the cycle has height `k - 1` (an instance of `noCycleK_cover`). -/
theorem meetCycle_cover_case {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (S : Set α) (hSne : S.Nonempty)
    (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1)
    (hk : ∀ c ∈ S, height H c = k) (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α))
    (hmeet : height H (sInf S) + 1 = k) (hne : ∀ B, k + 1 < height H B → ¬ F (sInf S) B ≤ sInf S) : False :=
  noCycleK_cover hn hmeet hne idx S hSne hlow hk (fun _ hc => sInf_le hc) hself hsucc hpred

/-- **Payoff of MeetCycle**: in the level-`k` world (`R_{k+1}` tight), MeetCycle excludes every successor- and
predecessor-closed family of exit rows of `R_k`, with no common lower cover required (compare `noCycleK_world`). -/
theorem noCycleK_world_of_meetCycle {H k : ℕ} (hMC : MeetCycle H k F)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    (idx : α → ℕ) (S : Set α) (hSR : S ⊆ Rk F k) (hSne : S.Nonempty)
    (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1)
    (hk : ∀ c ∈ S, height H c = k) (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α)) :
    False :=
  hMC idx S hSne hlow hk hself hsucc hpred fun S' hS' ⟨c, hc⟩ B hB =>
    tbK hk1 (Rk_down k (sInf_le hc) (hSR (hS' hc))) hB

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.closed_point
#print axioms Mordor.OrbitHeight.lineStep_point
#print axioms Mordor.OrbitHeight.tallCap
#print axioms Mordor.OrbitHeight.tallCap_world
#print axioms Mordor.OrbitHeight.meetCycle_cover_case
#print axioms Mordor.OrbitHeight.noCycleK_world_of_meetCycle
#print axioms Mordor.OrbitHeight.splitClose_collapse
#print axioms Mordor.OrbitHeight.exitRow_of_good
#print axioms Mordor.OrbitHeight.lineStep
#print axioms Mordor.OrbitHeight.closed_sInf
#print axioms Mordor.OrbitHeight.covers_eq
