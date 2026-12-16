import Mordor.StageNB

/-!
# HUCycle: the band condition HU on its own (§34.3z³⁶⁷, from brief run 45)

* `hu_iff_bcol` (normal form of `HU`): `HU_j` iff every high column `B` with `b B ≤ B` has `h (b B) > j`.
  The same shape as `tk_iff_bstage` (`TK_j` iff every `y` with `b y ∈ R_j` has height `≤ k + 1`).
* `mem_of_lowB`: a column `r` with `b r ≤ r` and `h (b r) ≤ k − 3` lies in `R_{k−2}` (from `OHAt` below `k`):
  `b r` is diagonal-prefixed, so `diagGood_of_ohBelow` places it.
* `noBridgeK_of_th` (general-`k` bridge placement): `TH_{k−2}` excludes every full row `r` of height `≥ k` with
  `b r ≤ r` and `h (b r) ≤ k − 3`. At `k = 3` this is `noBridge_of_th` (`h (b r) = 0` iff `b r = ⊥` iff
  `F ⊥ r = ⊥`). So `Bridge(k)` = "`HU_{k−1}` and no such row exclude cycles" implies TopBandH(k) for every `k ≥ 3`.
* `top_mem_of_flatFull` (world payoff of a flat full point): `s` diagonal-prefixed of height `≤ k − 1`, `F s r ≤ s`,
  `F r ⊤ = ⊤`, `OHAt` below `k` give `⊤ ∈ R_{h s + 2} ⊆ R_{k+1}`, contradicting `W(k)`.
* `topOut_succ_mono`: `⊤ ∉ R_{k+1}` gives `⊤ ∉ R_{k−1}` (so TopBand implies TopBandW).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **Normal form of `HU`.** -/
theorem hu_iff_bcol {H k j : ℕ} (hn : NoChain α (H + 1)) :
    HU F H k j ↔ ∀ B : α, k + 1 < height H B → b F B ≤ B → j < height H (b F B) := by
  constructor
  · intro hu B hB hbB
    by_contra hlt
    push_neg at hlt
    exact hu (b F B) hlt B hbB hB (col_b B).le
  · intro h s hs B hsB hB hle
    have hx : b F B ≤ s := b_le hle
    have h1 := h B hB (hx.trans hsB)
    have h2 := (height_strictMono hn).monotone hx
    omega

/-- A column with a low `b`-value lies low in the stages. -/
theorem mem_of_lowB {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) {r : α}
    (hbr : b F r ≤ r) (hlow : height H (b F r) + 3 ≤ k) : r ∈ Rk F (k - 2) := by
  have hdp : F (b F r) (b F r) ≤ b F r := ((F (b F r)).mono hbr).trans (col_b r).le
  have hm : b F r ∈ Rk F (height H (b F r)) := diagGood_of_ohBelow IH hn hdp (by omega)
  have hm' : b F r ∈ Rk F (k - 3) := Rk_mono (by omega) hm
  have := mem_succ_of_le_b (F := F) (k := k - 3) le_rfl hm'
  rwa [show k - 3 + 1 = k - 2 by omega] at this

/-- **General-`k` bridge placement**: `TH_{k−2}` excludes full rows of height `≥ k` whose column has
`b r ≤ r` and `h (b r) ≤ k − 3`. -/
theorem noBridgeK_of_th {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1))
    (hth : TH F H k (k - 2)) {r : α} (hk : k ≤ height H r) (hbr : b F r ≤ r)
    (hlow : height H (b F r) + 3 ≤ k) : F r (⊤ : α) ≠ ⊤ :=
  hth r (mem_of_lowB IH hn hbr hlow) hk

/-- At `k = 3` the low-`b` condition is the bridge condition `F ⊥ r = ⊥`. -/
theorem lowB_three_iff {H : ℕ} (hn : NoChain α (H + 1)) {r : α} :
    (b F r ≤ r ∧ height H (b F r) + 3 ≤ 3) ↔ F ⊥ r = ⊥ := by
  constructor
  · rintro ⟨-, h⟩
    have h0 : height H (b F r) = 0 := by omega
    have hb : b F r = ⊥ := by
      by_contra hne
      have h1 := height_strictMono hn (lt_of_le_of_ne bot_le (Ne.symm hne))
      rw [height_bot_eq_zero] at h1
      omega
    have := col_b (F := F) r
    rw [hb] at this
    exact this
  · intro h
    have hb : b F r ≤ ⊥ := b_le (le_of_eq h)
    have hb' : b F r = ⊥ := le_bot_iff.1 hb
    refine ⟨hb'.symm ▸ bot_le, ?_⟩
    rw [hb', height_bot_eq_zero]

/-- **World payoff of a flat full point.** -/
theorem top_mem_of_flatFull {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) {s r : α}
    (hdp : F s s ≤ s) (hs : height H s + 1 ≤ k) (hflat : F s r ≤ s) (hfull : F r (⊤ : α) = ⊤) :
    (⊤ : α) ∈ Rk F (k + 1) := by
  have hfix : ∀ u, u ≤ s → b F u = u → u ∈ Rk F (height H u) := fun u hu hbu =>
    nb_of_ohBelow IH hn (by omega) u
      (by have := (height_strictMono hn).monotone hu; omega) hbu
  have hr : r ∈ Rk F (height H s + 1) := flatLine_mem hn hdp hfix hflat
  have ht : (⊤ : α) ∈ Rk F (height H s + 1 + 1) := mem_succ_of_a hr (le_a (le_of_eq hfull.symm))
  exact Rk_mono (by omega) ht

/-- `⊤ ∉ R_{k+1}` gives `⊤ ∉ R_{k−1}`: TopBand (`HU_{k−1} ∧ ⊤ ∉ R_{k−1}`) implies TopBandW
(`HU_{k−1} ∧ ⊤ ∉ R_{k+1}`), and W(k) gives TopBandW's hypotheses. -/
theorem topOut_succ_mono {k : ℕ} (htop : (⊤ : α) ∉ Rk F (k + 1)) : (⊤ : α) ∉ Rk F (k - 1) :=
  fun h => htop (Rk_mono (by omega) h)

/-- **W(k) gives TopBandW's hypotheses**: tight `R_{k+1}` and `OHAt` below `k` give `HU_{k−1}`. -/
theorem hu_of_world {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) : HU F H k (k - 1) := by
  have htk : TK F H k (k - 1) := fun x hx y hy => tbK hk1 (Rk_mono (by omega) hx) hy
  exact fun _ hs _ hsB hB => htUp_of_tk_ohBelow (fun H' h => IH H' (by omega)) hn htk hs hsB hB

/-- **Upper-interval transfer of a descent** (LevelTransfer, step 1): raising a row map by `t` does not change its
descent from `⊤` as long as the descent stays above `t`. So every descent point of a row `c ≥ t` down to its landing
(all of them lie above `λ_c ≥ c ≥ t`) is the same for `F` and for `F ⊔ t`. -/
theorem iter_sup_eq {φ : α → α} (hφ : Monotone φ) (t : α) :
    ∀ i, t ≤ φ^[i] (⊤ : α) → (fun y => φ y ⊔ t)^[i] (⊤ : α) = φ^[i] (⊤ : α)
  | 0, _ => rfl
  | i + 1, ht => by
    have hanti : φ^[i + 1] (⊤ : α) ≤ φ^[i] (⊤ : α) := iter_antitone_of_le hφ le_top (Nat.le_succ i)
    have ih := iter_sup_eq hφ t i (ht.trans hanti)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rw [Function.iterate_succ_apply'] at ht
    exact sup_eq_left.2 ht

/-- **Upper-interval transfer of a lower cell** (LevelTransfer, step 2): for `s ≥ t`, `F s B ⊔ t ≤ s` iff
`F s B ≤ s`. So HT at `s` for `F ⊔ t` is HT at `s` for `F`. -/
theorem sup_cell_iff {s t B : α} (hts : t ≤ s) : F s B ⊔ t ≤ s ↔ F s B ≤ s :=
  ⟨fun h => le_sup_left.trans h, fun h => sup_le h hts⟩

/-- **Depth 1 under `HU` alone** (frontier correction): the cited `noCycleK_cover_stage_ohBelow` takes `TK_{k−1}`;
the hinge only needs `HU_{k−1}` at the common lower element, through `noClosedCycleK_up`. -/
theorem noCycleK_cover_hu {H k : ℕ} (hn : NoChain α (H + 1)) (hu : HU F H k (k - 1))
    {s : α} (hs : height H s + 1 = k)
    (idx : α → ℕ) (S : Set α) (hSne : S.Nonempty)
    (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1)
    (hk : ∀ c ∈ S, height H c = k) (hsc : ∀ c ∈ S, s ≤ c) (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α)) :
    False :=
  noClosedCycleK_up hn hs (fun B hB hsB => hu s (by omega) B hsB hB)
    (fun c => (F c)^[idx c] (⊤ : α)) S hSne
    (fun c hc _ hA => land_capture_row (hsc c hc) le_rfl hA) hlow hk hsc hself hsucc hpred

/-- **Triangles under `HU` alone** (frontier correction, as above). -/
theorem noTriangleK_hu {H k : ℕ} (hn : NoChain α (H + 1)) (hu : HU F H k (k - 1))
    {c₁ c₂ c₃ : α} {i₁ i₂ i₃ : ℕ}
    (hc₁ : height H c₁ = k) (hc₂ : height H c₂ = k) (hc₃ : height H c₃ = k)
    (n12 : c₁ ≠ c₂) (n23 : c₂ ≠ c₃)
    (h₁ : height H ((F c₁)^[i₁] (⊤ : α)) = k + 1) (h₂ : height H ((F c₂)^[i₂] (⊤ : α)) = k + 1)
    (h₃ : height H ((F c₃)^[i₃] (⊤ : α)) = k + 1)
    (h11 : c₁ ≤ (F c₁)^[i₁] (⊤ : α)) (h21 : c₂ ≤ (F c₁)^[i₁] (⊤ : α))
    (h22 : c₂ ≤ (F c₂)^[i₂] (⊤ : α)) (h32 : c₃ ≤ (F c₂)^[i₂] (⊤ : α))
    (h33 : c₃ ≤ (F c₃)^[i₃] (⊤ : α)) (h13 : c₁ ≤ (F c₃)^[i₃] (⊤ : α))
    (d12 : (F c₁)^[i₁] (⊤ : α) ≠ (F c₂)^[i₂] (⊤ : α)) (d23 : (F c₂)^[i₂] (⊤ : α) ≠ (F c₃)^[i₃] (⊤ : α))
    (d13 : (F c₁)^[i₁] (⊤ : α) ≠ (F c₃)^[i₃] (⊤ : α)) : False := by
  set L₁ := (F c₁)^[i₁] (⊤ : α)
  set L₂ := (F c₂)^[i₂] (⊤ : α)
  set L₃ := (F c₃)^[i₃] (⊤ : α)
  have m12 : L₁ ⊓ L₂ = c₂ := meet_lines hn hc₂ h₁ h₂ d12 h21 h22
  have m13 : L₁ ⊓ L₃ = c₁ := meet_lines hn hc₁ h₁ h₃ d13 h11 h13
  set s := L₁ ⊓ L₂ ⊓ L₃ with hsdef
  have hs1 : s ≤ c₁ := by rw [← m13]; exact le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have hs2 : s ≤ c₂ := by rw [← m12]; exact inf_le_left
  have hs3 : s ≤ c₃ := by
    have m23 : L₂ ⊓ L₃ = c₃ := meet_lines hn hc₃ h₂ h₃ d23 h32 h33
    rw [← m23]; exact le_inf (inf_le_left.trans inf_le_right) inf_le_right
  have hsk : height H s < k := by
    by_contra hh
    push_neg at hh
    have e1 : s = c₁ := eq_of_le_of_height_ge hn hs1 (by omega)
    have e2 : s = c₂ := eq_of_le_of_height_ge hn hs2 (by omega)
    exact n12 (e1.symm.trans e2)
  have hx₃ : ¬ c₂ ≤ L₃ := fun h => n12 (eq_of_le_of_height_ge hn (m13 ▸ le_inf h21 h) (by omega)).symm
  have hy₂ : ¬ c₁ ≤ L₂ := fun h => n12 (eq_of_le_of_height_ge hn (m12 ▸ le_inf h11 h) (by omega))
  have hz₁ : ¬ c₃ ≤ L₁ := fun h => n23 (eq_of_le_of_height_ge hn (m12 ▸ le_inf h h32) (by omega)).symm
  have hsL₁ : s ≤ L₁ := inf_le_left.trans inf_le_left
  exact noTriangleK_core hn (s := s)
    (fun B hB hLB => hu s (by omega) B (hsL₁.trans hLB) hB)
    (fun v v1 v2 v3 => le_inf (le_inf v1 v2) v3)
    (fun A hA => land_capture_row hs1 le_rfl hA) (fun A hA => land_capture_row hs2 le_rfl hA)
    (fun A hA => land_capture_row hs3 le_rfl hA) h₁ h₂ h₃ hc₂ hc₁ hc₃ h21 h11 h22 h32 h13 h33 hx₃ hy₂ hz₁

/-! ### The bottom row's fixed point (§34.3z³⁶⁸)

`A = a F ⊥` lies below every descent point of every row, hence below every landing. If `A ≠ ⊥` the landing of a
height-`k` row `c` with `A ≰ c` is `c ⊔ A`, so two such rows cannot be joined by an exit-up edge. -/

/-- `a F ⊥` lies below `a F q` for every row `q`. -/
theorem aBot_le_a (q : α) : a F ⊥ ≤ a F q :=
  le_a ((row_a (F := F) ⊥).symm.le.trans ((F.mono bot_le) (a F ⊥)))

/-- `a F ⊥` lies below every descent point of every row. -/
theorem aBot_le_desc (q : α) (i : ℕ) : a F ⊥ ≤ (F q)^[i] (⊤ : α) :=
  (aBot_le_a q).trans (a_le_rowDesc q i)

/-- **Landings off `a F ⊥` are joins.** A height-`(k+1)` element above a height-`k` element `c` and above `A` with
`A ≰ c` equals `c ⊔ A`. -/
theorem land_eq_sup_of_not_le {H k : ℕ} (hn : NoChain α (H + 1)) {A c l : α} (hc : height H c = k)
    (hl : height H l = k + 1) (hcl : c ≤ l) (hAl : A ≤ l) (hAc : ¬ A ≤ c) : l = c ⊔ A := by
  have hlt : c < c ⊔ A := lt_of_le_of_ne le_sup_left (fun h => hAc (h ▸ le_sup_right))
  have h1 := height_strictMono hn hlt
  exact (eq_of_le_of_height_ge hn (sup_le hcl hAl) (by omega)).symm

/-- **Edge targets lie above `A`.** If both landings `λ_c`, `λ_e` (height `k + 1`) lie above `A`, `e` has height `k`,
`e ≤ λ_e`, `e ≤ λ_c` and `λ_e ≠ λ_c` (an exit-up edge `c → e`), then `A ≤ e`. -/
theorem edgeTarget_above {H k : ℕ} (hn : NoChain α (H + 1)) {A e lc le' : α}
    (he : height H e = k) (hlc : height H lc = k + 1) (hle : height H le' = k + 1)
    (hele : e ≤ le') (hAlc : A ≤ lc) (hAle : A ≤ le') (hedge : e ≤ lc) (hne : le' ≠ lc) : A ≤ e := by
  by_contra hAe
  exact hne ((land_eq_sup_of_not_le hn he hle hele hAle hAe).trans
    (land_eq_sup_of_not_le hn he hlc hedge hAlc hAe).symm)

/-- **A cycle above `A`.** Let `S` be a nonempty successor-closed set of height-`k` rows with landing map `L`
(`c ≤ L c`, `h (L c) ≤ k + 1`, every `c` has `e ∈ S` with `e ≤ L c`, `L e ≠ L c`), all landings above `A`. Then the
edge targets in `S` form a nonempty successor-closed subset whose rows all lie above `A`. -/
theorem cycle_above {H k : ℕ} (hn : NoChain α (H + 1)) {A : α} (L : α → α) (S : Set α) (hSne : S.Nonempty)
    (hlow : ∀ c ∈ S, height H (L c) ≤ k + 1) (hk : ∀ c ∈ S, height H c = k) (hself : ∀ c ∈ S, c ≤ L c)
    (hA : ∀ c ∈ S, A ≤ L c) (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ L c ∧ L e ≠ L c) :
    ∃ S' ⊆ S, S'.Nonempty ∧ (∀ c ∈ S', ∃ e ∈ S', e ≤ L c ∧ L e ≠ L c) ∧ ∀ e ∈ S', A ≤ e := by
  -- landings of nodes have height exactly `k + 1`
  have hL : ∀ c ∈ S, height H (L c) = k + 1 := by
    intro c hc
    obtain ⟨e, heS, heL, hne⟩ := hsucc c hc
    have hcL : c < L c := lt_of_le_of_ne (hself c hc) (fun h => hne (by
      have : e = c := eq_of_le_of_height_ge hn (h ▸ heL) (by rw [hk e heS, hk c hc])
      rw [this]))
    have h1 := height_strictMono hn hcL
    have h2 := hlow c hc
    have h3 := hk c hc
    omega
  refine ⟨{e | e ∈ S ∧ ∃ c ∈ S, e ≤ L c ∧ L e ≠ L c}, fun e he => he.1, ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hSne
    obtain ⟨e, heS, heL, hne⟩ := hsucc c hc
    exact ⟨e, heS, c, hc, heL, hne⟩
  · rintro c ⟨hcS, -⟩
    obtain ⟨e, heS, heL, hne⟩ := hsucc c hcS
    exact ⟨e, ⟨heS, c, hcS, heL, hne⟩, heL, hne⟩
  · rintro e ⟨heS, c, hcS, heL, hne⟩
    exact edgeTarget_above hn (hk e heS) (hL c hcS) (hL e heS) (hself e heS) (hA c hcS) (hA e heS) heL hne

/-- **A cycle forces `a F ⊥` into its own meet** (for row descents): with landings `L c = (F c)^[idx c] ⊤`, every
cycle contains a cycle all of whose rows lie above `a F ⊥`. So MaxDepth (every cycle has meet `⊥`) gives `a F ⊥ = ⊥`
whenever a cycle exists. -/
theorem cycle_above_aBot {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (S : Set α) (hSne : S.Nonempty)
    (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1) (hk : ∀ c ∈ S, height H c = k)
    (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α)) :
    ∃ S' ⊆ S, S'.Nonempty ∧
      (∀ c ∈ S', ∃ e ∈ S', e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α)) ∧
      ∀ e ∈ S', a F ⊥ ≤ e :=
  cycle_above hn (fun c => (F c)^[idx c] (⊤ : α)) S hSne hlow hk hself (fun c _ => aBot_le_desc c (idx c)) hsucc

/-- **MaxDepth in landing form, ⟸.** If every cycle inside `S` has only `⊥` as a common lower bound of its rows, then the
landings of `S` itself have only `⊥` as a common lower bound. -/
theorem landBound_bot_of_rowBound {H k : ℕ} (hn : NoChain α (H + 1)) (L : α → α) (S : Set α) (hSne : S.Nonempty)
    (hlow : ∀ c ∈ S, height H (L c) ≤ k + 1) (hk : ∀ c ∈ S, height H c = k) (hself : ∀ c ∈ S, c ≤ L c)
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ L c ∧ L e ≠ L c)
    (hmd : ∀ S' ⊆ S, S'.Nonempty → (∀ c ∈ S', ∃ e ∈ S', e ≤ L c ∧ L e ≠ L c) →
      ∀ A, (∀ e ∈ S', A ≤ e) → A = ⊥) :
    ∀ A, (∀ c ∈ S, A ≤ L c) → A = ⊥ := by
  intro A hA
  obtain ⟨S', hsub, hne, hsc, hab⟩ := cycle_above hn L S hSne hlow hk hself hA hsucc
  exact hmd S' hsub hne hsc A hab

/-- **MaxDepth in landing form, ⟹.** If the landings of `S` have only `⊥` as a common lower bound, so do its rows. -/
theorem rowBound_bot_of_landBound (L : α → α) (S : Set α) (hself : ∀ c ∈ S, c ≤ L c)
    (hland : ∀ A, (∀ c ∈ S, A ≤ L c) → A = ⊥) : ∀ A, (∀ c ∈ S, A ≤ c) → A = ⊥ :=
  fun A hA => hland A (fun c hc => (hA c hc).trans (hself c hc))

/-- Row `⊥`'s `m`-th descent point lies below every landing reached in at most `m` steps. -/
theorem botDesc_le_land {c : α} {i m : ℕ} (him : i ≤ m) : (F ⊥)^[m] (⊤ : α) ≤ (F c)^[i] (⊤ : α) :=
  (iter_antitone_of_le (F ⊥).monotone le_top him).trans (desc_mono_row bot_le i)

/-- **A cycle forces row `⊥` down within the cycle's landing time.** If every row of the cycle lands within `m` steps,
the cycle contains a sub-cycle above `(F ⊥)^[m] ⊤`. So MaxDepth gives `(F ⊥)^[m] ⊤ = ⊥`: row `⊥`'s descent reaches `⊥`
no later than the slowest landing of the cycle. -/
theorem cycle_above_botDesc {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (m : ℕ) (S : Set α)
    (hSne : S.Nonempty) (hm : ∀ c ∈ S, idx c ≤ m)
    (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1) (hk : ∀ c ∈ S, height H c = k)
    (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α)) :
    ∃ S' ⊆ S, S'.Nonempty ∧
      (∀ c ∈ S', ∃ e ∈ S', e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α)) ∧
      ∀ e ∈ S', (F ⊥)^[m] (⊤ : α) ≤ e :=
  cycle_above hn (fun c => (F c)^[idx c] (⊤ : α)) S hSne hlow hk hself (fun c hc => botDesc_le_land (hm c hc)) hsucc

/-- **Row `⊥` lands before it dies.** With HT at `⊥` (`F ⊥ B ≠ ⊥` at every high `B`), if `(F ⊥)^[m] ⊤ = ⊥` and
`⊤ ≠ ⊥`, some descent point `p = (F ⊥)^[j] ⊤` with `j < m` is nonzero, low (`h p ≤ k + 1`) and has `F ⊥ p = ⊥`. -/
theorem botDesc_lowStep {H k m : ℕ} (htop : (⊤ : α) ≠ ⊥)
    (hht : ∀ B : α, k + 2 ≤ height H B → F ⊥ B ≠ ⊥) (hm : (F ⊥)^[m] (⊤ : α) = ⊥) :
    ∃ j < m, (F ⊥)^[j] (⊤ : α) ≠ ⊥ ∧ height H ((F ⊥)^[j] (⊤ : α)) ≤ k + 1 ∧ F ⊥ ((F ⊥)^[j] (⊤ : α)) = ⊥ := by
  classical
  have hex : ∃ i, (F ⊥)^[i] (⊤ : α) = ⊥ := ⟨m, hm⟩
  set i := Nat.find hex with hi
  have hi0 : i ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← hi, h0] at this
    exact htop this
  obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hspec : (F ⊥)^[j + 1] (⊤ : α) = ⊥ := by rw [← hj, hi]; exact Nat.find_spec hex
  have hne : (F ⊥)^[j] (⊤ : α) ≠ ⊥ := Nat.find_min hex (by omega)
  have hstep : F ⊥ ((F ⊥)^[j] (⊤ : α)) = ⊥ := by rw [Function.iterate_succ_apply'] at hspec; exact hspec
  have hjm : j + 1 ≤ m := by rw [← hj, hi]; exact Nat.find_min' hex hm
  refine ⟨j, by omega, hne, ?_, hstep⟩
  by_contra hlt
  exact hht _ (by omega) hstep

end Mordor.OrbitHeight
