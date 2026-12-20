import Mordor.TopEntry
import Mordor.PointerCycle
import Mordor.DiagBackGood

/-!
# BiFixed: the bi-fixed world a ⊥ = ⊥, b ⊤ = ⊤ and the k = 2 stage reduction (§34.3z³⁷⁷, from brief run 49)

Audit lemmas and payoff lemmas of brief377. No `sorry`, no new axioms.

* `exists_le_height_eq`: below `x` every height `m ≤ h x` is attained.
* `rows_above_aBot`: every row of a cycle (each row has a predecessor with a different landing) lies above `a ⊥`.
* `aBot_height_of_cycle_hu`: under `HU_{k−1}` a cycle forces `h (a ⊥) + 2 ≤ k`; `aBot_eq_bot_of_cycle_hu2`: at
  `k = 2`, `a ⊥ = ⊥` (the frontier's "a cycle forces a ⊥ = ⊥" at k = 2, from `cycle_above_aBot`'s mechanism and
  `noCycleK_cover_hu`, with no MaxDepth hypothesis).
* `mem_one_iff_flat_of_aBot`: with `a ⊥ = ⊥`, `R_1 = Φ_⊥ = {r | F ⊥ r = ⊥}`.
* `top_mem_two_iff_of_aBot`: with `a ⊥ = ⊥`, `⊤ ∈ R_2 ⟺ F ⊥ ⊤ = ⊥ ∨ (∃ bridge) ∨ F ⊥ (b ⊤) = ⊥` (frontier §8 check;
  the first disjunct is `⊤ ∈ R_1`, excluded by HT at `⊥`).
* `top_mem_succ_iff_of_bTop` (payoff of the lead DualAB): with `b ⊤ = ⊤` the `b`-route into `R_{j+1}` adds nothing
  for `⊤`; `⊤ ∈ R_{j+1} ⟺ ⊤ ∈ R_j ∨ some full row of R_j`. This replaces `TK_j` in `top_mem_succ_iff_of_tk`.
* `top_mem_iff_full_of_bTop`: with `b ⊤ = ⊤`, `⊤ ∈ R_{j+1}` iff some full row lies in `R_j` (TK-free form of
  `top_not_mem_iff_noFull_of_tk`); `prefixed_bTop`, `prefixed_topDesc_sup` (programme C links).
* `top_mem_two_iff_bridge`: `a ⊥ = ⊥`, `b ⊤ = ⊤`, `F ⊥ ⊤ ≠ ⊥` give `⊤ ∈ R_2 ⟺ ∃ bridge`.
* `topBandK2_iff_bridge`: so under DualAB(2) TopBandK(2) and BridgeAny(2) have the same content cycle by cycle.
* `desc_le_bTop`, `edge_below_bTop`: rows below `b ⊤` descend below `b ⊤` after one step; an exit-up edge from a row
  below `b ⊤` ends below `b ⊤`. So every cycle lies entirely below `b ⊤` or has no row below it.
* `row_meets_topDesc` (programme C): every cycle row shares a point above `t` with `F t ⊤ ⊔ t` (hinge at `T = ⊤`).
* `top_mem_two_of_botDescFull` (payoff of programme B): if the last nonzero point of row `⊥`'s descent is full, `⊤`
  enters `R_2`.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- Below `x` every height `m ≤ h x` is attained. -/
theorem exists_le_height_eq {H : ℕ} (hn : NoChain α (H + 1)) :
    ∀ (d : ℕ) (x : α) (m : ℕ), height H x = m + d → ∃ y ≤ x, height H y = m
  | 0, x, m, h => ⟨x, le_rfl, by simpa using h⟩
  | d + 1, x, m, h => by
    have hc := chainTo_height (H := H) x
    rw [h, show m + (d + 1) = (m + d) + 1 by omega] at hc
    obtain ⟨y, hyx, hcy⟩ := hc
    have hxH := height_le (H := H) x
    have h1 : m + d ≤ height H y := le_height (by omega) hcy
    have h2 := height_strictMono hn hyx
    obtain ⟨z, hzy, hz⟩ := exists_le_height_eq hn d y m (by omega)
    exact ⟨z, hzy.trans hyx.le, hz⟩

/-- Height `0` is `⊥`. -/
theorem eq_bot_of_height_zero {H : ℕ} (hn : NoChain α (H + 1)) {x : α} (h : height H x = 0) : x = ⊥ := by
  by_contra hne
  have := height_strictMono hn (lt_of_le_of_ne bot_le (Ne.symm hne))
  rw [height_bot_eq_zero] at this
  omega

/-- **Every row of a cycle lies above `a ⊥`** (each row has a predecessor with a different landing). -/
theorem rows_above_aBot {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (S : Set α)
    (hland : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) = k + 1) (hk : ∀ c ∈ S, height H c = k)
    (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α)) :
    ∀ c ∈ S, a F ⊥ ≤ c := by
  intro c hc
  obtain ⟨p, hp, hcp, hne⟩ := hpred c hc
  exact edgeTarget_above hn (hk c hc) (hland p hp) (hland c hc) (hself c hc) (aBot_le_desc p (idx p))
    (aBot_le_desc c (idx c)) hcp hne

/-- **Under `HU_{k−1}` a cycle forces `h (a ⊥) ≤ k − 2`.** -/
theorem aBot_height_of_cycle_hu {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : 1 ≤ k) (hu : HU F H k (k - 1))
    (idx : α → ℕ) (S : Set α) (hSne : S.Nonempty)
    (hland : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) = k + 1) (hk : ∀ c ∈ S, height H c = k)
    (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α)) :
    height H (a F ⊥) + 2 ≤ k := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨s, hsA, hs⟩ := exists_le_height_eq hn (height H (a F ⊥) - (k - 1)) (a F ⊥) (k - 1) (by omega)
  have habove := rows_above_aBot hn idx S hland hk hself hpred
  exact noCycleK_cover_hu hn hu (s := s) (by omega) idx S hSne (fun c hc => (hland c hc).le) hk
    (fun c hc => hsA.trans (habove c hc)) hself hsucc hpred

/-- **At `k = 2`, a cycle under `HU_1` forces `a ⊥ = ⊥`.** -/
theorem aBot_eq_bot_of_cycle_hu2 {H : ℕ} (hn : NoChain α (H + 1)) (hu : HU F H 2 1)
    (idx : α → ℕ) (S : Set α) (hSne : S.Nonempty)
    (hland : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) = 2 + 1) (hk : ∀ c ∈ S, height H c = 2)
    (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α)) :
    a F ⊥ = ⊥ :=
  eq_bot_of_height_zero hn (by
    have := aBot_height_of_cycle_hu (k := 2) hn (by omega) hu idx S hSne hland hk hself hsucc hpred
    omega)

/-- `b y = ⊥ ⟺ F ⊥ y = ⊥`. -/
theorem b_eq_bot_iff {y : α} : b F y = ⊥ ↔ F ⊥ y = ⊥ := by
  constructor
  · intro h; have := col_b (F := F) y; rw [h] at this; exact this
  · intro h; exact le_bot_iff.1 (b_le (le_of_eq h))

/-- `a x = ⊤ ⟺ F x ⊤ = ⊤` (full rows). -/
theorem a_eq_top_iff {x : α} : a F x = ⊤ ↔ F x (⊤ : α) = ⊤ := by
  constructor
  · intro h; have := row_a (F := F) x; rw [h] at this; exact this
  · intro h; exact top_le_iff.1 (le_a (le_of_eq h.symm))

/-- **With `a ⊥ = ⊥`, `R_1` is the flat set over `⊥`.** -/
theorem mem_one_iff_flat_of_aBot (haB : a F ⊥ = ⊥) {r : α} : r ∈ Rk F 1 ↔ F ⊥ r = ⊥ := by
  have h0 : ∀ w : α, w ∈ Rk F 0 ↔ w = ⊥ := fun w => by
    show w ∈ Set.Iic (⊥ : α) ↔ _; simp
  constructor
  · intro hr
    rcases mem_succ_iff.1 hr with h | ⟨x, hx, hxa⟩ | hb
    · rw [(h0 r).1 h]; exact le_bot_iff.1 ((F ⊥).mono bot_le |>.trans (by
        have := row_a (F := F) ⊥; rw [haB] at this; exact this.le))
    · rw [(h0 x).1 hx, haB] at hxa
      rw [le_bot_iff.1 hxa]
      have := row_a (F := F) ⊥; rw [haB] at this; exact this
    · exact b_eq_bot_iff.1 ((h0 _).1 hb)
  · intro h
    exact mem_succ_iff.2 (Or.inr (Or.inr ((h0 _).2 (b_eq_bot_iff.2 h))))

/-- **Frontier §8 check.** With `a ⊥ = ⊥`: `⊤ ∈ R_2` iff `F ⊥ ⊤ = ⊥` (that is `⊤ ∈ R_1`), or the flat set `Φ_⊥` has a
full point (a bridge), or `b ⊤ ∈ Φ_⊥`. -/
theorem top_mem_two_iff_of_aBot (haB : a F ⊥ = ⊥) :
    (⊤ : α) ∈ Rk F 2 ↔
      F ⊥ (⊤ : α) = ⊥ ∨ (∃ r, F ⊥ r = ⊥ ∧ F r (⊤ : α) = ⊤) ∨ F ⊥ (b F (⊤ : α)) = ⊥ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, mem_succ_iff, mem_one_iff_flat_of_aBot haB, mem_one_iff_flat_of_aBot haB]
  constructor
  · rintro (h | ⟨x, hx, hxa⟩ | h)
    · exact Or.inl h
    · rw [mem_one_iff_flat_of_aBot haB] at hx
      exact Or.inr (Or.inl ⟨x, hx, a_eq_top_iff.1 (top_le_iff.1 hxa)⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨r, hr, hf⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨r, (mem_one_iff_flat_of_aBot haB).2 hr, (a_eq_top_iff.2 hf).ge⟩)
    · exact Or.inr (Or.inr h)

/-- **Payoff of DualAB.** With `b ⊤ = ⊤`, `⊤` enters `R_{j+1}` only through a full row of `R_j`. -/
theorem top_mem_succ_iff_of_bTop (hbT : b F (⊤ : α) = ⊤) {j : ℕ} :
    (⊤ : α) ∈ Rk F (j + 1) ↔ (⊤ : α) ∈ Rk F j ∨ ∃ r ∈ Rk F j, F r (⊤ : α) = ⊤ := by
  rw [mem_succ_iff, hbT]
  constructor
  · rintro (h | ⟨x, hx, hxa⟩ | h)
    · exact Or.inl h
    · exact Or.inr ⟨x, hx, a_eq_top_iff.1 (top_le_iff.1 hxa)⟩
    · exact Or.inl h
  · rintro (h | ⟨r, hr, hf⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨r, hr, (a_eq_top_iff.2 hf).ge⟩)

/-- **The self-dual form at `k = 2`.** `a ⊥ = ⊥`, `b ⊤ = ⊤`, `F ⊥ ⊤ ≠ ⊥`: `⊤ ∈ R_2` iff a bridge exists. -/
theorem top_mem_two_iff_bridge (haB : a F ⊥ = ⊥) (hbT : b F (⊤ : α) = ⊤) (hT : F ⊥ (⊤ : α) ≠ ⊥) :
    (⊤ : α) ∈ Rk F 2 ↔ ∃ r, F ⊥ r = ⊥ ∧ F r (⊤ : α) = ⊤ := by
  rw [top_mem_two_iff_of_aBot haB, hbT]
  constructor
  · rintro (h | h | h)
    · exact absurd h hT
    · exact h
    · exact absurd h hT
  · intro h; exact Or.inr (Or.inl h)

/-- **TopBandK(2) and BridgeAny(2) agree under DualAB(2)**, for any cycle predicate `Cyc` that forces `a ⊥ = ⊥` and
`b ⊤ = ⊤`: excluding cycles by `⊤ ∉ R_2` is excluding them by "no bridge". -/
theorem topBandK2_iff_bridge (Cyc : Prop) (haB : Cyc → a F ⊥ = ⊥) (hbT : Cyc → b F (⊤ : α) = ⊤)
    (hT : F ⊥ (⊤ : α) ≠ ⊥) :
    ((⊤ : α) ∉ Rk F 2 → ¬ Cyc) ↔ ((∀ r, F ⊥ r = ⊥ → F r (⊤ : α) ≠ ⊤) → ¬ Cyc) := by
  constructor
  · intro h hno hc
    exact h (fun hm => by
      obtain ⟨r, hr, hf⟩ := (top_mem_two_iff_bridge (haB hc) (hbT hc) hT).1 hm
      exact hno r hr hf) hc
  · intro h hno hc
    exact h (fun r hr hf => hno ((top_mem_two_iff_bridge (haB hc) (hbT hc) hT).2 ⟨r, hr, hf⟩)) hc

/-- **Rows below `b ⊤` descend below `b ⊤`** after one step. -/
theorem desc_le_bTop {c : α} (hc : c ≤ b F (⊤ : α)) : ∀ i, (F c)^[i + 1] (⊤ : α) ≤ b F (⊤ : α)
  | 0 => by
    show F c (⊤ : α) ≤ b F ⊤
    exact (F.mono hc ⊤).trans (col_b (F := F) ⊤).le
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact ((F c).mono le_top).trans (desc_le_bTop hc 0)

/-- **Exit-up edges do not leave `↓ b ⊤`.** If `c ≤ b ⊤`, its landing is a proper descent point (`idx c ≥ 1`) and
`e ≤ λ_c`, then `e ≤ b ⊤`. So the rows below `b ⊤` form a successor-closed set: a cycle meeting `↓ b ⊤` lies in it. -/
theorem edge_below_bTop {c e : α} {i : ℕ} (hc : c ≤ b F (⊤ : α)) (hi : 1 ≤ i) (he : e ≤ (F c)^[i] (⊤ : α)) :
    e ≤ b F (⊤ : α) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact he.trans (desc_le_bTop hc j)

/-- **Payoff of programme B (LimitWitness).** With HT at `⊥` (high columns), `⊤ ≠ ⊥` and row `⊥`'s descent
reaching `⊥` (forced by a cycle at `k = 2`, `aBot_eq_bot_of_cycle_hu2`), if every nonzero descent point `p` of row
`⊥` with `F ⊥ p = ⊥` is full, then `⊤ ∈ R_2`. -/
theorem top_mem_two_of_botDescFull {H k m : ℕ} (htop : (⊤ : α) ≠ ⊥)
    (hht : ∀ B : α, k + 2 ≤ height H B → F ⊥ B ≠ ⊥) (hm : (F ⊥)^[m] (⊤ : α) = ⊥)
    (hfull : ∀ j, (F ⊥)^[j] (⊤ : α) ≠ ⊥ → F ⊥ ((F ⊥)^[j] (⊤ : α)) = ⊥ → F ((F ⊥)^[j] (⊤ : α)) (⊤ : α) = ⊤) :
    (⊤ : α) ∈ Rk F 2 := by
  obtain ⟨j, -, hne, -, hstep⟩ := botDesc_lowStep (H := H) (k := k) htop hht hm
  exact top_mem_two_of_bridge hstep (hfull j hne hstep)

/-- **Every cycle row meets the global point `F t ⊤ ⊔ t` above `t`** (hinge at `T = ⊤`; no least prefixed element, no
named place). For consecutive rows `p → c` (`c ≤ λ_p`, `λ_c ≰ λ_p`, both rows above `t`, HT at `t` above `λ_p`), some
`ψ` with `t < ψ ≤ c` lies below `F t ⊤ ⊔ t`. At `k = 2`, `t = ⊥`: every row of a cycle shares a nonzero point with
`F ⊥ ⊤`, the first step of both Kleene chains (row `⊥` descending from `⊤`, column `⊤` ascending from `⊥`). -/
theorem row_meets_topDesc {H k : ℕ} (hn : NoChain α (H + 1)) {t p c : α} {ip ic : ℕ}
    (hht : ∀ B, k + 1 < height H B → (F p)^[ip] (⊤ : α) ≤ B → ¬ F t B ≤ t)
    (htp : t ≤ p) (htc : t ≤ c) (hp : height H ((F p)^[ip] (⊤ : α)) = k + 1)
    (hcL : height H ((F c)^[ic] (⊤ : α)) ≤ k + 1) (hc : height H c = k)
    (hcp : c ≤ (F p)^[ip] (⊤ : α)) (hcc : c ≤ (F c)^[ic] (⊤ : α))
    (hne : ¬ (F c)^[ic] (⊤ : α) ≤ (F p)^[ip] (⊤ : α)) :
    ∃ ψ, t < ψ ∧ ψ ≤ c ∧ ψ ≤ F t (⊤ : α) ⊔ t :=
  hingeK_gen hn hht (fun _ hA => land_capture_row htp le_rfl hA) (fun _ hA => land_capture_row htc le_rfl hA)
    hp hcL hc htc hcp hcc hne le_top le_top le_top

/-- **Under DualAB, `⊤ ∈ R_j` iff `R_{j−1}` has a full row** (for `j ≥ 1`): the `TK`-free form of
`top_not_mem_iff_noFull_of_tk`. So with `b ⊤ = ⊤`, TopBandK(k) (`⊤ ∉ R_k`) is TopBandA(k): no full row in `R_{k−1}`. -/
theorem top_mem_iff_full_of_bTop (hbT : b F (⊤ : α) = ⊤) (htop0 : (⊤ : α) ≠ ⊥) :
    ∀ j, (⊤ : α) ∈ Rk F (j + 1) ↔ ∃ r ∈ Rk F j, F r (⊤ : α) = ⊤
  | 0 => by
    rw [top_mem_succ_iff_of_bTop hbT]
    constructor
    · rintro (h | h)
      · exact absurd (le_bot_iff.1 (show (⊤ : α) ∈ Set.Iic (⊥ : α) from h)) htop0
      · exact h
    · exact Or.inr
  | j + 1 => by
    rw [top_mem_succ_iff_of_bTop hbT, top_mem_iff_full_of_bTop hbT htop0 j]
    constructor
    · rintro (⟨r, hr, hf⟩ | h)
      · exact ⟨r, Rk_mono (Nat.le_succ j) hr, hf⟩
      · exact h
    · exact Or.inr

/-- `b ⊤` is prefixed for every row below it: `t ≤ b ⊤ → F t (b ⊤) ≤ b ⊤`. With `desc_le_bTop`: a cycle lying below
`b ⊤ < ⊤` has a proper `F_t`-prefixed upper bound of its lines (so PrefixTop excludes it). -/
theorem prefixed_bTop {t : α} (ht : t ≤ b F (⊤ : α)) : F t (b F (⊤ : α)) ≤ b F (⊤ : α) :=
  (((F.mono ht) (b F (⊤ : α))).trans ((F (b F (⊤ : α))).mono le_top)).trans (col_b (F := F) ⊤).le

/-- `F t ⊤ ⊔ J` is `F_t`-prefixed for every `J`: the least `F_t`-prefixed element above the lines lies below
`F t ⊤ ⊔ ⋁ lines`. -/
theorem prefixed_topDesc_sup (t J : α) : F t (F t (⊤ : α) ⊔ J) ≤ F t (⊤ : α) ⊔ J :=
  ((F t).mono le_top).trans le_sup_left

/-- **TopBandK ⟹ TopBandA's hypotheses, unconditionally** (§34.3z³⁷⁷): a full row `r ∈ R_j` has `a r = ⊤`, so `⊤ ∈ R_{j+1}`.
Hence TopBandA(k) ("HU_{k−1} ∧ no full row in R_{k−1} ⟹ no cycle") implies TopBandK(k). -/
theorem noFull_of_top_not_mem {j : ℕ} (h : (⊤ : α) ∉ Rk F (j + 1)) : ∀ r ∈ Rk F j, F r (⊤ : α) ≠ ⊤ := by
  intro r hr hfull
  exact h (mem_succ_iff.2 (Or.inr (Or.inl ⟨r, hr, by rw [a_eq_top_iff.2 hfull]⟩)))

/-- Under `b ⊤ = ⊤`, "no full row in R_j" gives `⊤ ∉ R_{j+1}` (the converse of `noFull_of_top_not_mem`). -/
theorem top_not_mem_of_noFull (hbT : b F (⊤ : α) = ⊤) (htop0 : (⊤ : α) ≠ ⊥) {j : ℕ}
    (h : ∀ r ∈ Rk F j, F r (⊤ : α) ≠ ⊤) : (⊤ : α) ∉ Rk F (j + 1) := by
  intro hm
  obtain ⟨r, hr, hf⟩ := (top_mem_iff_full_of_bTop hbT htop0 j).1 hm
  exact h r hr hf

/-- **The world gives TopBandA's hypotheses** (§34.3z³⁷⁷): `HU_{k−1}` and no full row in `R_{k−1}`. Needs no `b ⊤ = ⊤`:
`topBandK_hyp_of_world` gives `⊤ ∉ R_k`, and `noFull_of_top_not_mem` turns it into no full row. -/
theorem topBandA_hyp_of_world {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) (htop : (⊤ : α) ∉ Rk F (k + 1)) :
    HU F H k (k - 1) ∧ ∀ r ∈ Rk F (k - 1), F r (⊤ : α) ≠ ⊤ := by
  obtain ⟨hu, hk'⟩ := topBandK_hyp_of_world IH hn hk hk1 htop
  refine ⟨hu, noFull_of_top_not_mem ?_⟩
  rwa [Nat.sub_add_cancel hk]

/-- C1 in the world from TopBandA (§34.3z³⁷⁷). -/
theorem c1World_of_topBandA {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (Cyc : Prop) (hTBA : HU F H k (k - 1) → (∀ r ∈ Rk F (k - 1), F r (⊤ : α) ≠ ⊤) → ¬ Cyc)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) (htop : (⊤ : α) ∉ Rk F (k + 1)) : ¬ Cyc :=
  let h := topBandA_hyp_of_world IH hn hk hk1 htop
  hTBA h.1 h.2

/-- **JoinTop kills DualAB's inside case** (§34.3z³⁷⁷). Let `S` be a successor-closed set of rows with landing indices
`idx c ≥ 1` (edge `c → e` when `e ≤ λ_c`). If the lines of every nonempty successor-closed subset of `S` join to `⊤`
(JoinTop), then any row of `S` below `b ⊤` forces `b ⊤ = ⊤`: the rows of `S` below `b ⊤` are successor-closed
(`edge_below_bTop`) and their lines lie below `b ⊤` (`desc_le_bTop`). -/
theorem bTop_eq_top_of_joinTop (idx : α → ℕ) (S : Set α) (hidx : ∀ c ∈ S, 1 ≤ idx c)
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α))
    (hJ : ∀ T ⊆ S, T.Nonempty → (∀ c ∈ T, ∃ e ∈ T, e ≤ (F c)^[idx c] (⊤ : α)) →
      (⨆ c ∈ T, (F c)^[idx c] (⊤ : α)) = ⊤)
    {c₀ : α} (hc₀ : c₀ ∈ S) (hc₀v : c₀ ≤ b F (⊤ : α)) : b F (⊤ : α) = ⊤ := by
  set T : Set α := {c | c ∈ S ∧ c ≤ b F (⊤ : α)} with hT
  have hTS : T ⊆ S := fun c hc => hc.1
  have hline : ∀ c ∈ T, (F c)^[idx c] (⊤ : α) ≤ b F (⊤ : α) := by
    intro c hc
    obtain ⟨j, hj⟩ : ∃ j, idx c = j + 1 := ⟨idx c - 1, by have := hidx c hc.1; omega⟩
    rw [hj]; exact desc_le_bTop hc.2 j
  have hTsucc : ∀ c ∈ T, ∃ e ∈ T, e ≤ (F c)^[idx c] (⊤ : α) := by
    intro c hc
    obtain ⟨e, heS, he⟩ := hsucc c hc.1
    exact ⟨e, ⟨heS, edge_below_bTop hc.2 (hidx c hc.1) he⟩, he⟩
  have hJT := hJ T hTS ⟨c₀, hc₀, hc₀v⟩ hTsucc
  have hle : (⨆ c ∈ T, (F c)^[idx c] (⊤ : α)) ≤ b F (⊤ : α) := iSup₂_le hline
  rw [hJT] at hle
  exact top_le_iff.1 hle

/-- **EdgeJoinFull(k) ⟹ TopBandA(k)** (§34.3z³⁷⁹). `IsCyc S` is any cycle predicate, `Edge` any edge relation and
`J c e` any element attached to an edge (in the probes: `λ_c ⊔ λ_e`). If under `HU_{k−1}` every cycle has an edge
whose `J` lies above a full row of `R_{k−1}`, then `HU_{k−1}` with no full row in `R_{k−1}` excludes every cycle. -/
theorem topBandA_of_edgeJoinFull {H k : ℕ} (IsCyc : Set α → Prop) (Edge : α → α → Prop) (J : α → α → α)
    (hEJF : HU F H k (k - 1) → ∀ S, IsCyc S →
      ∃ c ∈ S, ∃ e ∈ S, Edge c e ∧ ∃ r ∈ Rk F (k - 1), F r (⊤ : α) = ⊤ ∧ r ≤ J c e) :
    HU F H k (k - 1) → (∀ r ∈ Rk F (k - 1), F r (⊤ : α) ≠ ⊤) → ¬ ∃ S, IsCyc S := by
  rintro hu hnf ⟨S, hS⟩
  obtain ⟨-, -, -, -, -, r, hr, hf, -⟩ := hEJF hu S hS
  exact hnf r hr hf

/-- **C1 in the world from EdgeJoinFull** (§34.3z³⁷⁹): the ladder placement C1(world) ⟸ TopBandA ⟸ EdgeJoinFull. -/
theorem c1World_of_edgeJoinFull {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (IsCyc : Set α → Prop) (Edge : α → α → Prop) (J : α → α → α)
    (hEJF : HU F H k (k - 1) → ∀ S, IsCyc S →
      ∃ c ∈ S, ∃ e ∈ S, Edge c e ∧ ∃ r ∈ Rk F (k - 1), F r (⊤ : α) = ⊤ ∧ r ≤ J c e)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) (htop : (⊤ : α) ∉ Rk F (k + 1)) : ¬ ∃ S, IsCyc S :=
  c1World_of_topBandA IH hn hk _ (topBandA_of_edgeJoinFull IsCyc Edge J hEJF) hk1 htop

end Mordor.OrbitHeight
