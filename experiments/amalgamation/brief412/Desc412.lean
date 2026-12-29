import Mordor

/-!
# Desc412 (brief run 63): the F♯ normal form and the descent-crossing payoffs

* `iterate_top_antitone`: a descent `(F q)^[i] ⊤` is antitone in `i`.
* `hingeTop_le_of_cross`, `hingeTop_le_of_descCross` (**EdgeCross ⟹ AllLow at the item**): if a row `q ≥ t` has a
  descent step `w₀ ↦ F q w₀` with `L₀ ⊔ L₁ ≤ w₀` and `F q w₀ ≤ J`, then `hingeTop F t L₀ L₁ ≤ J`.
* `botJ_le_of_cross`, `botJ_le_of_descCross` (**RowCross ⟹ PJ**): a step from above `J` to below `J` gives `F ⊥ J ≤ J`.
* `le_bJ_of_descCross_closed`: HingeOut-BJ_closed(2) from DescCross (EdgeCross at every item ∧ RowCross), via
  `le_bJ_of_hingeOut_closed` (DarkGlue.lean), the two distributive facts still hypotheses.
* `fsharp` (**F♯ normal form**): for data `D q d v` ("F q d = v is fixed") the greatest monotone map through the
  data, `F♯ x y = ⨅ {v | D q d v, x ≤ q, y ≤ d}`; `le_fsharp`, `fsharp_eq`.
* `descData`, `fsharp_desc_eq`, `fsharp_iterate`: with the data = the descents of the rows of `S` (pairwise
  incomparable), `F♯` has the same descents (so the same lines, edges, items, `J`), lies above `F`, and
  `fsharp_hingeTop_le`, `fsharp_hingeOut`, `fsharp_hu0`, `fsharp_botJ` transfer HO and HU_0 up and AllLow and PJ down.
  So HingeAllLow(2) ∧ HingePJ(2) need only be proved for descent-determined maps (`fsharp_reduction`).
* (after the probes of brief run 63: HingeAllLow(2) and HingePJ(2) are both refuted at 56 elements, closed S)
  `phub_of_rowFloor`, `rowFloor_of_le`, `le_bJ_of_jout_phub`, `le_bJ_of_jout_rowFloor`: J ≤ b(J) from JOut and the hub
  "every row of S has an atom below F ⊥ J" (PHub), which replaces HingePJ in `rows_le_of_jout_closed`; PHub follows
  from HU_0 and RowFloor (for each row c some y ≤ J of height ≥ 4 whose common atoms `a ≤ F t y` all lie below c), and
  RowFloor transfers down from F♯.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α]

section payoff

variable {F : α →o α →o α}

/-- One descent step goes down. -/
theorem iterate_top_succ_le (q : α) (k : ℕ) : (F q)^[k + 1] (⊤ : α) ≤ (F q)^[k] (⊤ : α) := by
  induction k with
  | zero => exact le_top
  | succ k ih =>
    have e1 : (F q)^[k + 1 + 1] (⊤ : α) = F q ((F q)^[k + 1] (⊤ : α)) := Function.iterate_succ_apply' _ _ _
    have e2 : (F q)^[k + 1] (⊤ : α) = F q ((F q)^[k] (⊤ : α)) := Function.iterate_succ_apply' _ _ _
    rw [e1]
    exact ((F q).mono ih).trans e2.symm.le

/-- A descent from `⊤` is antitone. -/
theorem iterate_top_antitone (q : α) {m n : ℕ} (h : m ≤ n) : (F q)^[n] (⊤ : α) ≤ (F q)^[m] (⊤ : α) :=
  (antitone_nat_of_succ_le (f := fun k => (F q)^[k] (⊤ : α)) (fun k => iterate_top_succ_le (F := F) q k)) h

/-- **EdgeCross ⟹ the hinge top is below `J`.** -/
theorem hingeTop_le_of_cross {t q L₀ L₁ J w₀ : α} (htq : t ≤ q) (hA : L₀ ⊔ L₁ ≤ w₀)
    (hdec : F q w₀ ≤ w₀) (h₀ : L₀ ≤ J) (h₁ : L₁ ≤ J) (hw : F q w₀ ≤ J) :
    hingeTop F t L₀ L₁ ≤ J := by
  have hT : L₀ ⊔ L₁ ⊔ F q w₀ ≤ w₀ := sup_le hA hdec
  refine (hingeTop_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left) ?_).trans
    (sup_le (sup_le h₀ h₁) hw)
  calc F t (L₀ ⊔ L₁ ⊔ F q w₀) ≤ F q (L₀ ⊔ L₁ ⊔ F q w₀) := (F.mono htq) _
    _ ≤ F q w₀ := (F q).mono hT
    _ ≤ L₀ ⊔ L₁ ⊔ F q w₀ := le_sup_right

/-- EdgeCross in descent form: a step `d_i ↦ d_{i+1}` of a row `q ≥ t` from above `L₀ ⊔ L₁` to below `J`. -/
theorem hingeTop_le_of_descCross {t q L₀ L₁ J : α} {i : ℕ} (htq : t ≤ q)
    (hA : L₀ ⊔ L₁ ≤ (F q)^[i] (⊤ : α)) (h₀ : L₀ ≤ J) (h₁ : L₁ ≤ J) (hw : (F q)^[i + 1] (⊤ : α) ≤ J) :
    hingeTop F t L₀ L₁ ≤ J := by
  rw [Function.iterate_succ_apply'] at hw
  have hdec : F q ((F q)^[i] (⊤ : α)) ≤ (F q)^[i] (⊤ : α) := by
    have := iterate_top_antitone (F := F) q (Nat.le_succ i)
    rwa [Function.iterate_succ_apply'] at this
  exact hingeTop_le_of_cross htq hA hdec h₀ h₁ hw

/-- **RowCross ⟹ PJ.** -/
theorem botJ_le_of_cross {q J w₀ : α} (hJw : J ≤ w₀) (hw : F q w₀ ≤ J) : F ⊥ J ≤ J :=
  ((F.mono bot_le) J).trans (((F q).mono hJw).trans hw)

theorem botJ_le_of_descCross {q J : α} {i : ℕ} (hJw : J ≤ (F q)^[i] (⊤ : α))
    (hw : (F q)^[i + 1] (⊤ : α) ≤ J) : F ⊥ J ≤ J := by
  rw [Function.iterate_succ_apply'] at hw
  exact botJ_le_of_cross hJw hw

/-- **HingeOut-BJ_closed(2) from DescCross.** `le_bJ_of_hingeOut_closed` with HingeAllLow replaced by EdgeCross (at
every hinge item, the source or the target row has a descent step from above `λ_p ⊔ λ_c` to below `J`) and HingePJ by
RowCross (some row of `S` has a descent step from above `J` to below `J`). -/
theorem le_bJ_of_descCross_closed {H : ℕ} (hn : NoChain α (H + 1)) (S : Set α) (hS : S.Finite)
    (ix : α → ℕ) {J : α}
    (hk : ∀ c ∈ S, height H c = 2)
    (hself : ∀ c ∈ S, c ≤ (F c)^[ix c] (⊤ : α))
    (hlow : ∀ c ∈ S, height H ((F c)^[ix c] (⊤ : α)) ≤ 3)
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[ix c] (⊤ : α) ∧ (F e)^[ix e] (⊤ : α) ≠ (F c)^[ix c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[ix p] (⊤ : α) ∧ (F c)^[ix c] (⊤ : α) ≠ (F p)^[ix p] (⊤ : α))
    (hu0 : ∀ B, 3 < height H B → ¬ F ⊥ B ≤ ⊥)
    (hout : ∀ p ∈ S, ∀ c ∈ S, c ≤ (F p)^[ix p] (⊤ : α) → (F c)^[ix c] (⊤ : α) ≠ (F p)^[ix p] (⊤ : α) →
      ∀ t, height H t = 1 → t ≤ p → t ≤ c →
        c ≤ F t (hingeTop F t ((F p)^[ix p] (⊤ : α)) ((F c)^[ix c] (⊤ : α))) ⊔ t)
    (hmeet : ∀ p ∈ S, ∀ c ∈ S, c ≤ (F p)^[ix p] (⊤ : α) → (F c)^[ix c] (⊤ : α) ≠ (F p)^[ix p] (⊤ : α) →
      ∃ t, height H t = 1 ∧ t ≤ p ∧ t ≤ c)
    (htwo : ∀ c ∈ S, ∀ a₁ a₂ a₃, height H a₁ = 1 → height H a₂ = 1 → height H a₃ = 1 →
      a₁ ≤ c → a₂ ≤ c → a₃ ≤ c → a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃)
    (hJ : ∀ c ∈ S, (F c)^[ix c] (⊤ : α) ≤ J)
    (hsup : ∀ y, (∀ c ∈ S, (F c)^[ix c] (⊤ : α) ≤ y) → J ≤ y)
    (hedge : ∀ p ∈ S, ∀ c ∈ S, c ≤ (F p)^[ix p] (⊤ : α) → (F c)^[ix c] (⊤ : α) ≠ (F p)^[ix p] (⊤ : α) →
      ∀ t, height H t = 1 → t ≤ p → t ≤ c →
        ∃ q ∈ ({p, c} : Set α), ∃ i, (F p)^[ix p] (⊤ : α) ⊔ (F c)^[ix c] (⊤ : α) ≤ (F q)^[i] (⊤ : α) ∧
          (F q)^[i + 1] (⊤ : α) ≤ J)
    (hrow : ∃ q ∈ S, ∃ i, J ≤ (F q)^[i] (⊤ : α) ∧ (F q)^[i + 1] (⊤ : α) ≤ J) : J ≤ b F J := by
  refine le_bJ_of_hingeOut_closed hn S hS ix hk hself hlow hsucc hpred hu0 hout hmeet htwo hJ hsup ?_ ?_
  · intro p hp c hc h1 h2 t ht htp htc
    obtain ⟨q, hq, i, hA, hw⟩ := hedge p hp c hc h1 h2 t ht htp htc
    have htq : t ≤ q := by
      rcases hq with rfl | hq
      · exact htp
      · rw [Set.mem_singleton_iff] at hq; exact hq ▸ htc
    exact hingeTop_le_of_descCross htq hA (hJ p hp) (hJ c hc) hw
  · obtain ⟨q, -, i, hJw, hw⟩ := hrow
    exact botJ_le_of_descCross hJw hw

end payoff

section fsharp

/-- **F♯**: the greatest monotone map through the data `D q d v` (read: `F q d = v`). -/
noncomputable def fsharp (D : α → α → α → Prop) : α →o α →o α where
  toFun x :=
    { toFun := fun y => sInf {v | ∃ q d, D q d v ∧ x ≤ q ∧ y ≤ d}
      monotone' := fun _ _ hy => sInf_le_sInf fun _ ⟨q, d, hD, hx, hy'⟩ => ⟨q, d, hD, hx, hy.trans hy'⟩ }
  monotone' := fun _ _ hx _ => sInf_le_sInf fun _ ⟨q, d, hD, hx', hy⟩ => ⟨q, d, hD, hx.trans hx', hy⟩

theorem fsharp_apply (D : α → α → α → Prop) (x y : α) :
    fsharp D x y = sInf {v | ∃ q d, D q d v ∧ x ≤ q ∧ y ≤ d} := rfl

variable {F : α →o α →o α}

/-- Every monotone map through the data lies below `F♯`. -/
theorem le_fsharp {D : α → α → α → Prop} (hD : ∀ q d v, D q d v → F q d = v) (x y : α) :
    F x y ≤ fsharp D x y :=
  le_sInf fun _ ⟨q, d, hv, hx, hy⟩ => (hD q d _ hv) ▸ ((F.mono hx) y).trans ((F q).mono hy)

/-- `F♯` takes the datum's value when the data are consistent above it. -/
theorem fsharp_eq {D : α → α → α → Prop} {q d v : α} (hv : D q d v)
    (hmin : ∀ q' d' v', D q' d' v' → q ≤ q' → d ≤ d' → v ≤ v') : fsharp D q d = v :=
  le_antisymm (sInf_le ⟨q, d, hv, le_rfl, le_rfl⟩) (le_sInf fun _ ⟨q', d', h', hq, hd⟩ => hmin q' d' _ h' hq hd)

/-- The descent data of the rows of `S`: `F q d_i = d_{i+1}` for `i < ix q`. -/
def descData (F : α →o α →o α) (S : Set α) (ix : α → ℕ) (q d v : α) : Prop :=
  q ∈ S ∧ ∃ i < ix q, d = (F q)^[i] (⊤ : α) ∧ v = (F q)^[i + 1] (⊤ : α)

theorem descData_val {S : Set α} {ix : α → ℕ} {q d v : α} (h : descData F S ix q d v) : F q d = v := by
  obtain ⟨-, i, -, rfl, rfl⟩ := h
  rw [Function.iterate_succ_apply']

/-- `F♯` reproduces each descent step of a row of `S` (rows of `S` pairwise incomparable). -/
theorem fsharp_desc_eq {S : Set α} {ix : α → ℕ} (hanti : ∀ q ∈ S, ∀ q' ∈ S, q ≤ q' → q = q')
    {q : α} (hq : q ∈ S) {i : ℕ} (hi : i < ix q) :
    fsharp (descData F S ix) q ((F q)^[i] (⊤ : α)) = (F q)^[i + 1] (⊤ : α) := by
  refine fsharp_eq ⟨hq, i, hi, rfl, rfl⟩ ?_
  rintro q' d' v' ⟨hq', i', -, rfl, rfl⟩ hqq hd
  obtain rfl := hanti q hq q' hq' hqq
  rcases le_or_gt i' i with h | h
  · exact iterate_top_antitone q (Nat.succ_le_succ h)
  · have hle : (F q)^[i'] (⊤ : α) ≤ (F q)^[i] (⊤ : α) := iterate_top_antitone q h.le
    have heq : (F q)^[i'] (⊤ : α) = (F q)^[i] (⊤ : α) := le_antisymm hle hd
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq]

/-- `F♯` has the same descents as `F` on the rows of `S`, up to `ix q` (hence the same lines). -/
theorem fsharp_iterate {S : Set α} {ix : α → ℕ} (hanti : ∀ q ∈ S, ∀ q' ∈ S, q ≤ q' → q = q')
    {q : α} (hq : q ∈ S) : ∀ i ≤ ix q, (fsharp (descData F S ix) q)^[i] (⊤ : α) = (F q)^[i] (⊤ : α) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hi)]
    exact fsharp_desc_eq hanti hq hi

/-- A pointwise larger map has a larger hinge top. -/
theorem hingeTop_mono_map {G : α →o α →o α} (hFG : ∀ x y, F x y ≤ G x y) (s L₀ L₁ : α) :
    hingeTop F s L₀ L₁ ≤ hingeTop G s L₀ L₁ := by
  obtain ⟨h₀, h₁, hp⟩ := hingeTop_spec (F := G) s L₀ L₁
  exact hingeTop_le h₀ h₁ ((hFG s _).trans hp)

/-- The hinge output at the hinge top transfers to a pointwise larger map. -/
theorem hingeOut_mono_map {G : α →o α →o α} (hFG : ∀ x y, F x y ≤ G x y) {s L₀ L₁ c : α}
    (hout : c ≤ F s (hingeTop F s L₀ L₁) ⊔ s) : c ≤ G s (hingeTop G s L₀ L₁) ⊔ s := by
  obtain ⟨h₀, h₁, hp⟩ := hingeTop_spec (F := G) s L₀ L₁
  exact (hingeOut_iff_top.mpr hout _ h₀ h₁ ((hFG s _).trans hp)).trans (sup_le_sup_right (hFG s _) s)

/-- **F♯ reduction.** For a set `S` of pairwise incomparable rows (e.g. all of height 2), `G = F♯` of the descent
data lies above `F`, has the same descents up to `ix`, carries HU_0 and the hinge outputs of `F`, and its hinge tops
and `G ⊥ J` bound those of `F`. Hence HingeAllLow(2) ∧ HingePJ(2) (and every statement whose failure is preserved
upward, e.g. EdgeCross, RowCross) hold for all `F` as soon as they hold for the descent-determined maps
`G t y = ⨅ {d_{i+1}(q) | q ∈ S, t ≤ q, y ≤ d_i(q)}`. -/
theorem fsharp_reduction {S : Set α} {ix : α → ℕ} (hanti : ∀ q ∈ S, ∀ q' ∈ S, q ≤ q' → q = q') :
    (∀ x y, F x y ≤ fsharp (descData F S ix) x y) ∧
    (∀ q ∈ S, ∀ i ≤ ix q, (fsharp (descData F S ix) q)^[i] (⊤ : α) = (F q)^[i] (⊤ : α)) ∧
    (∀ s L₀ L₁, hingeTop F s L₀ L₁ ≤ hingeTop (fsharp (descData F S ix)) s L₀ L₁) ∧
    (∀ s L₀ L₁ c, c ≤ F s (hingeTop F s L₀ L₁) ⊔ s →
      c ≤ fsharp (descData F S ix) s (hingeTop (fsharp (descData F S ix)) s L₀ L₁) ⊔ s) ∧
    (∀ B, ¬ F ⊥ B ≤ ⊥ → ¬ fsharp (descData F S ix) ⊥ B ≤ ⊥) ∧
    (∀ J, fsharp (descData F S ix) ⊥ J ≤ J → F ⊥ J ≤ J) := by
  have hle : ∀ x y, F x y ≤ fsharp (descData F S ix) x y := le_fsharp fun _ _ _ h => descData_val h
  refine ⟨hle, fun q hq => fsharp_iterate hanti hq, hingeTop_mono_map hle, fun s L₀ L₁ c h => hingeOut_mono_map hle h,
    fun B hB h => hB ((hle ⊥ B).trans h), fun J h => (hle ⊥ J).trans h⟩

/-- Rows of a common height are pairwise incomparable. -/
theorem anti_of_height {H m : ℕ} (hn : NoChain α (H + 1)) {S : Set α} (hk : ∀ c ∈ S, height H c = m) :
    ∀ q ∈ S, ∀ q' ∈ S, q ≤ q' → q = q' :=
  fun q hq q' hq' h => eq_of_le_of_height_ge hn h (by rw [hk q hq, hk q' hq'])

end fsharp

section hub

variable {F : α →o α →o α}

/-- **RowFloor ⟹ PHub.** If below `J` there is a high `y` (height ≥ 4, so `F ⊥ y ≠ ⊥` by HU_0) all of whose common
atoms `a ≤ F t y` (every atom `t`) lie below the row `c`, then `c` has an atom below `F ⊥ J`. -/
theorem phub_of_rowFloor {H : ℕ} (hn : NoChain α (H + 1)) {J c : α}
    (hu0 : ∀ B, 3 < height H B → ¬ F ⊥ B ≤ ⊥)
    (hfloor : ∃ y ≤ J, 3 < height H y ∧ ∀ a, height H a = 1 → (∀ t, height H t = 1 → a ≤ F t y) → a ≤ c) :
    ∃ a, height H a = 1 ∧ a ≤ c ∧ a ≤ F ⊥ J := by
  obtain ⟨y, hyJ, hy3, hfl⟩ := hfloor
  have hne : F ⊥ y ≠ ⊥ := fun h => hu0 y hy3 h.le
  obtain ⟨a, hay, ha1⟩ := exists_atom_le_of_ne_bot hn hne
  exact ⟨a, ha1, hfl a ha1 (fun t _ => hay.trans ((F.mono bot_le) y)), hay.trans ((F ⊥).mono hyJ)⟩

/-- RowFloor transfers down from a pointwise larger map (so it may be checked on `F♯`). -/
theorem rowFloor_of_le {H : ℕ} {G : α →o α →o α} (hFG : ∀ x y, F x y ≤ G x y) {J c : α}
    (hG : ∃ y ≤ J, 3 < height H y ∧ ∀ a, height H a = 1 → (∀ t, height H t = 1 → a ≤ G t y) → a ≤ c) :
    ∃ y ≤ J, 3 < height H y ∧ ∀ a, height H a = 1 → (∀ t, height H t = 1 → a ≤ F t y) → a ≤ c := by
  obtain ⟨y, hyJ, hy3, hfl⟩ := hG
  exact ⟨y, hyJ, hy3, fun a ha hat => hfl a ha fun t ht => (hat t ht).trans (hFG t y)⟩

/-- **JOutClosed-BJ from PHub** (the hub of `rows_le_of_jout_closed` without HingePJ). A finite closed set `S` of rows
with lines `L c = c ⊔ e`, `J` their least upper bound, a meet atom on every edge, JOut, at most two atoms per row, OAF,
and every row with an atom below `F ⊥ J` (PHub): `J ≤ b(J)`. -/
theorem le_bJ_of_jout_phub {H : ℕ} {J : α} (S : Set α) (hS : S.Finite) (E : α → α → Prop) (L : α → α)
    (hline : ∀ c ∈ S, ∃ e ∈ S, L c = c ⊔ e)
    (hsup : ∀ y, (∀ c ∈ S, L c ≤ y) → J ≤ y)
    (hpred : ∀ c ∈ S, ∃ d ∈ S, E d c)
    (hmeet : ∀ d ∈ S, ∀ c ∈ S, E d c → ∃ t, height H t = 1 ∧ t ≤ d ∧ t ≤ c)
    (hjout : ∀ d ∈ S, ∀ c ∈ S, E d c → ∀ t, height H t = 1 → t ≤ d → t ≤ c → c ≤ F t J ⊔ t)
    (htwo : ∀ c ∈ S, ∀ a₁ a₂ a₃, height H a₁ = 1 → height H a₂ = 1 → height H a₃ = 1 →
      a₁ ≤ c → a₂ ≤ c → a₃ ≤ c → a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃)
    (hoaf : ∀ s, height H s = 1 → ∀ C ⊆ S, C.Nonempty → (∀ c ∈ C, s ≤ c) → (∀ c ∈ C, ∃ e ∈ C, E c e) →
      (∀ c ∈ C, ∃ d ∈ C, E d c) → False)
    (hphub : ∀ c ∈ S, ∃ a, height H a = 1 ∧ a ≤ c ∧ a ≤ F ⊥ J) : J ≤ b F J :=
  le_bJ_iff.mpr fun x hx => hsup x (lines_le_of_jout_closed S hS E (fun a => height H a = 1) L hline hx hpred
    hmeet hjout (fun c hc => by
      obtain ⟨a, ha, hac, hap⟩ := hphub c hc
      exact ⟨a, ha, hac, hap.trans (p_le_of_prefixed hx)⟩) htwo hoaf)

/-- **JOutClosed-BJ from RowFloor** (HU_0 supplies the atoms). -/
theorem le_bJ_of_jout_rowFloor {H : ℕ} (hn : NoChain α (H + 1)) {J : α} (S : Set α) (hS : S.Finite)
    (E : α → α → Prop) (L : α → α)
    (hline : ∀ c ∈ S, ∃ e ∈ S, L c = c ⊔ e)
    (hsup : ∀ y, (∀ c ∈ S, L c ≤ y) → J ≤ y)
    (hpred : ∀ c ∈ S, ∃ d ∈ S, E d c)
    (hmeet : ∀ d ∈ S, ∀ c ∈ S, E d c → ∃ t, height H t = 1 ∧ t ≤ d ∧ t ≤ c)
    (hjout : ∀ d ∈ S, ∀ c ∈ S, E d c → ∀ t, height H t = 1 → t ≤ d → t ≤ c → c ≤ F t J ⊔ t)
    (htwo : ∀ c ∈ S, ∀ a₁ a₂ a₃, height H a₁ = 1 → height H a₂ = 1 → height H a₃ = 1 →
      a₁ ≤ c → a₂ ≤ c → a₃ ≤ c → a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃)
    (hoaf : ∀ s, height H s = 1 → ∀ C ⊆ S, C.Nonempty → (∀ c ∈ C, s ≤ c) → (∀ c ∈ C, ∃ e ∈ C, E c e) →
      (∀ c ∈ C, ∃ d ∈ C, E d c) → False)
    (hu0 : ∀ B, 3 < height H B → ¬ F ⊥ B ≤ ⊥)
    (hfloor : ∀ c ∈ S, ∃ y ≤ J, 3 < height H y ∧
      ∀ a, height H a = 1 → (∀ t, height H t = 1 → a ≤ F t y) → a ≤ c) : J ≤ b F J :=
  le_bJ_of_jout_phub S hS E L hline hsup hpred hmeet hjout htwo hoaf
    (fun c hc => phub_of_rowFloor hn hu0 (hfloor c hc))

end hub

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.le_bJ_of_descCross_closed
#print axioms Mordor.OrbitHeight.fsharp_reduction
#print axioms Mordor.OrbitHeight.anti_of_height
#print axioms Mordor.OrbitHeight.le_bJ_of_jout_rowFloor
#print axioms Mordor.OrbitHeight.rowFloor_of_le
