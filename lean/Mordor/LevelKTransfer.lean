import Mordor.LevelKCut

/-!
# LevelKTransfer (§34.3z³⁴⁹): descent-goodness crosses a cut when the cut lies above `Φ_g(⊤)`

* `good_of_topAbs`: if `F q ⊤ ≤ w`, `h(w) ≥ k + 2` and row `q`'s iteration from `w` reaches an on-time `q ∈ R_k`,
  then `q` is good in `F`.  The sequence `⊤, w, F q w, …` is a super-descent through the first element of height
  `≤ k + 1` on the `w`-iteration (`good_of_superDesc`); landing at height `k` is excluded by `tbK`.
* `cutTransfer_topAbs`: the restricted descent of `F ⊓ w` at a row with `F q w ≤ w` is the plain `F`-iteration
  from `w` (`restrictRow_iter`), so restricted descent-goodness transfers under TopAbs.

Without TopAbs the transfer is FALSE (s349_cuttransfer_k2_h8: a full cut with the whole restricted world).
* **`good_of_phiTransfer`** (PhiTransfer): TopAbs `F g ⊤ ≤ w` can be weakened to `Φ_g(⊤) ≤ w` (the level-1 cut
  condition `w ≥ F(⊥, ⊤)` read at the lower covers of `g`), given `LateCover` at level `k`
  (`_ohBelow`; `_le_four` unconditional for `k ≤ 4`).  The leak is a level-k violator with `R = {g}` at the first
  `F`-descent step below the restricted landing (`drop_DLw`: the drop lemma needs `DL` only below `w`).
* `good_restrict_phi`: hence an `F ⊓ w`-good on-time element of the restricted stage with `Φ_g(⊤) ≤ w` is `F`-good.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

universe u
variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

theorem good_of_topAbs {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {q w : α} (hqR : q ∈ Rk F k) (hq : height H q = k) (hw : k + 1 < height H w) (htop : F q ⊤ ≤ w)
    {m : ℕ} (hm : (F q)^[m] w = q) : IsGood F q := by
  classical
  have hww : F q w ≤ w := ((F q).mono le_top).trans htop
  set e : ℕ → α := fun j => (F q)^[j] w with he
  have hA : ∀ {a b : ℕ}, a ≤ b → e b ≤ e a := fun h => iter_antitone_of_le (F q).monotone hww h
  have hqe : ∀ j ≤ m, q ≤ e j := fun j hj => hm ▸ hA hj
  have hex : ∃ j, height H (e j) ≤ k + 1 := ⟨m, by show height H ((F q)^[m] w) ≤ k + 1; rw [hm]; omega⟩
  set i := Nat.find hex with hidef
  have hi : height H (e i) ≤ k + 1 := Nat.find_spec hex
  have him : i ≤ m := Nat.find_min' hex (by show height H ((F q)^[m] w) ≤ k + 1; rw [hm]; omega)
  have hi0 : i ≠ 0 := by intro h0; rw [h0] at hi; simp [he] at hi; omega
  obtain ⟨i', hi'⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hprev : k + 1 < height H (e i') := by
    have := Nat.find_min hex (show i' < i by omega); omega
  have hsucc : ∀ j, e (j + 1) = F q (e j) := fun j => Function.iterate_succ_apply' _ _ _
  by_cases hk : height H (e i) = k + 1
  · have hlt : i < m := by
      rcases lt_or_eq_of_le him with h | h
      · exact h
      · exfalso; have : e i = q := by rw [h]; exact hm
        rw [this] at hk; omega
    let s : ℕ → α := fun j => Nat.casesOn j ⊤ (fun j => e j)
    refine good_of_superDesc hn hk1 (s := s) (m := i + 1) hqR hq rfl ?_ ?_ hk ?_
    · intro j; cases j with
      | zero => exact le_top
      | succ j => exact hA (Nat.le_succ j)
    · intro j; cases j with
      | zero => exact htop
      | succ j => exact (hsucc j).symm.le
    · show q ≤ F q (e i); rw [← hsucc]; exact hqe _ hlt
  · exfalso
    have heq : q = e i := eq_of_le_of_height_ge hn (hqe i him) (by omega)
    have hcell : F q (e i') ≤ q := by rw [← hsucc, ← hi', ← heq]
    exact tbK hk1 hqR hprev hcell

theorem restrictRow_iter {q w : α} (hww : F q w ≤ w) : ∀ j : ℕ, (restrictRow F q w)^[j] w = (F q)^[j] w
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', restrictRow_iter hww j]
    show F q ((F q)^[j] w) ⊓ w = _
    have : F q ((F q)^[j] w) ≤ w :=
      ((F q).mono (iter_antitone_of_le (F q).monotone hww (Nat.zero_le j))).trans hww
    exact inf_eq_left.2 this

/-- **CutTransfer under TopAbs.** A row `g ≤ w` whose `F ⊓ w`-descent from `w` meets `g` is good in `F`, when `g` is
on time in `R_k`, `F g ⊤ ≤ w` and `h(w) ≥ k + 2`. -/
theorem cutTransfer_topAbs {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {w : α} (g : Set.Iic w) (hgR : (g : α) ∈ Rk F k) (hg : height H (g : α) = k) (hw : k + 1 < height H w)
    (htop : F g ⊤ ≤ w) {m : ℕ} (hm : (restrictF F w g)^[m] ⊤ = g) : IsGood F g := by
  have hww : F g w ≤ w := ((F g).mono le_top).trans htop
  have h1 := congrArg Subtype.val hm
  rw [restrictF_iter, restrictRow_iter hww] at h1
  exact good_of_topAbs hn hk1 hgR hg hw htop h1

/-- `drop_DL` with `DL` asked only below `w` (all elements met in its induction stay below the starting `y`). -/
theorem drop_DLw {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {r p w : α} (hrR : r ∈ Rk F k) (hr : height H r = k) (hp : height H p = k + 1)
    (hrFp : r ≤ F r p) (hdl : ∀ y ≤ w, y ≤ F r (p ⊔ y) → y ≤ p) :
    ∀ (n : ℕ) (y : α), y ≤ w → height H y ≤ n → r ≤ y → ¬ p ≤ y → F r (p ⊔ y) ≤ y → y = r := by
  have small : ∀ y : α, r ≤ y → y ≤ p → ¬ p ≤ y → y = r := by
    intro y hry hyp hpy
    have h1 := height_strictMono hn (lt_of_le_of_ne hyp (fun e => hpy (le_of_eq e.symm)))
    exact (eq_of_le_of_height_ge hn hry (by omega)).symm
  intro n
  induction n with
  | zero =>
    intro y _ hy hry _ _
    exact (eq_of_le_of_height_ge hn hry (by omega)).symm
  | succ n ih =>
    intro y hyw hy hry hpy hF
    have hry' : r ≤ F r (p ⊔ y) := hrFp.trans ((F r).mono le_sup_left)
    by_cases he : F r (p ⊔ y) = y
    · exact small y hry (hdl y hyw he.symm.le) hpy
    · have hlt : F r (p ⊔ y) < y := lt_of_le_of_ne hF he
      have hpy' : ¬ p ≤ F r (p ⊔ y) := fun h => hpy (h.trans hF)
      have hF' : F r (p ⊔ F r (p ⊔ y)) ≤ F r (p ⊔ y) := (F r).mono (sup_le_sup_left hF p)
      have h0 := ih (F r (p ⊔ y)) (hF.trans hyw) (by have := height_strictMono hn hlt; omega) hry' hpy' hF'
      have hR : p ⊔ y ∈ Rk F (k + 1) :=
        mem_succ_of_cell (k := k) (m := r) (x := r) hrR le_rfl (Or.inl h0.le)
      have hyp : y ≤ p := by
        by_contra hyp
        have hlt2 : p < p ⊔ y := lt_of_le_of_ne le_sup_left fun e => hyp (e ▸ le_sup_right)
        have := hk1 _ hR
        have := height_strictMono hn hlt2
        omega
      exact small y hry hyp hpy

/-- **PhiTransfer.** Descent-goodness from a cut column `w` transfers when `w ≥ Φ_g(⊤)`: an on-time `g ∈ R_k` whose
iteration from `w` (`h(w) ≥ k + 2`, `F g w ≤ w`) meets `g` is good in `F`, given `LateCover` at level `k`.

Proof. The `w`-iteration lands first at `v` of height `k + 1` with `g ≤ F g v` (`tbK` excludes landing at `g`). If
`v` stays below the whole `F`-descent, `g` rises. Otherwise let `d_{t+1}` be the first descent element not above `v`.
`d_{t+1} ⊓ w` satisfies the drop hypotheses below `w` (`DL` there comes from the `w`-iteration), so it equals `g`. If
some `d_j`, `j ≤ t`, has height `≤ k + 1` it is `v`, a landing cell. Otherwise `d_t` is high and
`sInf (succSet F g d_t) ⊓ w ≤ d_{t+1} ⊓ w = g` is a level-`k` violator with `R = {g}` and cut `w ≥ Φ_g(⊤)`. -/
theorem good_of_phiTransfer {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    (hLC : LateCover F H k) {g w : α} (hgR : g ∈ Rk F k) (hg : height H g = k) (hw : k + 1 < height H w)
    (hww : F g w ≤ w) (hΦ : phiK F g ⊤ ≤ w) {m : ℕ} (hm : (F g)^[m] w = g) : IsGood F g := by
  classical
  set e : ℕ → α := fun j => (F g)^[j] w with he
  have hA : ∀ {a b : ℕ}, a ≤ b → e b ≤ e a := fun h => iter_antitone_of_le (F g).monotone hww h
  have hge : ∀ j ≤ m, g ≤ e j := fun j hj => hm ▸ hA hj
  have hex : ∃ j, height H (e j) ≤ k + 1 := ⟨m, by show height H ((F g)^[m] w) ≤ k + 1; rw [hm]; omega⟩
  set i := Nat.find hex with hidef
  have hi : height H (e i) ≤ k + 1 := Nat.find_spec hex
  have him : i ≤ m := Nat.find_min' hex (by show height H ((F g)^[m] w) ≤ k + 1; rw [hm]; omega)
  have hi0 : i ≠ 0 := by intro h0; rw [h0] at hi; simp [he] at hi; omega
  obtain ⟨i', hi'⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hprev : k + 1 < height H (e i') := by
    have := Nat.find_min hex (show i' < i by omega); omega
  have hsucc : ∀ j, e (j + 1) = F g (e j) := fun j => Function.iterate_succ_apply' _ _ _
  have hk : height H (e i) = k + 1 := by
    by_contra hk
    have heq : g = e i := eq_of_le_of_height_ge hn (hge i him) (by omega)
    have hcell : F g (e i') ≤ g := by rw [← hsucc, ← hi', ← heq]
    exact tbK hk1 hgR hprev hcell
  have hlt : i < m := by
    rcases lt_or_eq_of_le him with h | h
    · exact h
    · exfalso; have : e i = g := by rw [h]; exact hm
      rw [this] at hk; omega
  set v := e i with hv
  have hvw : v ≤ w := hA (Nat.zero_le i)
  have hgFv : g ≤ F g v := by rw [← hsucc]; exact hge _ hlt
  -- DL below `w` from the `w`-iteration
  have hdl : ∀ y ≤ w, y ≤ F g (v ⊔ y) → y ≤ v := by
    intro y hyw hy
    have key : ∀ j ≤ i, y ≤ e j := by
      intro j
      induction j with
      | zero => intro _; exact hyw
      | succ j ih =>
        intro hj
        rw [hsucc]
        exact hy.trans ((F g).mono (sup_le (hA (by omega)) (ih (by omega))))
    exact key i le_rfl
  set d : ℕ → α := fun j => (F g)^[j] (⊤ : α) with hd
  have hdA : ∀ {a b : ℕ}, a ≤ b → d b ≤ d a := fun h => iter_antitone_of_le (F g).monotone le_top h
  have hdsucc : ∀ j, d (j + 1) = F g (d j) := fun j => Function.iterate_succ_apply' _ _ _
  by_cases hall : ∀ j, v ≤ d j
  · obtain ⟨M, hM⟩ := exists_iter_fix_mono hn (F g).mono H (height_le (⊤ : α)) (le_top : F g ⊤ ≤ ⊤)
    have hva : v ≤ a F g := (hall M).trans (le_a hM.symm.le)
    exact Or.inl (hgFv.trans (((F g).mono hva).trans (row_a g).le))
  push_neg at hall
  have hf0 : Nat.find hall ≠ 0 := by
    intro e0; have := Nat.find_spec hall; rw [e0] at this; exact this le_top
  obtain ⟨t, ht⟩ : ∃ t, Nat.find hall = t + 1 := ⟨Nat.find hall - 1, by omega⟩
  have hvt : ∀ j ≤ t, v ≤ d j := fun j hj => by
    by_contra h; exact Nat.find_min hall (show j < Nat.find hall by omega) h
  have hvy : ¬ v ≤ d (t + 1) := by rw [← ht]; exact Nat.find_spec hall
  -- a landing at `v` on the `F`-descent
  by_cases hlow : ∃ j ≤ t, height H (d j) ≤ k + 1
  · obtain ⟨j, hj, hjh⟩ := hlow
    have hdv : v = d j := eq_of_le_of_height_ge hn (hvt j hj) (by omega)
    exact isGood_of_landCell hn hk1 hgR hg hjh (by rw [show (F g)^[j] (⊤ : α) = d j from rfl, ← hdv]; exact hgFv)
  push_neg at hlow
  have hdt : k + 1 < height H (d t) := hlow t le_rfl
  -- `d (t+1) ⊓ w = g` by the drop lemma below `w`
  set y := d (t + 1) ⊓ w with hy
  have hgy : g ≤ y := le_inf (by rw [hdsucc]; exact hgFv.trans ((F g).mono (hvt t le_rfl)))
    ((hge 0 (Nat.zero_le m)).trans le_rfl)
  have hvy' : ¬ v ≤ y := fun h => hvy (h.trans inf_le_left)
  have hFy : F g (v ⊔ y) ≤ y := by
    refine le_inf ?_ ?_
    · rw [hdsucc]; exact (F g).mono (sup_le (hvt t le_rfl) (inf_le_left.trans (hdA (Nat.le_succ t))))
    · exact ((F g).mono (sup_le hvw inf_le_right)).trans hww
  have hyg : y = g := drop_DLw hn hk1 hgR hg hk hgFv hdl H y inf_le_right (height_le y) hgy hvy' hFy
  refine envViol_goodK_lc hn hk1 hLC (R := {g}) ⟨g, rfl⟩
    (fun x hx => by rw [Set.mem_singleton_iff.1 hx])
    (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hgR) hgR hg hΦ hdt ?_
  have hmem : d (t + 1) ∈ succSet F g (d t) := ⟨t, le_rfl, rfl⟩
  calc (⨅ x ∈ ({g} : Set α), sInf (succSet F x (d t))) ⊓ w
      = sInf (succSet F g (d t)) ⊓ w := by simp
    _ ≤ d (t + 1) ⊓ w := inf_le_inf_right _ (sInf_le hmem)
    _ = g := hyg

theorem good_of_phiTransfer_ohBelow {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) {g w : α} (hgR : g ∈ Rk F k) (hg : height H g = k)
    (hw : k + 1 < height H w) (hww : F g w ≤ w) (hΦ : phiK F g ⊤ ≤ w) {m : ℕ} (hm : (F g)^[m] w = g) :
    IsGood F g :=
  good_of_phiTransfer hn hk1 (lateCover_of_ohBelow IH hn hk hk1) hgR hg hw hww hΦ hm

theorem good_of_phiTransfer_le_four {H k : ℕ} (hk4 : k ≤ 4) (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) {g w : α} (hgR : g ∈ Rk F k) (hg : height H g = k)
    (hw : k + 1 < height H w) (hww : F g w ≤ w) (hΦ : phiK F g ⊤ ≤ w) {m : ℕ} (hm : (F g)^[m] w = g) :
    IsGood F g :=
  good_of_phiTransfer hn hk1 (lateCover_le_four hk4 hn hk hk1) hgR hg hw hww hΦ hm

/-- **CutTransfer at a Φ-cut.** At a cut `w` (`F x w ≤ w` on `R_k ∩ ↓w`, `h(w) ≥ k + 2`), an on-time element of the
restricted stage `R^{F_w}_k` that is good for `F_w = F ⊓ w` is good for `F` as soon as `Φ_g(⊤) ≤ w`
(rises: `aGood_restrict`; descents: `good_of_phiTransfer`). -/
theorem good_restrict_phi {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    (hLC : LateCover F H k) {w : α} (hcut : ∀ x ∈ Rk F k, x ≤ w → F x w ≤ w) (hw : k + 1 < height H w)
    (g : Set.Iic w) (hgR : g ∈ Rk (restrictF F w) k) (hg : height H (g : α) = k)
    (hΦ : phiK F g ⊤ ≤ w) (hgood : IsGood (restrictF F w) g) : IsGood F g := by
  have hgR' : (g : α) ∈ Rk F k := Rk_restrict_sub hcut k (Nat.le_succ k) g hgR
  rcases hgood with hr | ⟨m, hm⟩
  · exact Or.inl (aGood_restrict g hr)
  · have hww : F g w ≤ w := hcut _ hgR' g.2
    have h1 := congrArg Subtype.val hm
    rw [restrictF_iter, restrictRow_iter hww] at h1
    exact good_of_phiTransfer hn hk1 hLC hgR' hg hw hww hΦ h1

end Mordor.OrbitHeight
