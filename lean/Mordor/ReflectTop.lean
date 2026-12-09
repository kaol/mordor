import Mordor.Cert1Fixed

/-!
# ReflectTop (brief run 34): fixed atoms of a restriction to `↓w` are fixed atoms of `F`

Setting: `F` monotone in both arguments, `NoChain α (H+1)`.  For a high `w < ⊤` the restriction of `F` to the sublattice
`↓w` is `F_w(x, y) = F(x, y) ⊓ w`; its descents start at `w`.

* `trap_from`: `trap_of_tb` with the descent started at an arbitrary post-fixed `s` (`F x s ≤ s`) instead of `⊤`.
* `restrict_iter_eq`: if `F q ⊤ ≤ w`, row `q` of `F_w` iterated from `w` is row `q` of `F` iterated from `w`.
* `reflect_top`: if `F q ⊤ ≤ w`, `q` is an atom with Tb at its row, row `q`'s descent from `w` first reaches the
  height-2 element `p` at index `k` with `q ≤ F q p`, and row `q` (from `⊤`) lands, then row `q`'s descent from `⊤`
  first lands at `p`.  With `F ⊥ p = q` this is: a μ-fixed atom of the restriction is μ-fixed in `F`.
* `reflect_top_restrict`: the same, stated for the restricted row `y ↦ F q y ⊓ w`.

This proves the case `F(q, ⊤) ≤ w` of ReflectΦ (brief run 34).

* `trap_gen`: the trap for an arbitrary monotone map with a post-fixed start (worker, §34.3z³³⁵).
* `reflect_of_leakStep`: row `q`'s descent from `⊤` first lands at the restricted landing `p` whenever every *leak*
  (a descent element `u ≠ p` with `u ⊓ w = p`) has `p ≤ F q u`. No hypothesis `F q ⊤ ≤ w`.

The leak step is false in W0 (ks_probe LKS, §34.3z³³⁵): there row `q` lands at a different element with the same exit
atom `q`. So ReflectΦ, which holds with power in two encodings at H 12, is not a landing reflection; these lemmas cover
the leak-free rows only.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- `trap_of_tb` from an arbitrary post-fixed start `s` (instead of `⊤`), for elements `r ≤ s`. -/
theorem trap_from {H : ℕ} (hn : NoChain α (H + 1)) {x q p r s : α} {m : ℕ} (hs : F x s ≤ s)
    (hm : (F x)^[m] s = p) (hp : height H p = 2) (hq : height H q = 1) (hqx : q ≤ x) (hqp : q ≤ F q p)
    (hTb : ∀ y, 2 < height H y → ¬ F q y ≤ q) (hpr : p ≤ r) (hrs : r ≤ s) (hrr : F q r ≤ r)
    (hnp : ¬ p ≤ F q r) : r = p := by
  have hsp : ∀ j ≤ m, p ≤ (F x)^[j] s := fun j hj =>
    hm ▸ iter_antitone_of_le (F x).monotone hs hj
  have key : ∀ t ≤ m, r ⊓ (F x)^[m - t] s = p := by
    intro t
    induction t with
    | zero => intro _; rw [Nat.sub_zero, hm]; exact inf_eq_right.2 hpr
    | succ t ih =>
      intro ht
      have IH := ih (by omega)
      set j := m - (t + 1) with hj
      have hjs : m - t = j + 1 := by omega
      rw [hjs, Function.iterate_succ_apply'] at IH
      set sj := (F x)^[j] s
      have hpy : p ≤ r ⊓ sj := le_inf hpr (hsp j (by omega))
      have h1 : F q (r ⊓ sj) ≤ p := by
        rw [← IH]
        exact le_inf (((F q).mono inf_le_left).trans hrr) (((F q).mono inf_le_right).trans ((F.mono hqx) sj))
      have h2 : F q (r ⊓ sj) ≤ F q r := (F q).mono inf_le_left
      have h3 : q ≤ F q (r ⊓ sj) := hqp.trans ((F q).mono hpy)
      have hne : F q (r ⊓ sj) ≠ p := fun e => hnp (e ▸ h2)
      have hlt : F q (r ⊓ sj) < p := lt_of_le_of_ne h1 hne
      have h4 := height_strictMono hn hlt
      have h5 : F q (r ⊓ sj) = q := (eq_of_le_of_height_ge hn h3 (by omega)).symm
      have hlow : ¬ 2 < height H (r ⊓ sj) := fun hh => hTb _ hh h5.le
      exact (eq_of_le_of_height_ge hn hpy (by omega)).symm
  have := key m le_rfl
  rw [Nat.sub_self, Function.iterate_zero, id] at this
  rwa [inf_eq_left.2 hrs] at this

/-- With `F q ⊤ ≤ w`, the restricted row `y ↦ F q y ⊓ w` iterated from `w` is row `q` iterated from `w`. -/
theorem restrict_iter_eq {q w : α} (hqw : F q ⊤ ≤ w) (j : ℕ) :
    (fun y => F q y ⊓ w)^[j] w = (F q)^[j] w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact inf_eq_left.2 (((F q).mono le_top).trans hqw)

/-- **ReflectTop.** If `F q ⊤ ≤ w` and row `q`'s descent from `w` first reaches the height-2 element `p` (with
`q ≤ F q p`, Tb at row `q`), and row `q` lands, then row `q`'s descent from `⊤` first lands at `p`. -/
theorem reflect_top {H : ℕ} (hn : NoChain α (H + 1)) {q w p : α} {k : ℕ} (hqw : F q ⊤ ≤ w)
    (hq : height H q = 1) (hTb : ∀ y, 2 < height H y → ¬ F q y ≤ q) (hqp : q ≤ F q p)
    (hw : 2 < height H w) (hk : (F q)^[k] w = p) (hp : height H p = 2)
    (hland : ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ 2) :
    ∃ i, (F q)^[i] (⊤ : α) = p ∧ ∀ j < i, 2 < height H ((F q)^[j] (⊤ : α)) := by
  classical
  have hs : F q w ≤ w := ((F q).mono le_top).trans hqw
  have hk0 : k ≠ 0 := by
    intro e; rw [e, Function.iterate_zero, id] at hk; rw [hk] at hw; omega
  -- every element of row q's descent from ⊤ is ≥ p, or p occurred earlier
  have claim : ∀ i, p ≤ (F q)^[i] (⊤ : α) ∨ ∃ j ≤ i, (F q)^[j] (⊤ : α) = p := by
    intro i
    induction i with
    | zero => exact Or.inl le_top
    | succ i ih =>
      rcases ih with h | ⟨j, hj, hjp⟩
      · by_cases hrp : (F q)^[i] (⊤ : α) = p
        · exact Or.inr ⟨i, by omega, hrp⟩
        · left
          rw [Function.iterate_succ_apply']
          set r := (F q)^[i] (⊤ : α) with hr
          rcases Nat.eq_zero_or_pos i with hi0 | hi0
          · -- r = ⊤: p = (F q)^[k] w ≤ F q w ≤ F q ⊤
            have hr' : r = ⊤ := by rw [hr, hi0, Function.iterate_zero, id]
            rw [hr']
            have h1 : (F q)^[k] w ≤ (F q)^[1] w := iter_antitone_of_le (F q).monotone hs (by omega)
            rw [hk, Function.iterate_one] at h1
            exact h1.trans ((F q).mono le_top)
          · by_contra hnp
            have hrs : r ≤ w := by
              have h1 : (F q)^[i] (⊤ : α) ≤ (F q)^[1] (⊤ : α) :=
                iter_antitone_of_le (F q).monotone (le_top : F q ⊤ ≤ ⊤) hi0
              rw [Function.iterate_one] at h1
              exact h1.trans hqw
            have hrr : F q r ≤ r := by
              have := iter_antitone_of_le (F q).monotone (le_top : F q ⊤ ≤ ⊤) (Nat.le_succ i)
              rwa [Function.iterate_succ_apply'] at this
            exact hrp (trap_from hn hs hk hp hq le_rfl hqp hTb h hrs hrr hnp)
      · exact Or.inr ⟨j, by omega, hjp⟩
  have hex : ∃ j, (F q)^[j] (⊤ : α) = p := by
    obtain ⟨N, hN⟩ := hland
    rcases claim N with h | ⟨j, -, hj⟩
    · exact ⟨N, (eq_of_le_of_height_ge hn h (by omega)).symm⟩
    · exact ⟨j, hj⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
  have hne : (F q)^[j] (⊤ : α) ≠ p := Nat.find_min hex hj
  rcases claim j with h | ⟨j', hj', hj'p⟩
  · have := height_strictMono hn (lt_of_le_of_ne h (Ne.symm hne)); omega
  · exact absurd hj'p (Nat.find_min hex (by omega))

/-- **ReflectTop, restricted form.** The same with the descent of the restricted row `y ↦ F q y ⊓ w` from `w` (the row
`q` of the restriction `F_w` of `F` to `↓w`).  If moreover `F ⊥ p = q`, then `q` is μ-fixed in `F`: its landing is `p`
and its exit atom is `q`. -/
theorem reflect_top_restrict {H : ℕ} (hn : NoChain α (H + 1)) {q w p : α} {k : ℕ} (hqw : F q ⊤ ≤ w)
    (hq : height H q = 1) (hTb : ∀ y, 2 < height H y → ¬ F q y ≤ q) (hqp : q ≤ F q p)
    (hw : 2 < height H w) (hk : (fun y => F q y ⊓ w)^[k] w = p) (hp : height H p = 2)
    (hland : ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ 2) :
    ∃ i, (F q)^[i] (⊤ : α) = p ∧ ∀ j < i, 2 < height H ((F q)^[j] (⊤ : α)) :=
  reflect_top hn hqw hq hTb hqp hw ((restrict_iter_eq hqw k).symm.trans hk) hp hland


/-- `trap_from` for an arbitrary monotone map `g` with a post-fixed start `s`: the trap only needs `q ≤ g y` above `p`
and Tb for `g` at high elements below `s`. -/
theorem trap_gen {H : ℕ} (hn : NoChain α (H + 1)) (g : α →o α) {q p r s : α} {m : ℕ} (hs : g s ≤ s)
    (hm : g^[m] s = p) (hp : height H p = 2) (hq : height H q = 1) (hqg : ∀ y, p ≤ y → q ≤ g y)
    (hTb : ∀ y, 2 < height H y → y ≤ s → ¬ g y ≤ q) (hpr : p ≤ r) (hrs : r ≤ s) (hrr : g r ≤ r)
    (hnp : ¬ p ≤ g r) : r = p := by
  have hsp : ∀ j ≤ m, p ≤ g^[j] s := fun j hj => hm ▸ iter_antitone_of_le g.monotone hs hj
  have hsj : ∀ j, g^[j] s ≤ s := fun j => by
    simpa using iter_antitone_of_le g.monotone hs (Nat.zero_le j)
  have key : ∀ t ≤ m, r ⊓ g^[m - t] s = p := by
    intro t
    induction t with
    | zero => intro _; rw [Nat.sub_zero, hm]; exact inf_eq_right.2 hpr
    | succ t ih =>
      intro ht
      have IH := ih (by omega)
      set j := m - (t + 1) with hj
      have hjs : m - t = j + 1 := by omega
      rw [hjs, Function.iterate_succ_apply'] at IH
      set sj := g^[j] s
      have hpy : p ≤ r ⊓ sj := le_inf hpr (hsp j (by omega))
      have h1 : g (r ⊓ sj) ≤ p := by
        rw [← IH]; exact le_inf ((g.mono inf_le_left).trans hrr) (g.mono inf_le_right)
      have h2 : g (r ⊓ sj) ≤ g r := g.mono inf_le_left
      have h3 : q ≤ g (r ⊓ sj) := hqg _ hpy
      have hne : g (r ⊓ sj) ≠ p := fun e => hnp (e ▸ h2)
      have hlt : g (r ⊓ sj) < p := lt_of_le_of_ne h1 hne
      have h4 := height_strictMono hn hlt
      have h5 : g (r ⊓ sj) = q := (eq_of_le_of_height_ge hn h3 (by omega)).symm
      have hlow : ¬ 2 < height H (r ⊓ sj) := fun hh => hTb _ hh (inf_le_left.trans hrs) h5.le
      exact (eq_of_le_of_height_ge hn hpy (by omega)).symm
  have := key m le_rfl
  rw [Nat.sub_self, Function.iterate_zero, id] at this
  rwa [inf_eq_left.2 hrs] at this

/-- The restricted row `y ↦ F q y ⊓ w` as a monotone map. -/
def restrictRow (F : α →o α →o α) (q w : α) : α →o α :=
  ⟨fun y => F q y ⊓ w, fun _ _ h => inf_le_inf_right _ ((F q).mono h)⟩

/-- **ReflectΦ up to leaks.** Let row `q`'s restricted descent (`y ↦ F q y ⊓ w` from `w`) reach the height-2 element
`p` with `q ≤ F q p`, and let Tb_w hold at `q` (`F q y ⊓ w ≰ q` for high `y ≤ w`). Call an element `u ≠ p` of row
`q`'s descent from `⊤` with `u ⊓ w = p` a *leak*. If every leak `u` has `p ≤ F q u` (LeakStep) and the row lands, then
it first lands at `p`. No hypothesis `F q ⊤ ≤ w` (`reflect_top`: then there is no leak). -/
theorem reflect_of_leakStep {H : ℕ} (hn : NoChain α (H + 1)) {q w p : α} {k : ℕ}
    (hq : height H q = 1) (hqw : q ≤ w) (hTbw : ∀ y, 2 < height H y → y ≤ w → ¬ F q y ⊓ w ≤ q)
    (hqp : q ≤ F q p) (hk : (restrictRow F q w)^[k] w = p) (hp : height H p = 2)
    (hleak : ∀ j, (F q)^[j] (⊤ : α) ⊓ w = p → (F q)^[j] (⊤ : α) ≠ p → p ≤ F q ((F q)^[j] (⊤ : α)))
    (hland : ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ 2) :
    ∃ i, (F q)^[i] (⊤ : α) = p ∧ ∀ j < i, 2 < height H ((F q)^[j] (⊤ : α)) := by
  classical
  set g := restrictRow F q w
  have hs : g w ≤ w := inf_le_right
  have hqg : ∀ y, p ≤ y → q ≤ g y := fun y hy => le_inf (hqp.trans ((F q).mono hy)) hqw
  have hTbg : ∀ y, 2 < height H y → y ≤ w → ¬ g y ≤ q := hTbw
  have hdec : ∀ i, F q ((F q)^[i] (⊤ : α)) ≤ (F q)^[i] (⊤ : α) := fun i => by
    have := iter_antitone_of_le (F q).monotone (le_top : F q ⊤ ≤ ⊤) (Nat.le_succ i)
    rwa [Function.iterate_succ_apply'] at this
  have claim : ∀ i, p ≤ (F q)^[i] (⊤ : α) ∨ ∃ j ≤ i, (F q)^[j] (⊤ : α) = p := by
    intro i
    induction i with
    | zero => exact Or.inl le_top
    | succ i ih =>
      rcases ih with h | ⟨j, hj, hjp⟩
      · by_cases hrp : (F q)^[i] (⊤ : α) = p
        · exact Or.inr ⟨i, by omega, hrp⟩
        · left
          rw [Function.iterate_succ_apply']
          set u := (F q)^[i] (⊤ : α) with hu
          have hpw : p ≤ w := hk ▸ (by simpa using iter_antitone_of_le g.monotone hs (Nat.zero_le k))
          have hpr : p ≤ u ⊓ w := le_inf h hpw
          have hrr : g (u ⊓ w) ≤ u ⊓ w :=
            inf_le_inf_right _ (((F q).mono inf_le_left).trans (hdec i))
          by_cases hlk : u ⊓ w = p
          · exact hleak i hlk hrp
          by_contra hnp
          have hnp' : ¬ p ≤ g (u ⊓ w) := fun h' =>
            hnp (h'.trans (inf_le_left.trans ((F q).mono inf_le_left)))
          exact hlk (trap_gen hn g hs hk hp hq hqg hTbg hpr inf_le_right hrr hnp')
      · exact Or.inr ⟨j, by omega, hjp⟩
  have hex : ∃ j, (F q)^[j] (⊤ : α) = p := by
    obtain ⟨N, hN⟩ := hland
    rcases claim N with h | ⟨j, -, hj⟩
    · exact ⟨N, (eq_of_le_of_height_ge hn h (by omega)).symm⟩
    · exact ⟨j, hj⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
  have hne : (F q)^[j] (⊤ : α) ≠ p := Nat.find_min hex hj
  rcases claim j with h | ⟨j', hj', hj'p⟩
  · have := height_strictMono hn (lt_of_le_of_ne h (Ne.symm hne)); omega
  · exact absurd hj'p (Nat.find_min hex (by omega))

end Mordor.OrbitHeight
