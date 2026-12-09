import Mordor.ReflectTop

/-!
# ReflectCases (§34.3z³³⁶): where a restricted fixed atom lands in `F`

Setting of ReflectΦ (brief run 34): a candidate cut `w` (`φ(⊤) ≤ w`), an atom `q ≤ w` with Tb_w at `q`, row `q` of
`F_w = F ⊓ w` reaching the height-2 element `p` from `w` with `φ(p) = q`, and ZT. Row `q`'s descent `u_t` from `⊤`
need not land at `p` (`ReflectTop`: leaks), but `u_t ⊓ w` stays above `p` until it equals `p`, then drops at most to
`q`, and never to `⊥` while `u_t` is high. Hence (`reflect_exit_cases`) `q` is μ-fixed in `F`, or its landing `ℓ` is in
`Z` with `ℓ ⊓ w = q`. The second case is excluded by W0N in every exact run (§34.3z³³⁶ RFN, RFS); its proof is open.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- Elements between an atom `q` and a height-2 element `p` are `q` or `p`. -/
theorem between_atom_two {H : ℕ} (hn : NoChain α (H + 1)) {q p x : α} (hq : height H q = 1)
    (hp : height H p = 2) (hqx : q ≤ x) (hxp : x ≤ p) : x = q ∨ x = p := by
  by_cases hx : x = p
  · exact Or.inr hx
  · left
    have h1 := height_strictMono hn (lt_of_le_of_ne hxp hx)
    exact (eq_of_le_of_height_ge hn hqx (by omega)).symm

/-- **ReflectCases** (§34.3z³³⁶). Candidate cut `w` (`F ⊥ ⊤ ≤ w`), atom `q ≤ w` with Tb_w, the restricted row
`y ↦ F q y ⊓ w` reaching the height-2 element `p` from `w`, `F ⊥ p = q`, and ZT. Then row `q`'s landing `ℓ` (first
element of height ≤ 2 on its descent from `⊤`) is `p`, or `ℓ ⊓ w = q`. Proof: `u_t ⊓ w` stays above `p` until it is
`p` (`trap_gen`), then drops at most to `q`, and never to `⊥` while `u_t` is high (ZT: `⊥ ≠ φ(u_t) ≤ u_{t+1} ⊓ w`). -/
theorem reflect_landing_cases {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    {q w p : α} {k i : ℕ} (hφw : F ⊥ ⊤ ≤ w) (hq : height H q = 1) (hqw : q ≤ w)
    (hTbw : ∀ y, 2 < height H y → y ≤ w → ¬ F q y ⊓ w ≤ q) (hqp : F ⊥ p = q)
    (hk : (restrictRow F q w)^[k] w = p) (hp : height H p = 2)
    (hi : height H ((F q)^[i] (⊤ : α)) ≤ 2) (hmin : ∀ j < i, 2 < height H ((F q)^[j] (⊤ : α))) :
    (F q)^[i] (⊤ : α) = p ∨ (F q)^[i] (⊤ : α) ⊓ w = q := by
  set g := restrictRow F q w
  have hs : g w ≤ w := inf_le_right
  have hqFp : q ≤ F q p := hqp ▸ (F.mono bot_le) p
  have hqg : ∀ y, p ≤ y → q ≤ g y := fun y hy => le_inf (hqFp.trans ((F q).mono hy)) hqw
  have hpw : p ≤ w := hk ▸ (by simpa using iter_antitone_of_le g.monotone hs (Nat.zero_le k))
  have hdec : ∀ t, F q ((F q)^[t] (⊤ : α)) ≤ (F q)^[t] (⊤ : α) := fun t => by
    have := iter_antitone_of_le (F q).monotone (le_top : F q ⊤ ≤ ⊤) (Nat.le_succ t)
    rwa [Function.iterate_succ_apply'] at this
  have hφle : ∀ y, F ⊥ y ≤ F q y ⊓ w := fun y =>
    le_inf ((F.mono bot_le) y) (((F ⊥).mono le_top).trans hφw)
  -- invariant on r_t = u_t ⊓ w
  have inv : ∀ t ≤ i, p ≤ (F q)^[t] (⊤ : α) ⊓ w ∨ (F q)^[t] (⊤ : α) ⊓ w = q := by
    intro t
    induction t with
    | zero => intro _; left; simpa using hpw
    | succ t ih =>
      intro ht
      set u := (F q)^[t] (⊤ : α) with hu
      have hhi : 2 < height H u := hmin t (by omega)
      have hstep : (F q)^[t + 1] (⊤ : α) = F q u := Function.iterate_succ_apply' _ _ _
      rw [hstep]
      have hrr : F q u ⊓ w ≤ u ⊓ w := inf_le_inf_right _ (hdec t)
      have hGr : g (u ⊓ w) ≤ F q u ⊓ w := inf_le_inf_right _ ((F q).mono inf_le_left)
      rcases ih (by omega) with h | h
      · by_cases hrp : u ⊓ w = p
        · -- r_t = p: r_{t+1} ∈ [q, p]
          have h1 : q ≤ F q u ⊓ w := (hqg _ hrp.symm.le).trans (hrp ▸ hGr)
          rcases between_atom_two hn hq hp h1 (hrp ▸ hrr) with h2 | h2
          · exact Or.inr h2
          · exact Or.inl h2.symm.le
        · -- r_t > p: trap
          left
          by_contra hnp
          have hnp' : ¬ p ≤ g (u ⊓ w) := fun h' => hnp (h'.trans hGr)
          have hrr' : g (u ⊓ w) ≤ u ⊓ w := hGr.trans hrr
          exact hrp (trap_gen hn g hs hk hp hq hqg hTbw h inf_le_right hrr' hnp')
      · -- r_t = q: r_{t+1} ∈ (⊥, q]
        right
        have hle : F q u ⊓ w ≤ q := h ▸ hrr
        have hne : F ⊥ u ≠ ⊥ := fun e => by have := hZT u e; omega
        have hpos : F ⊥ u ≤ F q u ⊓ w := hφle u
        have hφq : F ⊥ u ≤ q := hpos.trans hle
        have h0 : 0 < height H (F ⊥ u) := by
          have := height_strictMono hn (bot_lt_iff_ne_bot.2 hne)
          rwa [height_bot_eq_zero] at this
        have : F ⊥ u = q := eq_of_le_of_height_ge hn hφq (by omega)
        exact le_antisymm hle (this ▸ hpos)
  rcases inv i le_rfl with h | h
  · exact Or.inl (eq_of_le_of_height_ge hn (h.trans inf_le_left) (by omega)).symm
  · exact Or.inr h

/-- **ReflectExit** (§34.3z³³⁶). Under `reflect_landing_cases`' hypotheses, row `q`'s landing `ℓ` either exits to `q`
(`F ⊥ ℓ = q`: `q` is μ-fixed, with `ℓ ∉ Z`), or lies in `Z` with `ℓ ⊓ w = q` (so `q ≤ ℓ`). ReflectΦ is thus reduced to
excluding a landing of row `q` in `Z` above `q`; in W0A that is exactly where it fails (a self-landing line). -/
theorem reflect_exit_cases {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    {q w p : α} {k i : ℕ} (hφw : F ⊥ ⊤ ≤ w) (hq : height H q = 1) (hqw : q ≤ w)
    (hTbw : ∀ y, 2 < height H y → y ≤ w → ¬ F q y ⊓ w ≤ q) (hqp : F ⊥ p = q)
    (hk : (restrictRow F q w)^[k] w = p) (hp : height H p = 2)
    (hi : height H ((F q)^[i] (⊤ : α)) ≤ 2) (hmin : ∀ j < i, 2 < height H ((F q)^[j] (⊤ : α))) :
    F ⊥ ((F q)^[i] (⊤ : α)) = q ∨
      (F ⊥ ((F q)^[i] (⊤ : α)) = ⊥ ∧ (F q)^[i] (⊤ : α) ⊓ w = q) := by
  rcases reflect_landing_cases hn hZT hφw hq hqw hTbw hqp hk hp hi hmin with h | h
  · exact Or.inl (h ▸ hqp)
  · set l := (F q)^[i] (⊤ : α) with hl
    have hdec : F q l ≤ l := by
      have := iter_antitone_of_le (F q).monotone (le_top : F q ⊤ ≤ ⊤) (Nat.le_succ i)
      rwa [Function.iterate_succ_apply'] at this
    have hφ : F ⊥ l ≤ q :=
      h ▸ le_inf (((F.mono bot_le) l).trans hdec) (((F ⊥).mono le_top).trans hφw)
    by_cases h0 : F ⊥ l = ⊥
    · exact Or.inr ⟨h0, h⟩
    · left
      have := height_strictMono hn (bot_lt_iff_ne_bot.2 h0)
      rw [height_bot_eq_zero] at this
      exact eq_of_le_of_height_ge hn hφ (by omega)

end Mordor.OrbitHeight
