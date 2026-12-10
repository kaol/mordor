import Mordor.EnvViolFix

/-!
# LineDipLine: a dipping landing is never a line of `Z` above the atom (§34.3z³⁴³)

`trap_line` and `line_selfLand` (ReflectW0N.lean, §337) only use that row `q`'s descent stays above `l` until it
reaches it, so they hold for any monotone `g ≥ F q` in place of row `q`. With `g` = row `x` for any `x ≥ c`:

* `no_dipLine`: in W0, if some row `x ≥ c` (`c` an atom of `Z`) reaches a line `l` of `Z` above `c` with
  `l ⊓ φ(⊤) ≤ c`, then row `l` lands on itself, which W0 forbids (NSL).
* `lineDip_of_lineDip0`: hence LineDip0 (some line above an envN violator has a dipping landing) gives LineDip (the
  dipping landing is not a line of `Z` above `c`), and `certAtom_of_lineDip0`: CertAtom for every map follows from
  LineDip0 for every W0 map. EnvViolFix2's residual is exactly "no line above `c` has a dipping landing".
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- `trap_line` with row `q`'s descent replaced by the descent of any monotone `g ≥ F q`. -/
theorem trap_line_dom {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    {g : α →o α} {q l r : α} {m : ℕ} (hFg : ∀ y, F q y ≤ g y) (hm : g^[m] (⊤ : α) = l) (hl : height H l = 2)
    (hq : height H q = 1) (hTb : ∀ y, 2 < height H y → ¬ F q y ≤ q) (hlφ : l ⊓ F ⊥ ⊤ ≤ q)
    (hlr : l ≤ r) (hrr : F q r ≤ r) (hnl : ¬ l ≤ F q r) : r = l := by
  have hsp : ∀ j ≤ m, l ≤ g^[j] (⊤ : α) := fun j hj =>
    hm ▸ iter_antitone_of_le g.monotone (le_top : g ⊤ ≤ ⊤) hj
  have key : ∀ t ≤ m, r ⊓ g^[m - t] (⊤ : α) = l := by
    intro t
    induction t with
    | zero => intro _; rw [Nat.sub_zero, hm]; exact inf_eq_right.2 hlr
    | succ t ih =>
      intro ht
      have IH := ih (by omega)
      set j := m - (t + 1) with hj
      have hjs : m - t = j + 1 := by omega
      rw [hjs, Function.iterate_succ_apply'] at IH
      set sj := g^[j] (⊤ : α)
      set y := r ⊓ sj with hy
      have hly : l ≤ y := le_inf hlr (hsp j (by omega))
      have h1 : F q y ≤ l := by
        rw [← IH]; exact le_inf (((F q).mono inf_le_left).trans hrr) (((F q).mono inf_le_right).trans (hFg sj))
      have hne : F q y ≠ l := fun e => hnl (e ▸ (F q).mono inf_le_left)
      have hlt : F q y < l := lt_of_le_of_ne h1 hne
      have hlow : ¬ 2 < height H y := by
        intro hhi
        have hφne : F ⊥ y ≠ ⊥ := fun e => by have := hZT y e; omega
        have hφle : F ⊥ y ≤ q :=
          (le_inf (((F.mono bot_le) y).trans h1) ((F ⊥).mono le_top)).trans hlφ
        have h0 := height_strictMono hn (bot_lt_iff_ne_bot.2 hφne)
        rw [height_bot_eq_zero] at h0
        have hφq : F ⊥ y = q := eq_of_le_of_height_ge hn hφle (by omega)
        have hqF : q ≤ F q y := hφq ▸ (F.mono bot_le) y
        have h2 := height_strictMono hn hlt
        have hFq : F q y = q := (eq_of_le_of_height_ge hn hqF (by omega)).symm
        exact hTb y hhi hFq.le
      exact (eq_of_le_of_height_ge hn hly (by omega)).symm
  have := key m le_rfl
  rw [Nat.sub_self, Function.iterate_zero, id, inf_top_eq] at this
  exact this

/-- `line_selfLand` with row `q`'s descent replaced by the descent of any monotone `g ≥ F q`. -/
theorem line_selfLand_dom {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    {g : α →o α} {q l m : α} {k : ℕ} (hFg : ∀ y, F q y ≤ g y) (hk : g^[k] (⊤ : α) = l) (hl : height H l = 2)
    (hq : height H q = 1) (hTb : ∀ y, 2 < height H y → ¬ F q y ≤ q) (hlφ : l ⊓ F ⊥ ⊤ ≤ q) (hqm : q ≤ m)
    (hland : ∃ N, height H ((F m)^[N] (⊤ : α)) ≤ 2) :
    ∃ j, (F m)^[j] (⊤ : α) = l ∧ ∀ i < j, 2 < height H ((F m)^[i] (⊤ : α)) := by
  classical
  have claim : ∀ i, l ≤ (F m)^[i] (⊤ : α) ∨ ∃ j ≤ i, (F m)^[j] (⊤ : α) = l := by
    intro i
    induction i with
    | zero => exact Or.inl le_top
    | succ i ih =>
      rcases ih with h | ⟨j, hj, hjp⟩
      · by_cases hrp : (F m)^[i] (⊤ : α) = l
        · exact Or.inr ⟨i, by omega, hrp⟩
        · left
          rw [Function.iterate_succ_apply']
          by_contra hnp
          set r := (F m)^[i] (⊤ : α)
          have hdesc : F m r ≤ r := by
            have := iter_antitone_of_le (F m).monotone (le_top : F m ⊤ ≤ ⊤) (Nat.le_succ i)
            rwa [Function.iterate_succ_apply'] at this
          have hqr : F q r ≤ F m r := (F.mono hqm) r
          exact hrp (trap_line_dom hn hZT hFg hk hl hq hTb hlφ h (hqr.trans hdesc) (fun h' => hnp (h'.trans hqr)))
      · exact Or.inr ⟨j, by omega, hjp⟩
  have hex : ∃ j, (F m)^[j] (⊤ : α) = l := by
    obtain ⟨N, hN⟩ := hland
    rcases claim N with h | ⟨j, -, hj⟩
    · exact ⟨N, (eq_of_le_of_height_ge hn h (by omega)).symm⟩
    · exact ⟨j, hj⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
  have hne : (F m)^[j] (⊤ : α) ≠ l := Nat.find_min hex hj
  rcases claim j with h | ⟨j', hj', hj'p⟩
  · have := height_strictMono hn (lt_of_le_of_ne h (Ne.symm hne)); omega
  · exact absurd hj'p (Nat.find_min hex (by omega))

/-- **No dipping line.** In W0, no row `x ≥ c` (`c` an atom of `Z`) reaches a line `l` of `Z` above `c` with
`l ⊓ φ(⊤) ≤ c`: row `l` would land on itself. -/
theorem no_dipLine {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    (htop : 2 < height H (⊤ : α)) {c x l : α} {k : ℕ} (hc0 : F ⊥ c = ⊥) (hc1 : height H c = 1) (hcx : c ≤ x)
    (hk : (F x)^[k] (⊤ : α) = l) (hl0 : F ⊥ l = ⊥) (hl2 : height H l = 2) (hcl : c ≤ l)
    (hlφ : l ⊓ F ⊥ ⊤ ≤ c) : False := by
  obtain ⟨hZT, -, hland, hTbZ, hNSL⟩ := w0_facts hn ha hk2 htop
  exact hNSL l hl0 hl2 (line_selfLand_dom hn hZT (fun y => (F.mono hcx) y) hk hl2 hc1 (hTbZ c hc0) hlφ hcl
    (hland l hl0))

/-- **LineDip0 ⟹ LineDip** in W0: a dipping landing of a line above `c` is never itself a line of `Z` above `c`. -/
theorem lineDip_of_lineDip0 {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    (htop : 2 < height H (⊤ : α)) (hD : LineDip F H false) : LineDip F H true := by
  intro w c y hwt hwh hφw hc0 hc1 hcw hy hyw hviol hne
  obtain ⟨m, hm, i, hi, hmin, hlw, -⟩ := hD w c y hwt hwh hφw hc0 hc1 hcw hy hyw hviol hne
  refine ⟨m, hm, i, hi, hmin, hlw, fun _ hU => ?_⟩
  exact no_dipLine hn ha hk2 htop hc0 hc1 hm.2.2 rfl hU.1 hU.2.1 hU.2.2
    ((inf_le_inf_left _ hφw).trans hlw)

/-- **CertAtom ⟸ LineDip0** for every map (W0 maps suffice; no IH). -/
theorem certAtom_of_lineDip0 {H : ℕ}
    (hD : ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ G : β →o β →o β,
      a G ⊥ = ⊥ → (∀ z ∈ Rk G 2, height H z ≤ 2) → 2 < height H (⊤ : β) → LineDip G H false) :
    ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ G : β →o β →o β, CertAtom G H :=
  certAtom_of_envViolFix2 fun β _ hnb G ha hk2 htop =>
    envViolFix2_of_lineDip (lineDip_of_lineDip0 hnb ha hk2 htop (hD β hnb G ha hk2 htop))

end Mordor.OrbitHeight
