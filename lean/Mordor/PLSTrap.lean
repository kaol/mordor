import Mordor.NoTriangle

/-!
# PLSTrap: PLS is a theorem in W0 (§34.3z³⁰⁷)

Setting: a finite lattice (`NoChain α (H+1)`), `F` monotone in both arguments, `φ = F ⊥`.

* `first_high_step`, `exists_leave`: the first index at which a meet with a descent becomes low, and the step at
  which a descent stops lying above a given element.
* `plsTrap` (**the atom trap**): atoms `c₀ ≠ τ` with `m = c₀ ⊔ τ` of height 2 on row `c₀`'s descent; a row
  `y ≥ τ` whose descent has a high `r ≥ m` followed by `s ≱ m` with `τ ≤ s`; Tb at `τ`; ZT (`φ ≠ ⊥` at high
  elements).  Then no low element of row `τ`'s descent lies above `c₀`.
  Proof.  (Y) Run row `τ`'s descent against `r`: `Y_t = r ⊓ v_t` (`v` the descent of row `τ`) is high at `t = 0`
  and low at the low element `L ≥ c₀`; at the last high `Y = r ⊓ v_b`, `P = r ⊓ v_{b+1}` is low, `c₀ ≤ P`, and
  `φ(Y) ≤ F(τ, Y) ≤ s ⊓ P` (as `F(τ, r) ≤ F(y, r) = s ≤ r`).  If `τ ≤ P` then `P = m` and `F(τ, Y) ≤ s ⊓ m = τ`,
  against Tb at `τ`.  Otherwise `E = s ⊓ P` is an atom (`≠ ⊥` by ZT at `Y`, `< P` as `c₀ ≰ s`), `E ≰ m`, and
  `P = c₀ ⊔ E`.  (D) Let row `c₀`'s descent `w` leave `↑E` at step `a` (`w_0 = ⊤ ≥ E`, `w_{i₀} = m ≱ E`).  Then
  `r ⊓ w_a ≥ m ⊔ E` is high and `r ⊓ w_a ⊓ v_{b+1} = P` is low; at the last high `D = r ⊓ w_a ⊓ v_{b'}`,
  `φ(D) ≤ F(c₀, w_a) ⊓ F(τ, v_{b'}) ⊓ F(y, r) ≤ w_{a+1} ⊓ s ⊓ P = w_{a+1} ⊓ E = ⊥`, against ZT at `D`.
  No `a(⊥) = ⊥`, no NoFix, no colours, no Tb at `c₀`.
* `pls_W0`: in W0, PLS (the hypothesis `hPLS` of `certAtom_of_hint_pls` and `certAtom_of_colourUniv`) holds:
  `crossAtom` from `c₀` at the step where row `m = λ(c₀)` leaves `↑m` gives the atom `τ = φ(X)` below `s`;
  universality at that one atom gives `c₀ ≤ λ(τ)`, which `plsTrap` refutes.
* `certAtom_of_hint`: in W0, `hint` (any two colour rows' landings share a colour) gives CertAtom.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- The last index at which the meet of a high `A` with row `q`'s descent is still high, given that it is low at
index `n`. -/
theorem first_high_step {H : ℕ} {q A : α} {n : ℕ} (hA : 2 < height H A)
    (hlow : height H (A ⊓ (F q)^[n] (⊤ : α)) ≤ 2) :
    ∃ b, b < n ∧ 2 < height H (A ⊓ (F q)^[b] (⊤ : α)) ∧ height H (A ⊓ (F q)^[b + 1] (⊤ : α)) ≤ 2 := by
  classical
  have hex : ∃ k, height H (A ⊓ (F q)^[k] (⊤ : α)) ≤ 2 := ⟨n, hlow⟩
  have h0 : Nat.find hex ≠ 0 := fun e => by
    have hs := Nat.find_spec hex
    rw [e] at hs
    change height H (A ⊓ ⊤) ≤ 2 at hs
    rw [inf_top_eq] at hs; omega
  obtain ⟨b, hb⟩ : ∃ b, Nat.find hex = b + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hs := Nat.find_spec hex
  rw [hb] at hs
  have hmin := Nat.find_min hex (show b < Nat.find hex by omega)
  have hle := Nat.find_min' hex hlow
  exact ⟨b, by omega, by omega, hs⟩

/-- The step at which row `x`'s descent stops lying above `z`. -/
theorem exists_leave {x z : α} {n : ℕ} (h : ¬ z ≤ (F x)^[n] (⊤ : α)) :
    ∃ a, a < n ∧ z ≤ (F x)^[a] (⊤ : α) ∧ ¬ z ≤ (F x)^[a + 1] (⊤ : α) := by
  classical
  have hex : ∃ k, ¬ z ≤ (F x)^[k] (⊤ : α) := ⟨n, h⟩
  have h0 : Nat.find hex ≠ 0 := fun e => by
    have hs := Nat.find_spec hex
    rw [e] at hs
    exact hs le_top
  obtain ⟨a, ha⟩ : ∃ a, Nat.find hex = a + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hs := Nat.find_spec hex
  rw [ha] at hs
  have hmin := Nat.find_min hex (show a < Nat.find hex by omega)
  have hle := Nat.find_min' hex h
  exact ⟨a, by omega, not_not.1 hmin, hs⟩

/-- **The atom trap.**  Atoms `c₀ ≠ τ` below `m` (height `≤ 2`) with `m` on row `c₀`'s descent, Tb at `τ`, and a
row `y ≥ τ` whose descent has a high element `r ≥ m` followed by `s ≱ m` with `τ ≤ s`: then no element of row
`τ`'s descent of height `≤ 2` lies above `c₀`.  Uses ZT only through `hne`. -/
theorem plsTrap {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    {c₀ τ m y : α} {i₀ i₁ K : ℕ} (hc₀ : height H c₀ = 1) (hτ : height H τ = 1) (hcτ : c₀ ≠ τ)
    (hc₀m : c₀ ≤ m) (hτm : τ ≤ m) (hm2 : height H m ≤ 2)
    (hw : (F c₀)^[i₀] (⊤ : α) = m)
    (hTb : ∀ B, 2 < height H B → ¬ F τ B ≤ τ) (hτy : τ ≤ y)
    (hr : m ≤ (F y)^[K] (⊤ : α)) (hrh : 2 < height H ((F y)^[K] (⊤ : α)))
    (hns : ¬ m ≤ (F y)^[K + 1] (⊤ : α)) (hτs : τ ≤ (F y)^[K + 1] (⊤ : α))
    (hL : height H ((F τ)^[i₁] (⊤ : α)) ≤ 2) (hcL : c₀ ≤ (F τ)^[i₁] (⊤ : α)) : False := by
  set r := (F y)^[K] (⊤ : α) with hrdef
  set s := (F y)^[K + 1] (⊤ : α) with hsdef
  obtain ⟨hmJ, hm2'⟩ := join_of_two_atoms hn hc₀ hτ hcτ hc₀m hτm hm2
  have hpos : ∀ {z : α}, z ≠ ⊥ → 1 ≤ height H z := fun hz => by
    have := height_strictMono hn (bot_lt_iff_ne_bot.2 hz); rw [height_bot_eq_zero] at this; omega
  have hmono : ∀ {u v : α}, u ≤ v → height H u ≤ height H v := fun h => (height_strictMono hn).monotone h
  have hanti : ∀ (x : α) {a b : ℕ}, a ≤ b → (F x)^[b] (⊤ : α) ≤ (F x)^[a] (⊤ : α) :=
    fun x a b h => iter_antitone_of_le (F x).monotone (le_top : F x ⊤ ≤ ⊤) h
  have hsucc : ∀ (x : α) (b : ℕ), (F x)^[b + 1] (⊤ : α) = F x ((F x)^[b] (⊤ : α)) :=
    fun x b => Function.iterate_succ_apply' _ _ _
  have hsr : s ≤ r := hanti y (Nat.le_succ K)
  have hsF : s = F y r := hsucc y K
  have hc₀s : ¬ c₀ ≤ s := fun h => hns (hmJ ▸ sup_le h hτs)
  have hsm : s ⊓ m ≤ τ := by
    have h1 : τ ≤ s ⊓ m := le_inf hτs hτm
    have hlt : s ⊓ m < m := lt_of_le_of_ne inf_le_right (fun e => hns (e.symm.le.trans inf_le_left))
    have := height_strictMono hn hlt
    have := hmono h1
    exact le_of_eq (eq_of_le_of_height_ge hn h1 (by omega)).symm
  -- (Y) row `τ`'s descent against `r`
  have hc₀r : c₀ ≤ r := hc₀m.trans hr
  obtain ⟨b, hb, hYh, hPl⟩ := first_high_step (q := τ) hrh ((hmono inf_le_right).trans hL)
  set Y := r ⊓ (F τ)^[b] (⊤ : α) with hYdef
  set P := r ⊓ (F τ)^[b + 1] (⊤ : α) with hPdef
  have hc₀P : c₀ ≤ P := le_inf hc₀r (hcL.trans (hanti τ (by omega)))
  have hFr : F τ r ≤ s := hsF ▸ (F.mono hτy) r
  have hFY : F τ Y ≤ s ⊓ P := by
    have h1 : F τ Y ≤ s := ((F τ).mono inf_le_left).trans hFr
    have h3 : F τ Y ≤ (F τ)^[b + 1] (⊤ : α) := (hsucc τ b) ▸ (F τ).mono inf_le_right
    exact le_inf h1 (le_inf (h1.trans hsr) h3)
  have hφY : F ⊥ Y ≤ F τ Y := (F.mono bot_le) Y
  have hE0 : s ⊓ P ≠ ⊥ := fun e => hne Y hYh (le_bot_iff.1 (e ▸ hφY.trans hFY))
  by_cases hτP : τ ≤ P
  · -- `P = m`, and Tb at `τ` fails at `Y`
    have hmP : m ≤ P := hmJ ▸ sup_le hc₀P hτP
    have hPm : m = P := eq_of_le_of_height_ge hn hmP (by omega)
    apply hTb Y hYh
    calc F τ Y ≤ s ⊓ P := hFY
      _ = s ⊓ m := by rw [hPm]
      _ ≤ τ := hsm
  · -- the second atom `E = s ⊓ P`
    set E := s ⊓ P with hEdef
    have hEs : E ≤ s := inf_le_left
    have hEP : E < P := lt_of_le_of_ne inf_le_right (fun e => hc₀s (hc₀P.trans (e.symm.le.trans inf_le_left)))
    have hE1 : height H E = 1 := by
      have := height_strictMono hn hEP; have := hpos hE0; omega
    have hEm : ¬ E ≤ m := fun h => hτP (by
      have hEτ : E ≤ τ := (le_inf hEs h).trans hsm
      have e : E = τ := eq_of_le_of_height_ge hn hEτ (by omega)
      exact e.symm.le.trans inf_le_right)
    have hcE : c₀ ≠ E := fun e => hc₀s (e.le.trans hEs)
    obtain ⟨hPJ, hP2⟩ := join_of_two_atoms hn hc₀ hE1 hcE hc₀P inf_le_right hPl
    -- (D) row `c₀`'s descent leaves `↑E` at step `a`
    obtain ⟨a, ha, hEa, hEa1⟩ := exists_leave (x := c₀) (n := i₀) (hw ▸ hEm)
    have hma : m ≤ (F c₀)^[a] (⊤ : α) := hw.symm.le.trans (hanti c₀ ha.le)
    set A' := r ⊓ (F c₀)^[a] (⊤ : α) with hA'def
    have hA'h : 2 < height H A' := by
      have hmE : m ⊔ E ≤ A' := sup_le (le_inf hr hma) (le_inf (hEs.trans hsr) hEa)
      have hlt : m < m ⊔ E := lt_of_le_of_ne le_sup_left (fun e => hEm (le_sup_right.trans e.symm.le))
      have h1 := height_strictMono hn hlt
      have h2 := hmono hmE
      omega
    have hPw : P ≤ (F c₀)^[a] (⊤ : α) := hPJ ▸ sup_le (hc₀m.trans hma) hEa
    have hlow' : height H (A' ⊓ (F τ)^[b + 1] (⊤ : α)) ≤ 2 :=
      (hmono (le_inf (inf_le_left.trans inf_le_left) inf_le_right : A' ⊓ (F τ)^[b + 1] (⊤ : α) ≤ P)).trans hPl
    obtain ⟨b', hb', hDh, hD'l⟩ := first_high_step (q := τ) hA'h hlow'
    set D := A' ⊓ (F τ)^[b'] (⊤ : α) with hDdef
    set D' := A' ⊓ (F τ)^[b' + 1] (⊤ : α) with hD'def
    have hPD' : P ≤ D' := le_inf (le_inf inf_le_left hPw) (inf_le_right.trans (hanti τ (by omega)))
    have hD'P : P = D' := eq_of_le_of_height_ge hn hPD' (by omega)
    have hφc : F ⊥ D ≤ (F c₀)^[a + 1] (⊤ : α) :=
      (hsucc c₀ a) ▸ ((F.mono bot_le) D).trans ((F c₀).mono (inf_le_left.trans inf_le_right))
    have hφτ : F ⊥ D ≤ (F τ)^[b' + 1] (⊤ : α) :=
      (hsucc τ b') ▸ ((F.mono bot_le) D).trans ((F τ).mono inf_le_right)
    have hφs : F ⊥ D ≤ s := hsF ▸ ((F.mono bot_le) D).trans ((F y).mono (inf_le_left.trans inf_le_left))
    have hφD' : F ⊥ D ≤ D' :=
      le_inf (le_inf (hφs.trans hsr) (hφc.trans (hanti c₀ (Nat.le_succ a)))) hφτ
    have hφE : F ⊥ D ≤ E ⊓ (F c₀)^[a + 1] (⊤ : α) := le_inf (le_inf hφs (hD'P ▸ hφD')) hφc
    have hEw1 : E ⊓ (F c₀)^[a + 1] (⊤ : α) = ⊥ := by
      by_contra h0
      have hlt : E ⊓ (F c₀)^[a + 1] (⊤ : α) < E :=
        lt_of_le_of_ne inf_le_left (fun e => hEa1 (e.symm.le.trans inf_le_right))
      have := height_strictMono hn hlt; have := hpos h0; omega
    exact hne D hDh (le_bot_iff.1 (hφE.trans (le_of_eq hEw1)))

/-- **PLS in W0.**  The hypothesis `hPLS` of `certAtom_of_hint_pls` (and of `certAtom_of_colourUniv`) holds in
W0: a colour `c₀` landing at `m ≥ c₀` with `c₀` below the landing of every other high-column `φ`-atom of `m`
is impossible.  Only the universality at the `crossAtom` atom is used. -/
theorem pls_W0 {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α)) :
    ∀ (c₀ : α) (i : ℕ), height H c₀ = 1 → F ⊥ c₀ = ⊥ → height H ((F c₀)^[i] (⊤ : α)) ≤ 2 →
      (∀ j < i, 2 < height H ((F c₀)^[j] (⊤ : α))) → c₀ ≤ (F c₀)^[i] (⊤ : α) → F ⊥ ((F c₀)^[i] (⊤ : α)) = ⊥ →
      (∀ X, 2 < height H X → F ⊥ X ≤ (F c₀)^[i] (⊤ : α) → height H (F ⊥ X) = 1 → F ⊥ X ≠ c₀ →
        ∀ k, height H ((F (F ⊥ X))^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F (F ⊥ X))^[j] (⊤ : α))) →
        c₀ ≤ (F (F ⊥ X))^[k] (⊤ : α)) → False := by
  intro c₀ i hc₀1 hc₀0 hi hmin hc₀m hm0 hU
  classical
  have hR12 : Rk F 1 ⊆ Rk F 2 := Rk_mono (F := F) (by norm_num)
  have hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2 := fun z hz => hk2 z (hR12 ((mem_one_iff ha).2 hz))
  have hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥ := fun B hB h => by have := hZT B h; omega
  have hTa : ∀ x ∈ Rk F 1, ∀ y, 2 < height H y → ¬ y ≤ F x y := fun x hx y hy hc => by
    have := hk2 y (mem_succ_of_cell (k := 1) hx le_rfl (Or.inr hc)); omega
  set m := (F c₀)^[i] (⊤ : α) with hmdef
  have hc₀R : c₀ ∈ Rk F 1 := (mem_one_iff ha).2 hc₀0
  have hmR : m ∈ Rk F 1 := (mem_one_iff ha).2 hm0
  have hmc : m ≠ c₀ := fun e => land_not_le hk2 hc₀R htop hi hmin (le_of_eq e)
  have hm2 : height H m = 2 := by
    have := height_strictMono hn (lt_of_le_of_ne hc₀m (Ne.symm hmc)); omega
  -- row `m` lands, not below `m`, so its descent leaves `↑m` at a high element
  obtain ⟨i', hi', hmin'⟩ := exists_first_low ((ta_iff_lands hn _).1 (hTa _ hmR))
  have hnl : ¬ (F m)^[i'] (⊤ : α) ≤ m := land_not_le hk2 hmR htop hi' hmin'
  have hml : ¬ m ≤ (F m)^[i'] (⊤ : α) := fun h =>
    hnl (le_of_eq (eq_of_le_of_height_ge hn h (by omega)).symm)
  obtain ⟨K, hK, hr, hns⟩ := exists_leave hml
  have hrh : 2 < height H ((F m)^[K] (⊤ : α)) := hmin' K hK
  -- the `crossAtom` atom `τ = φ(X)`
  obtain ⟨X, hX, hXe, hX1, hXm, hXc, hXs⟩ :=
    crossAtom hn hne hc₀1 (tb_of_tight hk2 hc₀R) hm2 hc₀m hr hrh hns
  rw [hXe] at hX1 hXm hXc hXs
  have hτ0 : F ⊥ (F ⊥ X) = ⊥ := le_bot_iff.1 (((F ⊥).mono hXm).trans (le_of_eq hm0))
  have hτR : F ⊥ X ∈ Rk F 1 := (mem_one_iff ha).2 hτ0
  obtain ⟨k, hk, hmink⟩ := exists_first_low ((ta_iff_lands hn _).1 (hTa _ hτR))
  have hcL := hU X hX hXm hX1 hXc k hk hmink
  exact plsTrap hn hne hc₀1 hX1 (Ne.symm hXc) hc₀m hXm (le_of_eq hm2) rfl (tb_of_tight hk2 hτR) hXm
    hr hrh hns hXs hk hcL

/-- **CertAtom ⟸ hint** (W0, every branch).  If any two colour rows' landings share a colour, some atom of `R_1`
is μ-fixed. -/
theorem certAtom_of_hint {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    (hint : ∀ c c' : α, height H c = 1 → F ⊥ c = ⊥ → (∃ w, F ⊥ w = c) →
      height H c' = 1 → F ⊥ c' = ⊥ → (∃ w, F ⊥ w = c') → ∀ k k',
      height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      height H ((F c')^[k'] (⊤ : α)) ≤ 2 → (∀ j < k', 2 < height H ((F c')^[j] (⊤ : α))) →
      ∃ u, height H u = 1 ∧ F ⊥ u = ⊥ ∧ (∃ w, F ⊥ w = u) ∧ u ≤ (F c)^[k] (⊤ : α) ∧ u ≤ (F c')^[k'] (⊤ : α)) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 ∧
      (∀ j < k, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[k] (⊤ : α)) = q :=
  certAtom_of_hint_pls hn ha hk2 htop (pls_W0 hn ha hk2 htop) hint

end Mordor.OrbitHeight
