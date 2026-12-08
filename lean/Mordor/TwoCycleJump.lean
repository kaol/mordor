import Mordor.Cert1Fixed

/-!
# TwoCycleJump: the 2-cycle's join is crossed by a THIRD colour (brief run 32)

Setting as in `PinWorld.lean` / `SelfStar.lean`: `F` monotone in both arguments, `φ = F ⊥`, `NoChain α (H+1)`.
A row `q` **jumps over** `p` (height 2) at index `n` when `p ≤ (F q)^[n] ⊤` and `(F q)^[n+1] ⊤ ≤ p`.  Rows that
reach `p` (`(F q)^[n+1] ⊤ = p`) jump over `p`; so do the rows of a 2-cycle of atom landings over any `p` lying below
both last high descent elements `u_n`, `v_{n'}` and above both landings.

* `crossAtom_jump`: `crossAtom` (SelfLand.lean) for a row that only jumps over `p`.  Any `q` with Tb (no atom needed), `q ≤ y`, row
  `y` leaves `↑p` at a high `r = (F y)^[K] ⊤`: some high `X` has `F(q, X) = φ(X)` an atom `≤ p`, `≠ q`, below
  `(F y)^[K+1] ⊤`.  Proof: `meetLink`; the low meet `P = r ⊓ u_{b+1}` is `p` (if `b < n`) or below `u_{n+1} ≤ p`.
* `jumpPair_cross`: two atoms `c, d ≤ y` with Tb jumping over `p`: they have ONE common cross atom `τ ∉ {c, d}`,
  `τ = φ(X)` for a high `X`, `τ ≤ p`, `τ ≤ (F y)^[K+1] ⊤`.
* `twoCycle_B_Z`: for a 2-cycle of atom landings (`λ(c) = d` at index `n+1`, `λ(d) = c` at `n'+1`) the meet
  `B = u_n ⊓ v_{n'}` of the two LAST high descent elements lies in `Z` (`φ(B) ≤ d ⊓ c = ⊥`).  No hypothesis on F.
* `twoCycle_connector`: under ZT, `φ(u_n) = d` and (symmetrically) `φ(v_{n'}) = c`: the last high elements are
  the connector columns of the anatomy of §34.3z³²⁸.
* `twoCycle_third_W0` (W0, NO NoFix, no ColourGain): if `c ⊔ d ≤ B` (regime R1), then `c ⊔ d` is a pair-join of `Z`
  of height 2 and some colour `τ ∉ {c, d}` (an atom of `Z` that is `φ` of a high element) lies below `c ⊔ d`.
* `twoCycle_R1_absurd` (W0): regime R1 with no third atom below `c ⊔ d` is impossible.
* `plsTrap_jump`: `plsTrap` (PLSTrap.lean) with "`m` on row `c₀`'s descent" weakened to "row `c₀` jumps over `m`".
* `selfStar_jump`: `selfStar` (SelfStar.lean) for a set `S` of atoms whose rows jump over `m` (not reach `m`).
* `jumpStar_W0`: `star_W0` / `selfStar_W0` for jumping rows, in W0 with no NoFix and no ColourGain.
* `twoCycle_third_free_W0` (W0, regime R1): the third colour `τ ≤ c ⊔ d` has no low descent element above `c` or `d`
  (no K-edge back into the cycle).  OPEN: `τ` is μ-fixed (that would make `c ⊔ d` a Cert1 row and close R1).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- Two distinct atoms meet at `⊥`. -/
theorem inf_eq_bot_of_atoms {H : ℕ} (hn : NoChain α (H + 1)) {c d : α} (hc : height H c = 1)
    (hd : height H d = 1) (hcd : c ≠ d) : c ⊓ d = ⊥ := by
  by_contra h0
  have hlt : c ⊓ d < c := lt_of_le_of_ne inf_le_left (fun e => hcd (by
    have hle : c ≤ d := e ▸ inf_le_right
    exact eq_of_le_of_height_ge hn hle (by omega)))
  have h1 := height_strictMono hn hlt
  have h2 := height_strictMono hn (bot_lt_iff_ne_bot.2 h0)
  rw [height_bot_eq_zero] at h2
  omega

/-- **Cross atom for a row that jumps over `p`.** -/
theorem crossAtom_jump {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    {q y p : α} {n K : ℕ} (hTb : ∀ B, 2 < height H B → ¬ F q B ≤ q)
    (hp2 : height H p = 2) (hqy : q ≤ y)
    (hpu : p ≤ (F q)^[n] (⊤ : α)) (hup : (F q)^[n + 1] (⊤ : α) ≤ p)
    (hr : p ≤ (F y)^[K] (⊤ : α)) (hrh : 2 < height H ((F y)^[K] (⊤ : α)))
    (hns : ¬ p ≤ (F y)^[K + 1] (⊤ : α)) :
    ∃ X, 2 < height H X ∧ F q X = F ⊥ X ∧ height H (F q X) = 1 ∧ F q X ≤ p ∧
      F q X ≠ q ∧ F q X ≤ (F y)^[K + 1] (⊤ : α) := by
  have hmono : ∀ {u v : α}, u ≤ v → height H u ≤ height H v := fun h => (height_strictMono hn).monotone h
  have hpos : ∀ {z : α}, z ≠ ⊥ → 1 ≤ height H z := fun hz => by
    have := height_strictMono hn (bot_lt_iff_ne_bot.2 hz); rw [height_bot_eq_zero] at this; omega
  have hlow : height H ((F q)^[n + 1] (⊤ : α)) ≤ 2 := (hmono hup).trans (le_of_eq hp2)
  obtain ⟨b, hb, hYh, hPl, hφ0, hφle, hFle⟩ := meetLink hn hne (y := y) (K := K) hqy hrh hlow
  -- the low meet `P = r ⊓ u_{b+1}` lies below `p`
  have hPp : (F y)^[K] (⊤ : α) ⊓ (F q)^[b + 1] (⊤ : α) ≤ p := by
    rcases Nat.lt_or_ge b n with hbn | hbn
    · have hpP : p ≤ (F y)^[K] (⊤ : α) ⊓ (F q)^[b + 1] (⊤ : α) :=
        le_inf hr (hpu.trans (iter_antitone_of_le (F q).monotone (le_top : F q ⊤ ≤ ⊤) (by omega)))
      exact le_of_eq (eq_of_le_of_height_ge hn hpP (by rw [hp2]; exact hPl)).symm
    · have hbe : b = n := by omega
      subst hbe
      exact inf_le_right.trans hup
  set X := (F y)^[K] (⊤ : α) ⊓ (F q)^[b] (⊤ : α) with hXdef
  set s := (F y)^[K + 1] (⊤ : α) with hsdef
  have hFs : F q X ≤ s := hFle.trans inf_le_left
  have hFp : F q X ≤ p := hFle.trans (inf_le_right.trans hPp)
  -- `s ⊓ p` is strictly below `p`
  have hsp : height H (s ⊓ p) ≤ 1 := by
    have hlt : s ⊓ p < p := lt_of_le_of_ne inf_le_right (fun e => hns (e ▸ inf_le_left))
    have := height_strictMono hn hlt; omega
  have hF0 : F q X ≠ ⊥ := fun e => hφ0 (le_bot_iff.1 (e ▸ hφle))
  have hF1 : height H (F q X) = 1 := by
    have := hmono (le_inf hFs hFp); have := hpos hF0; omega
  have hφ1 : 1 ≤ height H (F ⊥ X) := hpos hφ0
  have heq : F ⊥ X = F q X := eq_of_le_of_height_ge hn hφle (by omega)
  exact ⟨X, hYh, heq.symm, hF1, hFp, fun e => hTb X hYh (le_of_eq e), hFs⟩

/-- **Two jumping atoms share one cross atom, a third one.** -/
theorem jumpPair_cross {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    {c d p y : α} {n n' K : ℕ}
    (hTbc : ∀ B, 2 < height H B → ¬ F c B ≤ c) (hTbd : ∀ B, 2 < height H B → ¬ F d B ≤ d)
    (hp2 : height H p = 2) (hcy : c ≤ y) (hdy : d ≤ y)
    (hpu : p ≤ (F c)^[n] (⊤ : α)) (hup : (F c)^[n + 1] (⊤ : α) ≤ p)
    (hpv : p ≤ (F d)^[n'] (⊤ : α)) (hvp : (F d)^[n' + 1] (⊤ : α) ≤ p)
    (hr : p ≤ (F y)^[K] (⊤ : α)) (hrh : 2 < height H ((F y)^[K] (⊤ : α)))
    (hns : ¬ p ≤ (F y)^[K + 1] (⊤ : α)) :
    ∃ τ, height H τ = 1 ∧ τ ≤ p ∧ τ ≠ c ∧ τ ≠ d ∧ τ ≤ (F y)^[K + 1] (⊤ : α) ∧
      ∃ X, 2 < height H X ∧ F ⊥ X = τ := by
  obtain ⟨X, hX, heX, h1X, hpX, hcX, hsX⟩ := crossAtom_jump hn hne hTbc hp2 hcy hpu hup hr hrh hns
  obtain ⟨Y, hY, heY, h1Y, hpY, hdY, hsY⟩ := crossAtom_jump hn hne hTbd hp2 hdy hpv hvp hr hrh hns
  have hsame : F c X = F d Y := by
    by_contra hne'
    obtain ⟨hJ, -⟩ := join_of_two_atoms hn h1X h1Y hne' hpX hpY (le_of_eq hp2)
    exact hns (hJ.le.trans (sup_le hsX hsY))
  refine ⟨F c X, h1X, hpX, hcX, hsame ▸ hdY, hsX, X, hX, heX.symm⟩

/-- **The last-high meet of a 2-cycle lies in `Z`.** -/
theorem twoCycle_B_Z {H : ℕ} (hn : NoChain α (H + 1)) {c d : α} {n n' : ℕ}
    (hc : height H c = 1) (hd : height H d = 1) (hcd : c ≠ d)
    (hcl : (F c)^[n + 1] (⊤ : α) = d) (hdl : (F d)^[n' + 1] (⊤ : α) = c) :
    F ⊥ ((F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α)) = ⊥ := by
  have h1 : F ⊥ ((F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α)) ≤ d := by
    rw [← hcl, Function.iterate_succ_apply']
    exact ((F.mono bot_le) _).trans ((F c).mono inf_le_left)
  have h2 : F ⊥ ((F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α)) ≤ c := by
    rw [← hdl, Function.iterate_succ_apply']
    exact ((F.mono bot_le) _).trans ((F d).mono inf_le_right)
  have := le_inf h2 h1
  rw [inf_eq_bot_of_atoms hn hc hd hcd] at this
  exact le_bot_iff.1 this

/-- **Connector columns.**  Under ZT, the last high element of row `c` (landing at the atom `d`) has `φ`-value `d`. -/
theorem twoCycle_connector {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    {c d : α} {n : ℕ} (hd : height H d = 1) (hcl : (F c)^[n + 1] (⊤ : α) = d)
    (hU : 2 < height H ((F c)^[n] (⊤ : α))) : F ⊥ ((F c)^[n] (⊤ : α)) = d := by
  have hle : F ⊥ ((F c)^[n] (⊤ : α)) ≤ d := by
    rw [← hcl, Function.iterate_succ_apply']; exact (F.mono bot_le) _
  have h0 := hne _ hU
  have hpos := height_strictMono hn (bot_lt_iff_ne_bot.2 h0); rw [height_bot_eq_zero] at hpos
  exact eq_of_le_of_height_ge hn hle (by omega)

/-- **A third colour below the join of a 2-cycle (W0, regime R1).**  `c, d` atoms of `Z`, `λ(c) = d` (index `n+1`),
`λ(d) = c` (index `n'+1`), and `c ⊔ d` below both last high elements `u_n`, `v_{n'}`.  Then `c ⊔ d ∈ Z` has height 2
and some atom `τ ∉ {c, d}` of `Z`, a `φ`-value of a high element (a colour), lies below `c ⊔ d`; moreover `τ` is the
atom through which row `c ⊔ d` leaves `↑(c ⊔ d)`.  No NoFix, no ColourGain. -/
theorem twoCycle_third_W0 {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    {c d : α} {n n' : ℕ} (hc : height H c = 1) (hd : height H d = 1) (hcd : c ≠ d)
    (hc0 : F ⊥ c = ⊥) (hd0 : F ⊥ d = ⊥)
    (hcl : (F c)^[n + 1] (⊤ : α) = d) (hdl : (F d)^[n' + 1] (⊤ : α) = c)
    (hJu : c ⊔ d ≤ (F c)^[n] (⊤ : α)) (hJv : c ⊔ d ≤ (F d)^[n'] (⊤ : α)) :
    F ⊥ (c ⊔ d) = ⊥ ∧ height H (c ⊔ d) = 2 ∧
      ∃ τ, height H τ = 1 ∧ τ ≤ c ⊔ d ∧ τ ≠ c ∧ τ ≠ d ∧ F ⊥ τ = ⊥ ∧ ∃ X, 2 < height H X ∧ F ⊥ X = τ ∧
        ∃ K, c ⊔ d ≤ (F (c ⊔ d))^[K] (⊤ : α) ∧ ¬ c ⊔ d ≤ (F (c ⊔ d))^[K + 1] (⊤ : α) ∧
          τ ≤ (F (c ⊔ d))^[K + 1] (⊤ : α) := by
  set J := c ⊔ d with hJdef
  have hR12 : Rk F 1 ⊆ Rk F 2 := Rk_mono (F := F) (by norm_num)
  have hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2 := fun z hz => hk2 z (hR12 ((mem_one_iff ha).2 hz))
  have hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥ := fun B hB h => by have := hZT B h; omega
  have hTa : ∀ x ∈ Rk F 1, ∀ y, 2 < height H y → ¬ y ≤ F x y := fun x hx y hy hcell => by
    have := hk2 y (mem_succ_of_cell (k := 1) hx le_rfl (Or.inr hcell)); omega
  -- `J ∈ Z`, height 2
  have hJ0 : F ⊥ J = ⊥ := by
    have hB := twoCycle_B_Z hn hc hd hcd hcl hdl
    exact le_bot_iff.1 (((F ⊥).mono (le_inf hJu hJv)).trans (le_of_eq hB))
  have hJ2 : height H J = 2 :=
    (join_of_two_atoms hn hc hd hcd le_sup_left le_sup_right (hZT J hJ0)).2
  have hJR : J ∈ Rk F 1 := (mem_one_iff ha).2 hJ0
  -- row `J` lands, not below `J`, so it leaves `↑J` at a high element
  obtain ⟨ℓ, hℓ, hminℓ⟩ := exists_first_low ((ta_iff_lands hn _).1 (hTa _ hJR))
  have hnl := land_not_le hk2 hJR htop hℓ hminℓ
  have hJℓ : ¬ J ≤ (F J)^[ℓ] (⊤ : α) := fun h =>
    hnl (le_of_eq (eq_of_le_of_height_ge hn h (by rw [hJ2]; exact hℓ)).symm)
  obtain ⟨K, hKℓ, hr, hns⟩ := exists_leave hJℓ
  have hrh : 2 < height H ((F J)^[K] (⊤ : α)) := hminℓ K hKℓ
  have hTbc := tb_of_tight hk2 ((mem_one_iff ha).2 hc0)
  have hTbd := tb_of_tight hk2 ((mem_one_iff ha).2 hd0)
  obtain ⟨τ, hτ1, hτJ, hτc, hτd, hτs, X, hX, hXτ⟩ :=
    jumpPair_cross hn hne hTbc hTbd hJ2 le_sup_left le_sup_right hJu (hcl ▸ le_sup_right)
      hJv (hdl ▸ le_sup_left) hr hrh hns
  have hτ0 : F ⊥ τ = ⊥ := le_bot_iff.1 (((F ⊥).mono hτJ).trans (le_of_eq hJ0))
  exact ⟨hJ0, hJ2, τ, hτ1, hτJ, hτc, hτd, hτ0, X, hX, hXτ, K, hr, hns, hτs⟩

/-- **Regime R1 needs a third atom (W0).**  If `c ⊔ d ≤ u_n ⊓ v_{n'}` and every atom below `c ⊔ d` is `c` or `d`,
contradiction. -/
theorem twoCycle_R1_absurd {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    {c d : α} {n n' : ℕ} (hc : height H c = 1) (hd : height H d = 1) (hcd : c ≠ d)
    (hc0 : F ⊥ c = ⊥) (hd0 : F ⊥ d = ⊥)
    (hcl : (F c)^[n + 1] (⊤ : α) = d) (hdl : (F d)^[n' + 1] (⊤ : α) = c)
    (hJu : c ⊔ d ≤ (F c)^[n] (⊤ : α)) (hJv : c ⊔ d ≤ (F d)^[n'] (⊤ : α))
    (honly : ∀ t, height H t = 1 → t ≤ c ⊔ d → t = c ∨ t = d) : False := by
  obtain ⟨-, -, τ, hτ1, hτJ, hτc, hτd, -⟩ :=
    twoCycle_third_W0 hn ha hk2 htop hc hd hcd hc0 hd0 hcl hdl hJu hJv
  rcases honly τ hτ1 hτJ with h | h
  · exact hτc h
  · exact hτd h

/-- **The atom trap for a jumping row** (`plsTrap` with `m` on row `c₀`'s descent weakened to: row `c₀` jumps over
`m`, `m ≤ (F c₀)^[i₀] ⊤` and `(F c₀)^[i₀+1] ⊤ ≤ m`).  The proof is `plsTrap`'s, with the leave step (D) of row
`c₀` taken against `(F c₀)^[i₀+1] ⊤ ≤ m`. -/
theorem plsTrap_jump {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    {c₀ τ m y : α} {i₀ i₁ K : ℕ} (hc₀ : height H c₀ = 1) (hτ : height H τ = 1) (hcτ : c₀ ≠ τ)
    (hc₀m : c₀ ≤ m) (hτm : τ ≤ m) (hm2 : height H m ≤ 2)
    (hwu : m ≤ (F c₀)^[i₀] (⊤ : α)) (hwl : (F c₀)^[i₀ + 1] (⊤ : α) ≤ m)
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
    obtain ⟨a, ha, hEa, hEa1⟩ := exists_leave (x := c₀) (n := i₀ + 1) (fun h => hEm (h.trans hwl))
    have hma : m ≤ (F c₀)^[a] (⊤ : α) := hwu.trans (hanti c₀ (by omega))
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


/-- **SelfStar for jumping rows.**  `m` of height 2, row `m` leaves `↑m` at a high element; `S` a nonempty set of
atoms below `m` with Tb at every atom below `m`, each row in `S` jumping over `m`.  Then ONE high-column atom value
`τ = φ(X) ≤ m` lies outside `S`, and no low element of row `τ`'s descent lies above any member of `S`. -/
theorem selfStar_jump {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    {m : α} {K : ℕ} (hm2 : height H m = 2)
    (hr : m ≤ (F m)^[K] (⊤ : α)) (hrh : 2 < height H ((F m)^[K] (⊤ : α)))
    (hns : ¬ m ≤ (F m)^[K + 1] (⊤ : α))
    (hTb : ∀ t, height H t = 1 → t ≤ m → ∀ B, 2 < height H B → ¬ F t B ≤ t)
    (S : Set α) (hS1 : ∀ q ∈ S, height H q = 1) (hSm : ∀ q ∈ S, q ≤ m)
    (hSj : ∀ q ∈ S, ∃ n, m ≤ (F q)^[n] (⊤ : α) ∧ (F q)^[n + 1] (⊤ : α) ≤ m) (hS0 : S.Nonempty) :
    ∃ X, 2 < height H X ∧ height H (F ⊥ X) = 1 ∧ F ⊥ X ≤ m ∧ F ⊥ X ∉ S ∧
      ∀ q ∈ S, ∀ k, height H ((F (F ⊥ X))^[k] (⊤ : α)) ≤ 2 → ¬ q ≤ (F (F ⊥ X))^[k] (⊤ : α) := by
  have cross : ∀ q ∈ S, ∃ X, 2 < height H X ∧ F q X = F ⊥ X ∧ height H (F q X) = 1 ∧ F q X ≤ m ∧
      F q X ≠ q ∧ F q X ≤ (F m)^[K + 1] (⊤ : α) := by
    intro q hq
    obtain ⟨n, hpu, hup⟩ := hSj q hq
    exact crossAtom_jump hn hne (hTb q (hS1 q hq) (hSm q hq)) hm2 (hSm q hq) hpu hup hr hrh hns
  have uniq : ∀ t t', height H t = 1 → height H t' = 1 → t ≤ m → t' ≤ m →
      t ≤ (F m)^[K + 1] (⊤ : α) → t' ≤ (F m)^[K + 1] (⊤ : α) → t = t' := by
    intro t t' ht ht' htm ht'm hts ht's
    by_contra htt
    obtain ⟨hJ, -⟩ := join_of_two_atoms hn ht ht' htt htm ht'm (le_of_eq hm2)
    exact hns (hJ.le.trans (sup_le hts ht's))
  obtain ⟨q₀, hq₀⟩ := hS0
  obtain ⟨X, hX, he, h1, hle, -, hs⟩ := cross q₀ hq₀
  rw [he] at h1 hle hs
  have hall : ∀ q ∈ S, F ⊥ X ≠ q := by
    intro q hq
    obtain ⟨Y, -, heY, h1Y, hleY, hneY, hsY⟩ := cross q hq
    rw [heY] at h1Y hleY hsY hneY
    have := uniq _ _ h1 h1Y hle hleY hs hsY
    rw [this]; exact hneY
  refine ⟨X, hX, h1, hle, fun hmem => hall _ hmem rfl, ?_⟩
  intro q hq k hk hqk
  obtain ⟨n, hpu, hup⟩ := hSj q hq
  exact plsTrap_jump hn hne (hS1 q hq) h1 (Ne.symm (hall q hq)) (hSm q hq) hle (le_of_eq hm2) hpu hup
    (hTb _ h1 hle) hle hr hrh hns hs hk hqk

/-- **Jump-star in W0.**  `m ∈ Z` of height 2 and a nonempty set `S` of atoms below `m` whose rows jump over `m`:
some high-column atom value `τ ≤ m` outside `S` has no low descent element above any member of `S`.  (`selfStar_W0`
is the case where every row of `S` reaches `m`.)  No NoFix, no ColourGain. -/
theorem jumpStar_W0 {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    {m : α} (hm0 : F ⊥ m = ⊥) (hm2 : height H m = 2)
    (S : Set α) (hS1 : ∀ q ∈ S, height H q = 1) (hSm : ∀ q ∈ S, q ≤ m)
    (hSj : ∀ q ∈ S, ∃ n, m ≤ (F q)^[n] (⊤ : α) ∧ (F q)^[n + 1] (⊤ : α) ≤ m) (hS0 : S.Nonempty) :
    ∃ X, 2 < height H X ∧ height H (F ⊥ X) = 1 ∧ F ⊥ X ≤ m ∧ F ⊥ X ∉ S ∧
      ∀ q ∈ S, ∀ k, height H ((F (F ⊥ X))^[k] (⊤ : α)) ≤ 2 → ¬ q ≤ (F (F ⊥ X))^[k] (⊤ : α) := by
  have hR12 : Rk F 1 ⊆ Rk F 2 := Rk_mono (F := F) (by norm_num)
  have hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2 := fun z hz => hk2 z (hR12 ((mem_one_iff ha).2 hz))
  have hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥ := fun B hB h => by have := hZT B h; omega
  have hTa : ∀ x ∈ Rk F 1, ∀ y, 2 < height H y → ¬ y ≤ F x y := fun x hx y hy hc => by
    have := hk2 y (mem_succ_of_cell (k := 1) hx le_rfl (Or.inr hc)); omega
  have hmR : m ∈ Rk F 1 := (mem_one_iff ha).2 hm0
  have hbelowZ : ∀ {t : α}, t ≤ m → t ∈ Rk F 1 := fun ht =>
    (mem_one_iff ha).2 (le_bot_iff.1 (((F ⊥).mono ht).trans (le_of_eq hm0)))
  obtain ⟨i', hi', hmin'⟩ := exists_first_low ((ta_iff_lands hn _).1 (hTa _ hmR))
  have hnl : ¬ (F m)^[i'] (⊤ : α) ≤ m := land_not_le hk2 hmR htop hi' hmin'
  have hml : ¬ m ≤ (F m)^[i'] (⊤ : α) := fun h =>
    hnl (le_of_eq (eq_of_le_of_height_ge hn h (by omega)).symm)
  obtain ⟨K, hK, hr, hns⟩ := exists_leave hml
  exact selfStar_jump hn hne hm2 hr (hmin' K hK) hns (fun t _ htm => tb_of_tight hk2 (hbelowZ htm)) S hS1 hSm hSj hS0

/-- **The third colour of a 2-cycle in regime R1 does not point back (W0).**  Under `twoCycle_third_W0`'s
hypotheses there is a high-column atom value `τ ≤ c ⊔ d`, `τ ∉ {c, d}`, such that neither `c` nor `d` lies below any
low element of row `τ`'s descent (in particular below `λ(τ)`): `τ` has no K-edge into the cycle. -/
theorem twoCycle_third_free_W0 {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    {c d : α} {n n' : ℕ} (hc : height H c = 1) (hd : height H d = 1) (hcd : c ≠ d)
    (hcl : (F c)^[n + 1] (⊤ : α) = d) (hdl : (F d)^[n' + 1] (⊤ : α) = c)
    (hJu : c ⊔ d ≤ (F c)^[n] (⊤ : α)) (hJv : c ⊔ d ≤ (F d)^[n'] (⊤ : α)) :
    ∃ X, 2 < height H X ∧ height H (F ⊥ X) = 1 ∧ F ⊥ X ≤ c ⊔ d ∧ F ⊥ X ≠ c ∧ F ⊥ X ≠ d ∧
      ∀ k, height H ((F (F ⊥ X))^[k] (⊤ : α)) ≤ 2 →
        ¬ c ≤ (F (F ⊥ X))^[k] (⊤ : α) ∧ ¬ d ≤ (F (F ⊥ X))^[k] (⊤ : α) := by
  have hJ0 : F ⊥ (c ⊔ d) = ⊥ :=
    le_bot_iff.1 (((F ⊥).mono (le_inf hJu hJv)).trans (le_of_eq (twoCycle_B_Z hn hc hd hcd hcl hdl)))
  have hR12 : Rk F 1 ⊆ Rk F 2 := Rk_mono (F := F) (by norm_num)
  have hJ2 : height H (c ⊔ d) = 2 :=
    (join_of_two_atoms hn hc hd hcd le_sup_left le_sup_right (hk2 _ (hR12 ((mem_one_iff ha).2 hJ0)))).2
  obtain ⟨X, hX, h1, hle, hnS, hno⟩ := jumpStar_W0 hn ha hk2 htop hJ0 hJ2 ({c, d} : Set α)
    (by rintro q (rfl | rfl) <;> assumption) (by rintro q (rfl | rfl); exacts [le_sup_left, le_sup_right])
    (by
      rintro q (rfl | rfl)
      · exact ⟨n, hJu, hcl ▸ le_sup_right⟩
      · exact ⟨n', hJv, hdl ▸ le_sup_left⟩)
    ⟨c, Or.inl rfl⟩
  refine ⟨X, hX, h1, hle, fun e => hnS (Or.inl e), fun e => hnS (Or.inr e), fun k hk => ⟨?_, ?_⟩⟩
  · exact hno c (Or.inl rfl) k hk
  · exact hno d (Or.inr rfl) k hk

/-- **BCert payoff (worker, §34.3z³²⁹).**  In W0, if the last-high meet `B = u_n ⊓ v_{n'}` of a 2-cycle of atom
landings is a Cert1 row (its landing leaves `Z` with `φ`-value below `B`), there is a μ-fixed atom.  So BCert excludes
2-cycles of atom landings from W0 ∧ NoFix; no ColourGain is used. -/
theorem fixed_of_twoCycle_bCert {H : ℕ} (hn : NoChain α (H + 1)) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    (ha : a F ⊥ = ⊥) (htop : 2 < height H (⊤ : α))
    {c d : α} {n n' : ℕ} (hc : height H c = 1) (hd : height H d = 1) (hcd : c ≠ d)
    (hcl : (F c)^[n + 1] (⊤ : α) = d) (hdl : (F d)^[n' + 1] (⊤ : α) = c)
    (hcert : ∀ i, height H ((F ((F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α)))^[i] (⊤ : α)) ≤ 2 →
      (∀ j < i, 2 < height H ((F ((F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α)))^[j] (⊤ : α))) →
      F ⊥ ((F ((F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α)))^[i] (⊤ : α)) ≠ ⊥ ∧
      F ⊥ ((F ((F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α)))^[i] (⊤ : α)) ≤ (F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α)) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 ∧
      (∀ j < k, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[k] (⊤ : α)) = q := by
  set B := (F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α) with hBdef
  have hB0 : F ⊥ B = ⊥ := twoCycle_B_Z hn hc hd hcd hcl hdl
  have hBR : B ∈ Rk F 1 := (mem_one_iff ha).2 hB0
  have hTa : ∀ y, 2 < height H y → ¬ y ≤ F B y := fun y hy hcell => by
    have := hk2 y (mem_succ_of_cell (k := 1) hBR le_rfl (Or.inr hcell)); omega
  obtain ⟨i, hi, hmin⟩ := exists_first_low ((ta_iff_lands hn _).1 hTa)
  obtain ⟨hex, hdom⟩ := hcert i hi hmin
  exact certAtom_of_cert1Row hn hk2 ha htop hB0 hi hmin hex hdom

end Mordor.OrbitHeight
