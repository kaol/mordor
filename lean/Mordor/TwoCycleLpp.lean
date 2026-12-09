import Mordor.TwoCycleMixed

/-!
# TwoCycleLpp: the least prefixed point above a 2-cycle (brief run 33, briefer)

Setting as in `TwoCycleJump.lean`.  For any `J`, `lpp J := sInf {t | J ≤ t ∧ φ t ≤ t}` is the least `φ`-prefixed
element above `J` (the object of `hinge`, `noClosedCycle`, `exists_pendant`).

* `lpp_le`, `lpp_prefixed`, `le_lpp`: basic facts.
* `lpp_eq`: `lpp J = φ(lpp J) ⊔ J` for every `J` (no hypothesis on `F`).
* `lpp_le_desc`: `lpp J` lies below every descent element (of any row) that lies above `J` (`land_capture`).
* `lpp_twoCycle_avoid`: for a 2-cycle of atom landings (`λ(c) = d`, `λ(d) = c`), neither `c` nor `d` lies below
  `φ(lpp (c ⊔ d))`.
* `lpp_twoCycle_meet_Z`: `u_n ⊓ lpp(c ⊔ d)` and `v_{n'} ⊓ lpp(c ⊔ d)` lie in `Z` (no ZT, no W0).
* `lpp_twoCycle_low`: if `lpp(c ⊔ d)` has height `≤ 2` then it lies in `Z` (`prefixed_above_atomLandings`).
* `lpp_twoCycle_R1` (ZT): in regime R1 (`c ⊔ d ≤ u_n`, `c ⊔ d ≤ v_{n'}`) `lpp(c ⊔ d) = B = u_n ⊓ v_{n'} = c ⊔ d`.
* `lpp_twoCycle_mixed` (ZT): in the mixed regime `lpp(c ⊔ d) = c ⊔ d ∈ Z` while `B = c`; so `B ∉ {T, φ T}`:
  LppB (`B ∈ {T, φ T}`) implies NoMixed.
* `lastHigh_meet_Z`: two rows landing at DISTINCT atoms: the meet of their last high elements lies in `Z`
  (`twoCycle_B_Z` for any pair of atom landings; every pairwise meet of an atom-landing cycle of length ≥ 3).
* `certAtom_of_lppCert`: W0, a 2-cycle whose `T = lpp(c ⊔ d)` is a Cert1 row or has `φ T` μ-fixed: CertAtom.
  (Its hypothesis LppCert is REFUTED at H 12: cex/b33_lppcert_s281lat_h12.json.)
* `atomLanding_closed_fixFree`: a row landing at an atom `d ∈ Z` has `d` as the only atom below its landing and is not
  μ-fixed; so a 2-cycle (any atom λ-cycle) of `Z` is a fix-free K-closed set (ladder audit of STC).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- The least `φ`-prefixed element above `J`. -/
def lpp (F : α →o α →o α) (J : α) : α := sInf {t | J ≤ t ∧ F ⊥ t ≤ t}

theorem lpp_le {J t : α} (hJ : J ≤ t) (ht : F ⊥ t ≤ t) : lpp F J ≤ t := sInf_le ⟨hJ, ht⟩

theorem le_lpp (J : α) : J ≤ lpp F J := le_sInf fun _ h => h.1

theorem lpp_prefixed (J : α) : F ⊥ (lpp F J) ≤ lpp F J :=
  le_sInf fun t ht => ((F ⊥).mono (sInf_le ht)).trans ht.2

/-- `lpp J = φ(lpp J) ⊔ J`. -/
theorem lpp_eq (J : α) : lpp F J = F ⊥ (lpp F J) ⊔ J := by
  apply le_antisymm _ (sup_le (lpp_prefixed J) (le_lpp J))
  apply lpp_le le_sup_right
  exact ((F ⊥).mono (sup_le (lpp_prefixed J) (le_lpp J))).trans le_sup_left

/-- `lpp J` lies below every descent element above `J`. -/
theorem lpp_le_desc {J x : α} {i : ℕ} (hJ : J ≤ (F x)^[i] (⊤ : α)) : lpp F J ≤ (F x)^[i] (⊤ : α) :=
  land_capture hJ (le_of_eq (lpp_eq J))

/-- Neither atom of a 2-cycle lies below `φ(lpp(c ⊔ d))`. -/
theorem lpp_twoCycle_avoid {H : ℕ} (hn : NoChain α (H + 1)) {c d : α} {n n' : ℕ}
    (hc : height H c = 1) (hd : height H d = 1) (hcd : c ≠ d)
    (hcl : (F c)^[n + 1] (⊤ : α) = d) (hdl : (F d)^[n' + 1] (⊤ : α) = c) :
    ¬ c ≤ F ⊥ (lpp F (c ⊔ d)) ∧ ¬ d ≤ F ⊥ (lpp F (c ⊔ d)) := by
  set T := lpp F (c ⊔ d) with hT
  have hTe : T = F ⊥ T ⊔ (c ⊔ d) := lpp_eq (c ⊔ d)
  have hdT : d ≤ T := le_sup_right.trans (le_lpp (c ⊔ d))
  have hcT : c ≤ T := le_sup_left.trans (le_lpp (c ⊔ d))
  constructor
  · intro h
    -- `T = φ(T) ⊔ d`, and `d` is row `c`'s landing: `T ≤ d`
    have hcap : T ≤ F ⊥ T ⊔ d := by
      calc T = F ⊥ T ⊔ (c ⊔ d) := hTe
        _ ≤ F ⊥ T ⊔ d := sup_le le_sup_left (sup_le (h.trans le_sup_left) le_sup_right)
    have := land_capture (x := c) (i := n + 1) (le_of_eq hcl.symm) hcap
    rw [hcl] at this
    exact hcd (eq_of_le_of_height_ge hn (hcT.trans this) (by rw [hc, hd]))
  · intro h
    have hcap : T ≤ F ⊥ T ⊔ c := by
      calc T = F ⊥ T ⊔ (c ⊔ d) := hTe
        _ ≤ F ⊥ T ⊔ c := sup_le le_sup_left (sup_le le_sup_right (h.trans le_sup_left))
    have := land_capture (x := d) (i := n' + 1) (le_of_eq hdl.symm) hcap
    rw [hdl] at this
    exact hcd (eq_of_le_of_height_ge hn (hdT.trans this) (by rw [hc, hd])).symm

/-- An atom not below `y` meets `y` at `⊥`. -/
theorem atom_inf_eq_bot {H : ℕ} (hn : NoChain α (H + 1)) {d y : α} (hd : height H d = 1) (hdy : ¬ d ≤ y) :
    d ⊓ y = ⊥ := by
  by_contra h0
  have hlt : d ⊓ y < d := lt_of_le_of_ne inf_le_left (fun e => hdy (e ▸ inf_le_right))
  have h1 := height_strictMono hn hlt
  have h2 := height_strictMono hn (bot_lt_iff_ne_bot.2 h0)
  rw [height_bot_eq_zero] at h2
  omega

/-- The meets of `lpp(c ⊔ d)` with the last high elements lie in `Z`. -/
theorem lpp_twoCycle_meet_Z {H : ℕ} (hn : NoChain α (H + 1)) {c d : α} {n n' : ℕ}
    (hc : height H c = 1) (hd : height H d = 1) (hcd : c ≠ d)
    (hcl : (F c)^[n + 1] (⊤ : α) = d) (hdl : (F d)^[n' + 1] (⊤ : α) = c) :
    F ⊥ ((F c)^[n] (⊤ : α) ⊓ lpp F (c ⊔ d)) = ⊥ ∧ F ⊥ ((F d)^[n'] (⊤ : α) ⊓ lpp F (c ⊔ d)) = ⊥ := by
  obtain ⟨hcφ, hdφ⟩ := lpp_twoCycle_avoid (F := F) hn hc hd hcd hcl hdl
  constructor
  · have h1 : F ⊥ ((F c)^[n] (⊤ : α) ⊓ lpp F (c ⊔ d)) ≤ d := by
      rw [← hcl, Function.iterate_succ_apply']
      exact ((F.mono bot_le) _).trans ((F c).mono inf_le_left)
    have h2 : F ⊥ ((F c)^[n] (⊤ : α) ⊓ lpp F (c ⊔ d)) ≤ F ⊥ (lpp F (c ⊔ d)) := (F ⊥).mono inf_le_right
    have := le_inf h1 h2
    rw [atom_inf_eq_bot hn hd hdφ] at this
    exact le_bot_iff.1 this
  · have h1 : F ⊥ ((F d)^[n'] (⊤ : α) ⊓ lpp F (c ⊔ d)) ≤ c := by
      rw [← hdl, Function.iterate_succ_apply']
      exact ((F.mono bot_le) _).trans ((F d).mono inf_le_left)
    have h2 : F ⊥ ((F d)^[n'] (⊤ : α) ⊓ lpp F (c ⊔ d)) ≤ F ⊥ (lpp F (c ⊔ d)) := (F ⊥).mono inf_le_right
    have := le_inf h1 h2
    rw [atom_inf_eq_bot hn hc hcφ] at this
    exact le_bot_iff.1 this

/-- A low `lpp(c ⊔ d)` lies in `Z`. -/
theorem lpp_twoCycle_low {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) {c d : α} {n n' : ℕ}
    (hc : height H c = 1) (hd : height H d = 1) (hcd : c ≠ d)
    (hcl : (F c)^[n + 1] (⊤ : α) = d) (hdl : (F d)^[n' + 1] (⊤ : α) = c)
    (hlow : height H (lpp F (c ⊔ d)) ≤ 2) : F ⊥ (lpp F (c ⊔ d)) = ⊥ :=
  prefixed_above_atomLandings hn ha hc hd hcd hdl hcl (le_sup_left.trans (le_lpp _))
    (le_sup_right.trans (le_lpp _)) hlow (lpp_prefixed _)

/-- **Regime R1: `lpp(c ⊔ d) = B = c ⊔ d`** (ZT). -/
theorem lpp_twoCycle_R1 {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    {c d : α} {n n' : ℕ} (hc : height H c = 1) (hd : height H d = 1) (hcd : c ≠ d)
    (hcl : (F c)^[n + 1] (⊤ : α) = d) (hdl : (F d)^[n' + 1] (⊤ : α) = c)
    (hJu : c ⊔ d ≤ (F c)^[n] (⊤ : α)) (hJv : c ⊔ d ≤ (F d)^[n'] (⊤ : α)) :
    lpp F (c ⊔ d) = (F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α) ∧
      (F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α) = c ⊔ d := by
  set B := (F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α) with hB
  have hB0 : F ⊥ B = ⊥ := twoCycle_B_Z hn hc hd hcd hcl hdl
  have hJB : c ⊔ d ≤ B := le_inf hJu hJv
  obtain ⟨hBJ, -⟩ := join_of_two_atoms hn hc hd hcd (le_sup_left.trans hJB) (le_sup_right.trans hJB) (hZT B hB0)
  refine ⟨le_antisymm (le_inf (lpp_le_desc hJu) (lpp_le_desc hJv)) (hBJ ▸ le_lpp _), hBJ⟩

/-- **Mixed regime: `lpp(c ⊔ d) = c ⊔ d ∈ Z` and `B = c`** (ZT).  So `B ≠ lpp(c ⊔ d)` and `B ≠ φ(lpp(c ⊔ d)) = ⊥`. -/
theorem lpp_twoCycle_mixed {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    {c d : α} {n n' : ℕ} (hc : height H c = 1) (hd : height H d = 1) (hcd : c ≠ d)
    (hcl : (F c)^[n + 1] (⊤ : α) = d) (hdl : (F d)^[n' + 1] (⊤ : α) = c)
    (hcU : c ≤ (F c)^[n] (⊤ : α)) (hdV : ¬ d ≤ (F d)^[n'] (⊤ : α)) :
    lpp F (c ⊔ d) = c ⊔ d ∧ F ⊥ (lpp F (c ⊔ d)) = ⊥ ∧
      (F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α) = c ∧
      (F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α) ≠ lpp F (c ⊔ d) ∧
      (F c)^[n] (⊤ : α) ⊓ (F d)^[n'] (⊤ : α) ≠ F ⊥ (lpp F (c ⊔ d)) := by
  obtain ⟨K, -, -, -, -, hJ0, hJ2, hB⟩ := twoCycle_mixed_corner hn hZT hc hd hcd hcl hdl hcU hdV
  have hT : lpp F (c ⊔ d) = c ⊔ d := le_antisymm (lpp_le le_rfl (le_of_eq hJ0 |>.trans bot_le)) (le_lpp _)
  have hT0 : F ⊥ (lpp F (c ⊔ d)) = ⊥ := by rw [hT]; exact hJ0
  refine ⟨hT, hT0, hB, ?_, ?_⟩
  · rw [hB, hT]; intro e
    have : d ≤ c := e ▸ le_sup_right
    exact hcd (eq_of_le_of_height_ge hn this (by rw [hc, hd])).symm
  · rw [hB, hT0]; intro e
    have := height_strictMono hn (bot_lt_iff_ne_bot.2 (show c ≠ ⊥ from fun h => by rw [h, height_bot_eq_zero] at hc; omega))
    rw [e] at this; exact lt_irrefl _ this

/-- **Last-high meets of two atom landings lie in `Z`.**  Rows `x`, `y` landing at DISTINCT atoms `e`, `e'` (indices
`n+1`, `m+1`): `φ(x_n ⊓ y_m) = ⊥`.  No hypothesis on `F`. -/
theorem lastHigh_meet_Z {H : ℕ} (hn : NoChain α (H + 1)) {x y e e' : α} {n m : ℕ}
    (he : height H e = 1) (he' : height H e' = 1) (hee : e ≠ e')
    (hx : (F x)^[n + 1] (⊤ : α) = e) (hy : (F y)^[m + 1] (⊤ : α) = e') :
    F ⊥ ((F x)^[n] (⊤ : α) ⊓ (F y)^[m] (⊤ : α)) = ⊥ := by
  have h1 : F ⊥ ((F x)^[n] (⊤ : α) ⊓ (F y)^[m] (⊤ : α)) ≤ e := by
    rw [← hx, Function.iterate_succ_apply']
    exact ((F.mono bot_le) _).trans ((F x).mono inf_le_left)
  have h2 : F ⊥ ((F x)^[n] (⊤ : α) ⊓ (F y)^[m] (⊤ : α)) ≤ e' := by
    rw [← hy, Function.iterate_succ_apply']
    exact ((F.mono bot_le) _).trans ((F y).mono inf_le_right)
  have := le_inf h1 h2
  rw [inf_eq_bot_of_atoms hn he he' hee] at this
  exact le_bot_iff.1 this

/-- **LppCert payoff** (W0): if `T = lpp(c ⊔ d)` (any `J` in fact) is a Cert1 row of `Z`, or `φ(T)` is a μ-fixed atom,
there is a μ-fixed atom. -/
theorem certAtom_of_lppCert {H : ℕ} (hn : NoChain α (H + 1)) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    (ha : a F ⊥ = ⊥) (htop : 2 < height H (⊤ : α)) (J : α)
    (h : (F ⊥ (lpp F J) = ⊥ ∧ ∀ i, height H ((F (lpp F J))^[i] (⊤ : α)) ≤ 2 →
          (∀ j < i, 2 < height H ((F (lpp F J))^[j] (⊤ : α))) →
          F ⊥ ((F (lpp F J))^[i] (⊤ : α)) ≠ ⊥ ∧ F ⊥ ((F (lpp F J))^[i] (⊤ : α)) ≤ lpp F J) ∨
        (∃ q, q = F ⊥ (lpp F J) ∧ q ∈ Rk F 1 ∧ height H q = 1 ∧ ∃ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 ∧
          (∀ j < k, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[k] (⊤ : α)) = q)) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 ∧
      (∀ j < k, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[k] (⊤ : α)) = q := by
  rcases h with ⟨hT0, hcert⟩ | ⟨q, -, hq⟩
  · have hTR : lpp F J ∈ Rk F 1 := (mem_one_iff ha).2 hT0
    have hTa : ∀ y, 2 < height H y → ¬ y ≤ F (lpp F J) y := fun y hy hcell => by
      have := hk2 y (mem_succ_of_cell (k := 1) hTR le_rfl (Or.inr hcell)); omega
    obtain ⟨i, hi, hmin⟩ := exists_first_low ((ta_iff_lands hn _).1 hTa)
    obtain ⟨hex, hdom⟩ := hcert i hi hmin
    exact certAtom_of_cert1Row hn hk2 ha htop hT0 hi hmin hex hdom
  · exact ⟨q, hq.1, hq.2⟩

/-- **A 2-cycle is a fix-free K-closed set** (ladder audit of STC).  If row `c` lands (first low index `n+1`) at the
atom `d ∈ Z`, then every landing index of row `c` is `n+1`, the only atom below the landing is `d`, and `c` is not
μ-fixed (`φ(λ(c)) = ⊥ ≠ c`).  Applied to both rows of a 2-cycle: `{c, d}` is forward-closed under K and fix-free,
so STC ("every fix-free closed set contains a 2-cycle") is equivalent to "every minimal fix-free closed set (sink)
IS a 2-cycle". -/
theorem atomLanding_closed_fixFree {H : ℕ} (hn : NoChain α (H + 1)) {c d : α} {n : ℕ}
    (hc : height H c = 1) (hd : height H d = 1) (hd0 : F ⊥ d = ⊥)
    (hcl : (F c)^[n + 1] (⊤ : α) = d) (hmin : ∀ j < n + 1, 2 < height H ((F c)^[j] (⊤ : α))) :
    (∀ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      ∀ e, height H e = 1 → e ≤ (F c)^[k] (⊤ : α) → e = d) ∧
    (∀ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      F ⊥ ((F c)^[k] (⊤ : α)) ≠ c) := by
  have hk : ∀ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) → k = n + 1 := by
    intro k hk hkm
    rcases lt_trichotomy k (n + 1) with h | h | h
    · have := hmin k h; omega
    · exact h
    · have := hkm (n + 1) h; rw [hcl] at this; omega
  refine ⟨fun k h1 h2 e he hle => ?_, fun k h1 h2 => ?_⟩
  · rw [hk k h1 h2, hcl] at hle
    exact eq_of_le_of_height_ge hn hle (by rw [he, hd])
  · rw [hk k h1 h2, hcl, hd0]
    intro h
    have := height_strictMono hn (bot_lt_iff_ne_bot.2 (show c ≠ ⊥ from fun h' => by
      rw [h', height_bot_eq_zero] at hc; omega))
    rw [← h, height_bot_eq_zero] at this; omega

/-- **An atom landing is a colour** (W0; worker, §332).  If a row `x ∈ Z` lands (first low index `n+1`) at an atom
`d`, then `d ∈ Z` (an exiting landing has height 2, `exit_atom`) and `d = φ(x_n)` is a `φ`-value (connector: `φ(x_n) ≤
F(x, x_n) = d`, and `φ(x_n) ≠ ⊥` because `x_n` is high).  So in a sink whose members all land at atoms, the unique
K-successor of `c` is `λ(c)` itself (`atomLanding_closed_fixFree`): the step A1.3 of brief run 33. -/
theorem atomLanding_colour {H : ℕ} (hn : NoChain α (H + 1)) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    (ha : a F ⊥ = ⊥) (htop : 2 < height H (⊤ : α)) {x d : α} {n : ℕ} (hx : x ∈ Rk F 1)
    (hd : height H d = 1) (hxl : (F x)^[n + 1] (⊤ : α) = d)
    (hmin : ∀ j < n + 1, 2 < height H ((F x)^[j] (⊤ : α))) :
    F ⊥ d = ⊥ ∧ F ⊥ ((F x)^[n] (⊤ : α)) = d := by
  have hR12 : Rk F 1 ⊆ Rk F 2 := Rk_mono (F := F) (by norm_num)
  refine ⟨?_, ?_⟩
  · by_contra hex
    have hi : height H ((F x)^[n + 1] (⊤ : α)) ≤ 2 := by rw [hxl, hd]; omega
    have := (exit_atom hn hk2 ha hx htop hi hmin (by rwa [hxl])).1
    rw [hxl, hd] at this; omega
  · have hle : F ⊥ ((F x)^[n] (⊤ : α)) ≤ d := by
      rw [← hxl, Function.iterate_succ_apply']
      exact (F.mono bot_le) _
    have hne : F ⊥ ((F x)^[n] (⊤ : α)) ≠ ⊥ := fun h0 => by
      have := hk2 _ (hR12 ((mem_one_iff ha).2 h0)); have := hmin n (by omega); omega
    have h1 := height_strictMono hn (bot_lt_iff_ne_bot.2 hne)
    rw [height_bot_eq_zero] at h1
    exact eq_of_le_of_height_ge hn hle (by rw [hd]; omega)

/-- **Last-high meets of rows with disjoint landings lie in `Z`** (worker, §333).  Rows `x`, `y` whose descents reach
`l`, `l'` at indices `n+1`, `m+1` with `l ⊓ l' = ⊥`: `φ(x_n ⊓ y_m) = ⊥`.  No hypothesis on `F`.  This covers a K-edge of a
fix-free sink whose landings share no atom, e.g. an atom landing `λ(c) = c'` next to an exiting line `λ(c') ∌ c'`
(the H 12 sink of §34.3z³³³), where `lastHigh_meet_Z` (two atom landings) does not apply. -/
theorem lastHigh_meet_Z_of_inf {x y l l' : α} {n m : ℕ}
    (hx : (F x)^[n + 1] (⊤ : α) = l) (hy : (F y)^[m + 1] (⊤ : α) = l') (hll : l ⊓ l' = ⊥) :
    F ⊥ ((F x)^[n] (⊤ : α) ⊓ (F y)^[m] (⊤ : α)) = ⊥ := by
  have h1 : F ⊥ ((F x)^[n] (⊤ : α) ⊓ (F y)^[m] (⊤ : α)) ≤ l := by
    rw [← hx, Function.iterate_succ_apply']
    exact ((F.mono bot_le) _).trans ((F x).mono inf_le_left)
  have h2 : F ⊥ ((F x)^[n] (⊤ : α) ⊓ (F y)^[m] (⊤ : α)) ≤ l' := by
    rw [← hy, Function.iterate_succ_apply']
    exact ((F.mono bot_le) _).trans ((F y).mono inf_le_right)
  have := le_inf h1 h2
  rw [hll] at this
  exact le_bot_iff.1 this

end Mordor.OrbitHeight

