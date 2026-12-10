import Mordor.EnvLand

/-!
# Brief run 36: envN violators are certificates (EnvViolFix)

At a candidate cut `w` (`φ(⊤) ≤ w`), an envN violator `(c, y)` (atom `c` of `Z`, high `y`, `envN(c, y) ⊓ w ≤ c`) is a
μ-fixed atom of `F` in every case but one. No cut is named: the dirt at ANY cut is the certificate.

* `eq_atom_of_le`: a nonzero element below an atom is that atom.
* `dip_land`: if the landing `λ(x)` of a row `x` meets `w` below an atom `c`, then `c ≤ λ(x)` and `φ(λ(x)) ≤ c`
  (the step before the landing is high, so `⊥ ≠ φ(u_{i-1}) ≤ λ(x) ⊓ w ≤ c`; ZT only).
* `envViol_fixed_lineFree`: a line-free envN violator is μ-fixed (its own landing exits to it).
* `envViol_fixed_viaLine`: if some line `m` of `Z` above `c` has `λ(m) ⊓ w ≤ c` and `λ(m)` is not itself a line of `Z`
  above `c`, then `c` is μ-fixed (row `m` exits to `c`; `exitFixed_of_dom`).
* `envViol_fixed_oneLine`, `envViol_fixed_commonLanding`: the one-line case, and the case where all lines of `Z` above
  `c` share one landing.
* `EnvViolFix`, `EnvViolFix2` (the residual case), `envViolFix_of_2`, `reduceN_of_envViolFix`,
  `certAtom_of_envViolFix2`: CertAtom for every map follows from EnvViolFix2 (no IH needed).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

theorem eq_atom_of_le {H : ℕ} (hn : NoChain α (H + 1)) {x c : α} (hxc : x ≤ c) (hx : x ≠ ⊥)
    (hc : height H c = 1) : x = c := by
  have := height_strictMono hn (bot_lt_iff_ne_bot.2 hx)
  rw [height_bot_eq_zero] at this
  exact eq_of_le_of_height_ge hn hxc (by omega)

/-- **Dip.** The landing of row `x` meets `w ≥ φ(⊤)` below an atom `c` ⟹ `c ≤ λ(x)` and `φ(λ(x)) ≤ c`. -/
theorem dip_land {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    (htop : 2 < height H (⊤ : α)) {x c w : α} {i : ℕ}
    (hmin : ∀ j < i, 2 < height H ((F x)^[j] (⊤ : α))) (hi : height H ((F x)^[i] (⊤ : α)) ≤ 2)
    (hc : height H c = 1) (hφw : F ⊥ ⊤ ≤ w) (hlw : (F x)^[i] (⊤ : α) ⊓ w ≤ c) :
    c ≤ (F x)^[i] (⊤ : α) ∧ F ⊥ ((F x)^[i] (⊤ : α)) ≤ c := by
  cases i with
  | zero => simp at hi; omega
  | succ k =>
    have hvk := hmin k (Nat.lt_succ_self k)
    set v := (F x)^[k] (⊤ : α) with hv
    have hp : (F x)^[k + 1] (⊤ : α) = F x v := Function.iterate_succ_apply' _ _ _
    have hφv : F ⊥ v ≤ (F x)^[k + 1] (⊤ : α) := hp ▸ (F.mono bot_le) v
    have hφvw : F ⊥ v ≤ w := ((F ⊥).mono le_top).trans hφw
    have hle : F ⊥ v ≤ c := (le_inf hφv hφvw).trans hlw
    have hne : F ⊥ v ≠ ⊥ := fun h0 => by have := hZT v h0; omega
    have heq : F ⊥ v = c := eq_atom_of_le hn hle hne hc
    refine ⟨heq ▸ hφv, ?_⟩
    set p := (F x)^[k + 1] (⊤ : α) with hpdef
    have hstep : F x p ≤ p := by
      have := iter_antitone_of_le (F x).monotone (le_top : F x ⊤ ≤ ⊤) (Nat.le_succ (k + 1))
      rwa [Function.iterate_succ_apply'] at this
    exact (le_inf (((F.mono bot_le) p).trans hstep) (((F ⊥).mono le_top).trans hφw)).trans hlw

/-- **A line-free envN violator is μ-fixed.** -/
theorem envViol_fixed_lineFree {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    (htop : 2 < height H (⊤ : α)) {c w y : α} {i : ℕ}
    (hc0 : F ⊥ c = ⊥) (hc1 : height H c = 1) (hfree : ¬ (upLines F H c).Nonempty)
    (hi : height H ((F c)^[i] (⊤ : α)) ≤ 2) (hmin : ∀ j < i, 2 < height H ((F c)^[j] (⊤ : α)))
    (hTb : ∀ y, 2 < height H y → ¬ F c y ≤ c) (hφw : F ⊥ ⊤ ≤ w) (hy : 2 < height H y)
    (hviol : envNv F H c y ⊓ w ≤ c) : F ⊥ ((F c)^[i] (⊤ : α)) = c := by
  have hcb : c ≠ ⊥ := fun e => by rw [e, height_bot_eq_zero] at hc1; omega
  have hv : envNv F H c y = envE F H c y := by
    unfold envNv; rw [if_pos ⟨hc0, by omega⟩, if_neg hcb, if_neg hfree]
  rw [hv] at hviol
  have hlw : (F c)^[i] (⊤ : α) ⊓ w ≤ c := (inf_le_inf_right w (iter_le_envE hn hy hi)).trans hviol
  obtain ⟨hcp, hφp⟩ := dip_land hn hZT htop hmin hi hc1 hφw hlw
  have hpc : ¬ (F c)^[i] (⊤ : α) ≤ c := land_not_le_row hmin htop hTb
  refine eq_atom_of_le hn hφp (fun h0 => hfree ⟨(F c)^[i] (⊤ : α), h0, ?_, hcp⟩) hc1
  have := height_strictMono hn (lt_of_le_of_ne hcp (fun e => hpc (e ▸ le_rfl)))
  omega

/-- **Exit through a line.** A line `m` of `Z` above the atom `c` whose landing meets `w` below `c` and is not itself a
line of `Z` above `c` exits to `c`, and row `c` lands there: `c` is μ-fixed. -/
theorem envViol_fixed_viaLine {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α)) {c m w : α} {i : ℕ}
    (hc0 : F ⊥ c = ⊥) (hc1 : height H c = 1) (hm : m ∈ upLines F H c)
    (hi : height H ((F m)^[i] (⊤ : α)) ≤ 2) (hmin : ∀ j < i, 2 < height H ((F m)^[j] (⊤ : α)))
    (hφw : F ⊥ ⊤ ≤ w) (hlw : (F m)^[i] (⊤ : α) ⊓ w ≤ c) (hnot : (F m)^[i] (⊤ : α) ∉ upLines F H c) :
    ∃ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 ∧ (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) ∧
      F ⊥ ((F c)^[k] (⊤ : α)) = c := by
  obtain ⟨hZT, -, -, hTbZ, -⟩ := w0_facts hn ha hk2 htop
  obtain ⟨hcp, hφp⟩ := dip_land hn hZT htop hmin hi hc1 hφw hlw
  have hpm : ¬ (F m)^[i] (⊤ : α) ≤ m := land_not_le_row hmin htop (hTbZ m hm.1)
  have hpne : (F m)^[i] (⊤ : α) ≠ c := fun e => hpm (e ▸ hm.2.2)
  have hp2 : height H ((F m)^[i] (⊤ : α)) = 2 := by
    have := height_strictMono hn (lt_of_le_of_ne hcp (Ne.symm hpne)); omega
  have hφ : F ⊥ ((F m)^[i] (⊤ : α)) = c :=
    eq_atom_of_le hn hφp (fun h0 => hnot ⟨h0, hp2, hcp⟩) hc1
  obtain ⟨k, hk, hkmin, hkφ⟩ := exitFixed_of_dom hn hk2 (x := m) rfl hp2 hc1 ((mem_one_iff ha).2 hc0) hm.2.2 hφ
  exact ⟨k, by rw [hk, hp2], hkmin, hkφ⟩

/-- **The one-line case.** -/
theorem envViol_fixed_oneLine {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α)) {c m w y : α}
    (hc0 : F ⊥ c = ⊥) (hc1 : height H c = 1) (hm : m ∈ upLines F H c) (huniq : ∀ m' ∈ upLines F H c, m' = m)
    (hφw : F ⊥ ⊤ ≤ w) (hy : 2 < height H y) (hviol : envNv F H c y ⊓ w ≤ c) :
    ∃ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 ∧ (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) ∧
      F ⊥ ((F c)^[k] (⊤ : α)) = c := by
  obtain ⟨-, -, hland, hTbZ, -⟩ := w0_facts hn ha hk2 htop
  obtain ⟨i, hi, hmin⟩ := exists_first_low (hland m hm.1)
  have hcb : c ≠ ⊥ := fun e => by rw [e, height_bot_eq_zero] at hc1; omega
  have hv : envE F H m y ≤ envNv F H c y := by
    unfold envNv; rw [if_pos ⟨hc0, by omega⟩, if_neg hcb, if_pos ⟨m, hm⟩]
    exact le_iInf₂ fun m' hm' => by rw [huniq m' hm']
  have hlw : (F m)^[i] (⊤ : α) ⊓ w ≤ c :=
    (inf_le_inf_right w ((iter_le_envE hn hy hi).trans hv)).trans hviol
  refine envViol_fixed_viaLine hn ha hk2 htop hc0 hc1 hm hi hmin hφw hlw fun hp => ?_
  have := huniq _ hp
  exact land_not_le_row hmin htop (hTbZ m hm.1) this.le

/-- **Common landing.** If all lines of `Z` above `c` land at one element `p`, an envN violator `c` is μ-fixed. -/
theorem envViol_fixed_commonLanding {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α)) {c w y p : α}
    (hc0 : F ⊥ c = ⊥) (hc1 : height H c = 1) (hne : (upLines F H c).Nonempty)
    (hp : ∀ m ∈ upLines F H c, ∀ i, height H ((F m)^[i] (⊤ : α)) ≤ 2 →
      (∀ j < i, 2 < height H ((F m)^[j] (⊤ : α))) → (F m)^[i] (⊤ : α) = p)
    (hφw : F ⊥ ⊤ ≤ w) (hy : 2 < height H y) (hviol : envNv F H c y ⊓ w ≤ c) :
    ∃ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 ∧ (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) ∧
      F ⊥ ((F c)^[k] (⊤ : α)) = c := by
  obtain ⟨-, -, hland, hTbZ, -⟩ := w0_facts hn ha hk2 htop
  have hcb : c ≠ ⊥ := fun e => by rw [e, height_bot_eq_zero] at hc1; omega
  have hpv : p ≤ envNv F H c y := by
    unfold envNv; rw [if_pos ⟨hc0, by omega⟩, if_neg hcb, if_pos hne]
    refine le_iInf₂ fun m hm => ?_
    obtain ⟨i, hi, hmin⟩ := exists_first_low (hland m hm.1)
    rw [← hp m hm i hi hmin]; exact iter_le_envE hn hy hi
  obtain ⟨m, hm⟩ := hne
  obtain ⟨i, hi, hmin⟩ := exists_first_low (hland m hm.1)
  have hmp := hp m hm i hi hmin
  have hlw : (F m)^[i] (⊤ : α) ⊓ w ≤ c := by rw [hmp]; exact (inf_le_inf_right w hpv).trans hviol
  refine envViol_fixed_viaLine hn ha hk2 htop hc0 hc1 hm hi hmin hφw hlw fun hpl => ?_
  -- `p` would be a line of `Z` landing on itself
  rw [hmp] at hpl
  obtain ⟨i', hi', hmin'⟩ := exists_first_low (hland p hpl.1)
  have := hp p hpl i' hi' hmin'
  exact land_not_le_row hmin' htop (hTbZ p hpl.1) this.le

/-- **EnvViolFix**: every envN violator at a candidate cut is a μ-fixed atom. -/
def EnvViolFix (F : α →o α →o α) (H : ℕ) : Prop :=
  ∀ w c y : α, w ≠ ⊤ → 2 < height H w → F ⊥ ⊤ ≤ w → F ⊥ c = ⊥ → height H c = 1 → c ≤ w →
    2 < height H y → y ≤ w → envNv F H c y ⊓ w ≤ c →
    ∃ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 ∧ (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) ∧
      F ⊥ ((F c)^[k] (⊤ : α)) = c

/-- **EnvViolFix2** (the residual case): as `EnvViolFix`, for violators `c` with lines of `Z` above, none of which has a
landing that meets `w` below `c` without being a line of `Z` above `c`. -/
def EnvViolFix2 (F : α →o α →o α) (H : ℕ) : Prop :=
  ∀ w c y : α, w ≠ ⊤ → 2 < height H w → F ⊥ ⊤ ≤ w → F ⊥ c = ⊥ → height H c = 1 → c ≤ w →
    2 < height H y → y ≤ w → envNv F H c y ⊓ w ≤ c → (upLines F H c).Nonempty →
    (∀ m ∈ upLines F H c, ∀ i, height H ((F m)^[i] (⊤ : α)) ≤ 2 →
      (∀ j < i, 2 < height H ((F m)^[j] (⊤ : α))) → (F m)^[i] (⊤ : α) ⊓ w ≤ c →
      (F m)^[i] (⊤ : α) ∈ upLines F H c) →
    ∃ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 ∧ (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) ∧
      F ⊥ ((F c)^[k] (⊤ : α)) = c

/-- **EnvViolFix ⟸ EnvViolFix2** in W0. -/
theorem envViolFix_of_2 {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    (htop : 2 < height H (⊤ : α)) (h2 : EnvViolFix2 F H) : EnvViolFix F H := by
  intro w c y hwt hwh hφw hc0 hc1 hcw hy hyw hviol
  obtain ⟨hZT, -, hland, hTbZ, -⟩ := w0_facts hn ha hk2 htop
  by_cases hne : (upLines F H c).Nonempty
  · by_cases hex : ∃ m ∈ upLines F H c, ∃ i, height H ((F m)^[i] (⊤ : α)) ≤ 2 ∧
        (∀ j < i, 2 < height H ((F m)^[j] (⊤ : α))) ∧ (F m)^[i] (⊤ : α) ⊓ w ≤ c ∧
        (F m)^[i] (⊤ : α) ∉ upLines F H c
    · obtain ⟨m, hm, i, hi, hmin, hlw, hnot⟩ := hex
      exact envViol_fixed_viaLine hn ha hk2 htop hc0 hc1 hm hi hmin hφw hlw hnot
    · push_neg at hex
      exact h2 w c y hwt hwh hφw hc0 hc1 hcw hy hyw hviol hne hex
  · obtain ⟨i, hi, hmin⟩ := exists_first_low (hland c hc0)
    exact ⟨i, hi, hmin, envViol_fixed_lineFree hn hZT htop hc0 hc1 hne hi hmin (hTbZ c hc0) hφw hy hviol⟩

/-- **ReduceN ⟸ EnvViolFix**: under NoFix there is no envN violator at all, so the given candidate cut is an atom cut. -/
theorem reduceN_of_envViolFix {H : ℕ} (hn : NoChain α (H + 1)) (h : EnvViolFix F H) : ReduceN F H hn := by
  intro ha _ _ _ hno hc
  obtain ⟨w, hwt, hφw, hwh⟩ := hc
  exact ⟨w, hwt, hφw, hwh, fun c hc0 hc1 hcw y hy hyw hle =>
    hno ⟨c, (mem_one_iff ha).2 hc0, hc1, h w c y hwt hwh hφw hc0 hc1 hcw hy hyw hle⟩⟩

/-- **CertAtom ⟸ EnvViolFix2** for every map (W0 maps suffice; the IH is not used). -/
theorem certAtom_of_envViolFix2 {H : ℕ}
    (hE : ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ G : β →o β →o β,
      a G ⊥ = ⊥ → (∀ z ∈ Rk G 2, height H z ≤ 2) → 2 < height H (⊤ : β) → EnvViolFix2 G H) :
    ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ G : β →o β →o β, CertAtom G H := by
  refine certAtom_of_reduceN_IH fun β _ hnb G _ => ?_
  intro ha hk2 htR hnt hno hc
  have htop : 2 < height H (⊤ : β) := by
    obtain ⟨w, -, -, hwh⟩ := hc
    exact lt_of_lt_of_le hwh ((height_strictMono hnb).monotone le_top)
  exact reduceN_of_envViolFix hnb (envViolFix_of_2 hnb ha hk2 htop (hE β hnb G ha hk2 htop)) ha hk2 htR hnt hno hc


/-! ## LineDip: the residual case is empty, and LC1 -/

/-- **LineDip**: an envN violator `c` under lines of `Z` has a line `m` of `Z` above it whose landing meets `w` below `c`
and is not itself a line of `Z` above `c`. (`LineDip0`: without the last clause.) -/
def LineDip (F : α →o α →o α) (H : ℕ) (strong : Bool) : Prop :=
  ∀ w c y : α, w ≠ ⊤ → 2 < height H w → F ⊥ ⊤ ≤ w → F ⊥ c = ⊥ → height H c = 1 → c ≤ w →
    2 < height H y → y ≤ w → envNv F H c y ⊓ w ≤ c → (upLines F H c).Nonempty →
    ∃ m ∈ upLines F H c, ∃ i, height H ((F m)^[i] (⊤ : α)) ≤ 2 ∧ (∀ j < i, 2 < height H ((F m)^[j] (⊤ : α))) ∧
      (F m)^[i] (⊤ : α) ⊓ w ≤ c ∧ (strong = true → (F m)^[i] (⊤ : α) ∉ upLines F H c)

/-- **LineDip ⟹ EnvViolFix2** (the residual configuration cannot occur). -/
theorem envViolFix2_of_lineDip {H : ℕ} (hD : LineDip F H true) : EnvViolFix2 F H := by
  intro w c y hwt hwh hφw hc0 hc1 hcw hy hyw hviol hne hres
  obtain ⟨m, hm, i, hi, hmin, hlw, hnot⟩ := hD w c y hwt hwh hφw hc0 hc1 hcw hy hyw hviol hne
  exact absurd (hres m hm i hi hmin hlw) (hnot rfl)

/-- A candidate cut is **landing-closed** if the landings of the relevant rows of every atom of `Z` below it (the lines of
`Z` above the atom, else the atom) lie below it. -/
def LandClosed (F : α →o α →o α) (H : ℕ) (w : α) : Prop :=
  ∀ c, F ⊥ c = ⊥ → height H c = 1 → c ≤ w → ∀ r, (r ∈ upLines F H c ∨ (r = c ∧ ¬ (upLines F H c).Nonempty)) →
    ∀ i, height H ((F r)^[i] (⊤ : α)) ≤ 2 → (∀ j < i, 2 < height H ((F r)^[j] (⊤ : α))) → (F r)^[i] (⊤ : α) ≤ w

/-- **LC1 ⟸ LineDip0**: in W0, every landing-closed candidate cut is an atom cut of envN. -/
theorem lc1_of_lineDip0 {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    (htop : 2 < height H (⊤ : α)) (hD : LineDip F H false) {w : α} (hwt : w ≠ ⊤) (hwh : 2 < height H w)
    (hφw : F ⊥ ⊤ ≤ w) (hLC : LandClosed F H w) :
    ∀ c, F ⊥ c = ⊥ → height H c = 1 → c ≤ w → ∀ y, 2 < height H y → y ≤ w → ¬ envNv F H c y ⊓ w ≤ c := by
  obtain ⟨-, -, hland, hTbZ, -⟩ := w0_facts hn ha hk2 htop
  intro c hc0 hc1 hcw y hy hyw hle
  by_cases hne : (upLines F H c).Nonempty
  · obtain ⟨m, hm, i, hi, hmin, hlw, -⟩ := hD w c y hwt hwh hφw hc0 hc1 hcw hy hyw hle hne
    have hmw := hLC c hc0 hc1 hcw m (Or.inl hm) i hi hmin
    exact land_not_le_row hmin htop (hTbZ m hm.1) (((le_inf le_rfl hmw).trans hlw).trans hm.2.2)
  · have hcb : c ≠ ⊥ := fun e => by rw [e, height_bot_eq_zero] at hc1; omega
    obtain ⟨i, hi, hmin⟩ := exists_first_low (hland c hc0)
    exact envNv_noViol_lineFree hn hc0 (by omega) hcb hne hi hmin htop (hTbZ c hc0)
      (hLC c hc0 hc1 hcw c (Or.inr ⟨rfl, hne⟩) i hi hmin) hy hle

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.dip_land
#print axioms Mordor.OrbitHeight.envViol_fixed_lineFree
#print axioms Mordor.OrbitHeight.envViol_fixed_viaLine
#print axioms Mordor.OrbitHeight.envViol_fixed_oneLine
#print axioms Mordor.OrbitHeight.envViol_fixed_commonLanding
#print axioms Mordor.OrbitHeight.envViolFix_of_2
#print axioms Mordor.OrbitHeight.reduceN_of_envViolFix
#print axioms Mordor.OrbitHeight.certAtom_of_envViolFix2
#print axioms Mordor.OrbitHeight.envViolFix2_of_lineDip
#print axioms Mordor.OrbitHeight.lc1_of_lineDip0
