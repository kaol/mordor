import Mordor.ReflectW0N
import Mordor.Cert1Fixed

/-!
# LineCert (§34.3z³³⁷): a self-landing line of an atom-flat restriction is a Cert1 row

Brief run 34's P3. At a candidate cut `w` with Tb_w at every atom of `Z` below `w` (condition (i) of a flat cut), a line
`m ≤ w` of `Z` whose restricted row lands on itself (`λ_w(m) = m`) is a Cert1 row of `F`, provided no line of `Z` lands
at or below itself (W0N). So ReduceΦ needs only condition (i): `goodTop_of_certAtom` on `[⊥, w]` gives a μ-fixed atom of
`F_w` (lifted by `reflectPhi_W0N`) or such a line (certified here).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- `trap_line` with the chain on any row `x ≥ q`. -/
theorem trap_line' {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    {x q l r : α} {m : ℕ} (hqx : q ≤ x) (hm : (F x)^[m] (⊤ : α) = l) (hl : height H l = 2)
    (hq : height H q = 1) (hTb : ∀ y, 2 < height H y → ¬ F q y ≤ q) (hlφ : l ⊓ F ⊥ ⊤ ≤ q)
    (hlr : l ≤ r) (hrr : F q r ≤ r) (hnl : ¬ l ≤ F q r) : r = l := by
  have hsp : ∀ j ≤ m, l ≤ (F x)^[j] (⊤ : α) := fun j hj =>
    hm ▸ iter_antitone_of_le (F x).monotone (le_top : F x ⊤ ≤ ⊤) hj
  have key : ∀ t ≤ m, r ⊓ (F x)^[m - t] (⊤ : α) = l := by
    intro t
    induction t with
    | zero => intro _; rw [Nat.sub_zero, hm]; exact inf_eq_right.2 hlr
    | succ t ih =>
      intro ht
      have IH := ih (by omega)
      set j := m - (t + 1) with hj
      have hjs : m - t = j + 1 := by omega
      rw [hjs, Function.iterate_succ_apply'] at IH
      set sj := (F x)^[j] (⊤ : α)
      set y := r ⊓ sj with hy
      have hly : l ≤ y := le_inf hlr (hsp j (by omega))
      have h1 : F q y ≤ l := by
        rw [← IH]
        exact le_inf (((F q).mono inf_le_left).trans hrr) (((F q).mono inf_le_right).trans ((F.mono hqx) sj))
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

/-- `line_selfLand` with the chain on any row `x ≥ q`. -/
theorem line_selfLand' {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    {x q l m : α} {k : ℕ} (hqx : q ≤ x) (hk : (F x)^[k] (⊤ : α) = l) (hl : height H l = 2)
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
          exact hrp (trap_line' hn hZT hqx hk hl hq hTb hlφ h (hqr.trans hdesc) (fun h' => hnp (h'.trans hqr)))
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

/-- A row `x` cannot land at an atom `c ≤ x`, `c ≠ ⊤`, that satisfies Tb: the step into `c` is from a high `u` with
`F c u ≤ F x u = c`. -/
theorem land_atom_below {H : ℕ}
    {x c : α} {i : ℕ} (hl : (F x)^[i] (⊤ : α) = c) (hcx : c ≤ x) (hct : c ≠ ⊤)
    (hmin : ∀ j < i, 2 < height H ((F x)^[j] (⊤ : α))) (hTb : ∀ y, 2 < height H y → ¬ F c y ≤ c) : False := by
  cases i with
  | zero => exact hct hl.symm
  | succ i =>
    rw [Function.iterate_succ_apply'] at hl
    exact hTb _ (hmin i (by omega)) (hl ▸ (F.mono hcx) _)

/-- §34.3z³⁴⁰ (brief run 35, correction 5): Tb_w at the atoms below `m` gives the weaker hypothesis `hTbL` (no high
`y ≤ w` sends the restricted row of `m` to an atom below `m`), which is all `trap_restrictLine` and `lineCert` use. -/
theorem tbL_of_tbA {H : ℕ} {m w : α}
    (hTbA : ∀ c, height H c = 1 → c ≤ m → ∀ y, 2 < height H y → y ≤ w → ¬ F c y ⊓ w ≤ c) :
    ∀ y, 2 < height H y → y ≤ w → height H (F m y ⊓ w) = 1 → ¬ F m y ⊓ w ≤ m :=
  fun y hy hyw h1 hle => hTbA _ h1 hle y hy hyw (inf_le_inf_right w ((F.mono hle) y))

/-- The restricted trap at a line `m ≤ w` of `Z`, from `hTbL` (implied by Tb_w at the atoms below `m`). -/
theorem trap_restrictLine {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    {m w r : α} {k : ℕ} (hφw : F ⊥ ⊤ ≤ w) (hm2 : height H m = 2)
    (hTbL : ∀ y, 2 < height H y → y ≤ w → height H (F m y ⊓ w) = 1 → ¬ F m y ⊓ w ≤ m)
    (hk : (restrictRow F m w)^[k] w = m) (hmr : m ≤ r) (hrw : r ≤ w)
    (hrr : restrictRow F m w r ≤ r) (hnm : ¬ m ≤ restrictRow F m w r) : r = m := by
  set g := restrictRow F m w
  have hs : g w ≤ w := inf_le_right
  have hsp : ∀ j ≤ k, m ≤ g^[j] w := fun j hj => hk ▸ iter_antitone_of_le g.monotone hs hj
  have hsw : ∀ j, g^[j] w ≤ w := fun j => by simpa using iter_antitone_of_le g.monotone hs (Nat.zero_le j)
  have key : ∀ t ≤ k, r ⊓ g^[k - t] w = m := by
    intro t
    induction t with
    | zero => intro _; rw [Nat.sub_zero, hk]; exact inf_eq_right.2 hmr
    | succ t ih =>
      intro ht
      have IH := ih (by omega)
      set j := k - (t + 1) with hj
      have hjs : k - t = j + 1 := by omega
      rw [hjs, Function.iterate_succ_apply'] at IH
      set sj := g^[j] w
      set y := r ⊓ sj with hy
      have hmy : m ≤ y := le_inf hmr (hsp j (by omega))
      have hyw : y ≤ w := inf_le_left.trans hrw
      have h1 : g y ≤ m := by
        rw [← IH]; exact le_inf ((g.mono inf_le_left).trans hrr) (g.mono inf_le_right)
      have hne : g y ≠ m := fun e => hnm (e ▸ g.mono inf_le_left)
      have hlt : g y < m := lt_of_le_of_ne h1 hne
      have hlow : ¬ 2 < height H y := by
        intro hhi
        have hφne : F ⊥ y ≠ ⊥ := fun e => by have := hZT y e; omega
        have hφg : F ⊥ y ≤ g y := le_inf ((F.mono bot_le) y) (((F ⊥).mono le_top).trans hφw)
        have h0 := height_strictMono hn (bot_lt_iff_ne_bot.2 hφne)
        rw [height_bot_eq_zero] at h0
        have h2 := height_strictMono hn hlt
        have hc : g y = F ⊥ y := (eq_of_le_of_height_ge hn hφg (by omega)).symm
        have hcm : F ⊥ y ≤ m := hc ▸ hlt.le
        have hc1 : height H (F ⊥ y) = 1 := by
          have := height_strictMono hn (lt_of_le_of_ne hcm (fun e => by rw [e] at hc; exact hne hc)); omega
        have hle : F (F ⊥ y) y ⊓ w ≤ F ⊥ y :=
          (inf_le_inf_right _ ((F.mono hcm) y)).trans hc.le
        have hgc : g y = F m y ⊓ w := rfl
        exact hTbL y hhi hyw (by rw [← hgc, hc]; exact hc1) (by rw [← hgc, hc]; exact hcm)
      exact (eq_of_le_of_height_ge hn hmy (by omega)).symm
  have := key k le_rfl
  rw [Nat.sub_self, Function.iterate_zero, id, inf_eq_left.2 hrw] at this
  exact this

/-- **LineCert** (brief run 34's P3, §34.3z³³⁷). Candidate cut `w`, a line `m ≤ w` of `Z` whose restricted row reaches
`m` from `w`, Tb_w at the atoms of `Z` below `m`, Tb at the atom rows of `Z`, ZT, every row of `Z` lands, and no line of
`Z` lands at or below itself (W0N). Then `m` is a Cert1 row of `F`: its landing exits to a nonzero element below `m`. -/
theorem lineCert {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    (hTa : ∀ z, F ⊥ z = ⊥ → ∃ N, height H ((F z)^[N] (⊤ : α)) ≤ 2)
    (hTbZ : ∀ c, height H c = 1 → F ⊥ c = ⊥ → ∀ y, 2 < height H y → ¬ F c y ≤ c)
    (hNSL : ∀ z, F ⊥ z = ⊥ → height H z = 2 →
      ¬ ∃ j, (F z)^[j] (⊤ : α) = z ∧ ∀ i < j, 2 < height H ((F z)^[i] (⊤ : α)))
    {m w : α} {k i : ℕ} (hφw : F ⊥ ⊤ ≤ w) (hm2 : height H m = 2) (hmZ : F ⊥ m = ⊥) (hmw : m ≤ w)
    (hTbL : ∀ y, 2 < height H y → y ≤ w → height H (F m y ⊓ w) = 1 → ¬ F m y ⊓ w ≤ m)
    (hk : (restrictRow F m w)^[k] w = m)
    (hi : height H ((F m)^[i] (⊤ : α)) ≤ 2) (hmin : ∀ j < i, 2 < height H ((F m)^[j] (⊤ : α))) :
    F ⊥ ((F m)^[i] (⊤ : α)) ≠ ⊥ ∧ F ⊥ ((F m)^[i] (⊤ : α)) ≤ m := by
  set g := restrictRow F m w
  have hdec : ∀ t, F m ((F m)^[t] (⊤ : α)) ≤ (F m)^[t] (⊤ : α) := fun t => by
    have := iter_antitone_of_le (F m).monotone (le_top : F m ⊤ ≤ ⊤) (Nat.le_succ t)
    rwa [Function.iterate_succ_apply'] at this
  have hφle : ∀ y, F ⊥ y ≤ F m y ⊓ w := fun y =>
    le_inf ((F.mono bot_le) y) (((F ⊥).mono le_top).trans hφw)
  have inv : ∀ t ≤ i, m ≤ (F m)^[t] (⊤ : α) ⊓ w ∨
      ((F m)^[t] (⊤ : α) ⊓ w < m ∧ (F m)^[t] (⊤ : α) ⊓ w ≠ ⊥) := by
    intro t
    induction t with
    | zero => intro _; left; simpa using hmw
    | succ t ih =>
      intro ht
      set u := (F m)^[t] (⊤ : α) with hu
      have hhi : 2 < height H u := hmin t (by omega)
      have hstep : (F m)^[t + 1] (⊤ : α) = F m u := Function.iterate_succ_apply' _ _ _
      rw [hstep]
      have hrr : F m u ⊓ w ≤ u ⊓ w := inf_le_inf_right _ (hdec t)
      have hGr : g (u ⊓ w) ≤ F m u ⊓ w := inf_le_inf_right _ ((F m).mono inf_le_left)
      have hne : F m u ⊓ w ≠ ⊥ := by
        intro e
        have hφ : F ⊥ u = ⊥ := le_bot_iff.1 (e ▸ hφle u)
        have := hZT u hφ; omega
      rcases ih (by omega) with h | ⟨h1, _⟩
      · by_cases hrp : u ⊓ w = m
        · by_cases he : F m u ⊓ w = m
          · exact Or.inl he.symm.le
          · exact Or.inr ⟨lt_of_le_of_ne (hrp ▸ hrr) he, hne⟩
        · left
          by_contra hnp
          have hnp' : ¬ m ≤ g (u ⊓ w) := fun h' => hnp (h'.trans hGr)
          exact hrp (trap_restrictLine hn hZT hφw hm2 hTbL hk h inf_le_right (hGr.trans hrr) hnp')
      · exact Or.inr ⟨lt_of_le_of_lt hrr h1, hne⟩
  have hli := inv i le_rfl
  have hdi := hdec i
  suffices H' : ∀ l : α, (F m)^[i] (⊤ : α) = l → F ⊥ l ≠ ⊥ ∧ F ⊥ l ≤ m from H' _ rfl
  intro l hl
  rw [hl] at hi hli hdi
  rcases hli with h | ⟨hlt, hne⟩
  · exfalso
    have hml : m ≤ l := h.trans inf_le_left
    exact hNSL m hmZ hm2 ⟨i, hl.trans (eq_of_le_of_height_ge hn hml (by omega)).symm, hmin⟩
  · have h1 : height H (l ⊓ w) < height H m := height_strictMono hn hlt
    have h0 : height H (⊥ : α) < height H (l ⊓ w) := height_strictMono hn (bot_lt_iff_ne_bot.2 hne)
    rw [height_bot_eq_zero] at h0
    have hc1 : height H (l ⊓ w) = 1 := by omega
    have hφl : F ⊥ l ≤ l ⊓ w := le_inf (((F.mono bot_le) l).trans hdi) (((F ⊥).mono le_top).trans hφw)
    by_cases h0' : F ⊥ l = ⊥
    · exfalso
      have hcl : l ⊓ w ≤ l := inf_le_left
      by_cases hlc : l = l ⊓ w
      · have hlm : l ≤ m := hlc.le.trans hlt.le
        have hl1 : height H l = 1 := hlc ▸ hc1
        have hlt' : ¬ l = ⊤ := fun e => by
          rw [e, top_inf_eq] at hlt; exact absurd hmw hlt.not_ge
        exact land_atom_below hl hlm hlt' hmin (hTbZ l hl1 h0')
      · have h3 : height H (l ⊓ w) < height H l := height_strictMono hn (lt_of_le_of_ne hcl (Ne.symm hlc))
        have hl2 : height H l = 2 := by omega
        have hcm : l ⊓ w ≤ m := hlt.le
        have hcZ : F ⊥ (l ⊓ w) = ⊥ := le_bot_iff.1 (((F ⊥).mono hcm).trans hmZ.le)
        have hlφ : l ⊓ F ⊥ ⊤ ≤ l ⊓ w := inf_le_inf_left _ hφw
        obtain ⟨j, hj, hjmin⟩ :=
          line_selfLand' hn hZT hcm hl hl2 hc1 (hTbZ _ hc1 hcZ) hlφ hcl (hTa l h0')
        exact hNSL l h0' hl2 ⟨j, hj, hjmin⟩
    · exact ⟨h0', hφl.trans hlt.le⟩

/-- **P3 proved** (§34.3z³³⁷). In W0 with Tb only at the atom rows of `Z` and no self-landing line (W0N), a line of `Z`
below a candidate cut `w` whose restricted row lands on itself, at a cut with Tb_w at the atoms below it, yields a
μ-fixed atom of `F` (`lineCert` + `certAtom_of_cert1Row`). So ReduceΦ needs only Tb_w at atom rows: the self-landing
alternative of GoodTop on `[⊥, w]` is certified here. -/
theorem certAtom_of_restrictLine {H : ℕ} (hn : NoChain α (H + 1)) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    (ha : a F ⊥ = ⊥) (htop : 2 < height H (⊤ : α))
    (hTa : ∀ z, F ⊥ z = ⊥ → ∃ N, height H ((F z)^[N] (⊤ : α)) ≤ 2)
    (hTbZ : ∀ c, height H c = 1 → F ⊥ c = ⊥ → ∀ y, 2 < height H y → ¬ F c y ≤ c)
    (hNSL : ∀ z, F ⊥ z = ⊥ → height H z = 2 →
      ¬ ∃ j, (F z)^[j] (⊤ : α) = z ∧ ∀ i < j, 2 < height H ((F z)^[i] (⊤ : α)))
    {m w : α} {k : ℕ} (hφw : F ⊥ ⊤ ≤ w) (hm2 : height H m = 2) (hmZ : F ⊥ m = ⊥) (hmw : m ≤ w)
    (hTbL : ∀ y, 2 < height H y → y ≤ w → height H (F m y ⊓ w) = 1 → ¬ F m y ⊓ w ≤ m)
    (hk : (restrictRow F m w)^[k] w = m) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 ∧
      (∀ j < k, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[k] (⊤ : α)) = q := by
  classical
  have hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2 := fun z hz =>
    hk2 z (Rk_mono (F := F) (by norm_num) ((mem_one_iff ha).2 hz))
  have hex : ∃ N, height H ((F m)^[N] (⊤ : α)) ≤ 2 := hTa m hmZ
  have hi : height H ((F m)^[Nat.find hex] (⊤ : α)) ≤ 2 := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, 2 < height H ((F m)^[j] (⊤ : α)) := fun j hj => by
    have := Nat.find_min hex hj; omega
  obtain ⟨hne, hle⟩ := lineCert hn hZT hTa hTbZ hNSL hφw hm2 hmZ hmw hTbL hk hi hmin
  exact certAtom_of_cert1Row hn hk2 ha htop hmZ hi hmin hne hle

end Mordor.OrbitHeight
