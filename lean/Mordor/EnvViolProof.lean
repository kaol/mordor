import Mordor.LineDipLine

/-!
# EnvViolProof: every envN violator is μ-fixed, hence CertAtom (§34.3z³⁴³)

`trap_line` (§337) and `line_selfLand` only use a decreasing sequence `s` from `⊤` with `F q (s j) ≤ s (j + 1)` that
reaches the line `l`; `trap_seq`, `line_selfLand_seq` state them so.

For an envN violator `(c, y)` at a candidate cut `w` (`⨅_{r ∈ R} E_r(y) ⊓ w ≤ c`, `R` the lines of `Z` above `c`, or
`{c}`), shift each row `r ∈ R` so that its last index `J r` above `y` sits at `H`, and meet the shifted descents:
`s t = ⨅_{r ∈ R} u_{t + J r - H}(r)`. Then `s 0 = ⊤`, `s` decreases, `F c (s t) ≤ s (t + 1)`, `y ≤ s H` and
`s (H + 1) ≤ envN(c, y)`, so `s (H + 1 + t) ⊓ w ≤ c` for all `t`. At the first low `Q = s (H + 1 + k)`, ZT and Tb at `c`
make `Q` a line above `c` with `Q ⊓ φ(⊤) ≤ c` and `φ(Q) ≤ c`. By `line_selfLand_seq` every landing row above `c` lands at
`Q`: if `Q ∈ Z`, row `Q` lands on itself (NSL); otherwise `φ(Q) = c` and row `c` lands at `Q`, so `c` is μ-fixed.

* `envViol_fixed_gen`, `envViolFix_W0`: EnvViolFix holds in W0.
* `certAtom_all`: **CertAtom holds for every map** (via `certAtom_of_envViolFix2`, i.e. ReduceN, `certAtom_of_envCut`
  and the restriction induction `certAtom_of_reduceN_IH`).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- `trap_line` along any decreasing sequence `s` from `⊤` with `F q (s j) ≤ s (j + 1)`. -/
theorem trap_seq {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    {s : ℕ → α} {q l r : α} {m : ℕ} (hs0 : s 0 = ⊤) (hanti : ∀ j, s (j + 1) ≤ s j)
    (hsF : ∀ j, F q (s j) ≤ s (j + 1)) (hm : s m = l) (hl : height H l = 2)
    (hq : height H q = 1) (hTb : ∀ y, 2 < height H y → ¬ F q y ≤ q) (hlφ : l ⊓ F ⊥ ⊤ ≤ q)
    (hlr : l ≤ r) (hrr : F q r ≤ r) (hnl : ¬ l ≤ F q r) : r = l := by
  have hA : Antitone s := antitone_nat_of_succ_le hanti
  have hsp : ∀ j ≤ m, l ≤ s j := fun j hj => hm ▸ hA hj
  have key : ∀ t ≤ m, r ⊓ s (m - t) = l := by
    intro t
    induction t with
    | zero => intro _; rw [Nat.sub_zero, hm]; exact inf_eq_right.2 hlr
    | succ t ih =>
      intro ht
      have IH := ih (by omega)
      set j := m - (t + 1) with hj
      have hjs : m - t = j + 1 := by omega
      rw [hjs] at IH
      set y := r ⊓ s j with hy
      have hly : l ≤ y := le_inf hlr (hsp j (by omega))
      have h1 : F q y ≤ l := by
        rw [← IH]; exact le_inf (((F q).mono inf_le_left).trans hrr) (((F q).mono inf_le_right).trans (hsF j))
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
  rw [Nat.sub_self, hs0, inf_top_eq] at this
  exact this

/-- `line_selfLand` along such a sequence: every landing row `m ≥ q` lands first at `l`. -/
theorem line_selfLand_seq {H : ℕ} (hn : NoChain α (H + 1)) (hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2)
    {s : ℕ → α} {q l m : α} {k : ℕ} (hs0 : s 0 = ⊤) (hanti : ∀ j, s (j + 1) ≤ s j)
    (hsF : ∀ j, F q (s j) ≤ s (j + 1)) (hk : s k = l) (hl : height H l = 2)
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
          exact hrp (trap_seq hn hZT hs0 hanti hsF hk hl hq hTb hlφ h (hqr.trans hdesc) (fun h' => hnp (h'.trans hqr)))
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

/-- A landing row's descent stays above a high `y` only at indices below `H`. -/
theorem idx_lt_of_le_desc {H : ℕ} (hn : NoChain α (H + 1)) {x y : α} {j : ℕ} (hy : 2 < height H y)
    (hyj : y ≤ (F x)^[j] (⊤ : α)) (hland : ∃ N, height H ((F x)^[N] (⊤ : α)) ≤ 2) : j < H := by
  obtain ⟨i, hi, hmin⟩ := exists_first_low hland
  have hA : ∀ {a b : ℕ}, a ≤ b → (F x)^[b] (⊤ : α) ≤ (F x)^[a] (⊤ : α) := fun h =>
    iter_antitone_of_le (F x).monotone le_top h
  have hji : j < i := by
    by_contra hc; push_neg at hc
    have := (height_strictMono hn).monotone (hyj.trans (hA hc)); omega
  have hstep : ∀ k < i, (F x)^[k + 1] (⊤ : α) < (F x)^[k] (⊤ : α) := by
    intro k hk
    refine lt_of_le_of_ne (hA (Nat.le_succ k)) fun he => ?_
    have hfix : Function.IsFixedPt (F x) ((F x)^[k] (⊤ : α)) := by
      show F x ((F x)^[k] (⊤ : α)) = (F x)^[k] (⊤ : α)
      rw [← Function.iterate_succ_apply' (F x) k]; exact he
    have hik : (F x)^[i] (⊤ : α) = (F x)^[k] (⊤ : α) := by
      rw [show i = (i - k) + k by omega, Function.iterate_add_apply]; exact (hfix.iterate _).eq
    have := hmin k hk; rw [← hik] at this; omega
  have hh : ∀ k ≤ i, height H ((F x)^[k] (⊤ : α)) + k ≤ height H (⊤ : α) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have := height_strictMono hn (hstep k (by omega))
      have := ih (by omega); omega
  have h1 := hh i le_rfl
  have h2 := height_le (H := H) (⊤ : α)
  omega

/-- **A violator of a meet of envelopes is μ-fixed.** W0; `R` a nonempty set of rows of `Z` above the atom `c ∈ Z`;
`w ≥ φ(⊤)`; `y` high; `(⨅_{r ∈ R} E_r(y)) ⊓ w ≤ c`. Then row `c`'s landing exits to `c`. -/
theorem envViol_fixed_gen {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    (htop : 2 < height H (⊤ : α)) {R : Set α} {c w y : α} (hR : R.Nonempty) (hRc : ∀ r ∈ R, c ≤ r)
    (hRZ : ∀ r ∈ R, F ⊥ r = ⊥) (hc0 : F ⊥ c = ⊥) (hc1 : height H c = 1) (hφw : F ⊥ ⊤ ≤ w)
    (hy : 2 < height H y) (hviol : (⨅ r ∈ R, envE F H r y) ⊓ w ≤ c) :
    ∃ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 ∧ (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) ∧
      F ⊥ ((F c)^[k] (⊤ : α)) = c := by
  classical
  obtain ⟨hZT, -, hland, hTbZ, hNSL⟩ := w0_facts hn ha hk2 htop
  have uA : ∀ (r : α) {i j : ℕ}, i ≤ j → (F r)^[j] (⊤ : α) ≤ (F r)^[i] (⊤ : α) := fun r _ _ h =>
    iter_antitone_of_le (F r).monotone le_top h
  let J : α → ℕ := fun r => Nat.findGreatest (fun j => y ≤ (F r)^[j] (⊤ : α)) H
  have hJH : ∀ r, J r ≤ H := fun r => Nat.findGreatest_le H
  have hJy : ∀ r, y ≤ (F r)^[J r] (⊤ : α) := fun r =>
    Nat.findGreatest_spec (P := fun j => y ≤ (F r)^[j] (⊤ : α)) (Nat.zero_le H) (by simp)
  have hJmax : ∀ r ∈ R, ∀ j, y ≤ (F r)^[j] (⊤ : α) → j ≤ J r := fun r hr j hj =>
    Nat.le_findGreatest (idx_lt_of_le_desc hn hy hj (hland r (hRZ r hr))).le hj
  let s : ℕ → α := fun t => ⨅ r ∈ R, (F r)^[t + J r - H] (⊤ : α)
  have hs0 : s 0 = ⊤ := by
    refine le_antisymm le_top (le_iInf₂ fun r _ => ?_)
    rw [show 0 + J r - H = 0 by have := hJH r; omega]; simp
  have hanti : ∀ t, s (t + 1) ≤ s t := fun t => iInf₂_mono fun r _ => uA r (by omega)
  have hA : Antitone s := antitone_nat_of_succ_le hanti
  have hrow : ∀ t z, z ≤ s t → ∀ r ∈ R, F r z ≤ (F r)^[t + 1 + J r - H] (⊤ : α) := by
    intro t z hz r hr
    have h1 : F r z ≤ F r ((F r)^[t + J r - H] (⊤ : α)) := (F r).mono (hz.trans (iInf₂_le r hr))
    rw [← Function.iterate_succ_apply' (F r)] at h1
    exact h1.trans (uA r (by omega))
  have hsF : ∀ t, F c (s t) ≤ s (t + 1) := fun t =>
    le_iInf₂ fun r hr => ((F.mono (hRc r hr)) _).trans (hrow t _ le_rfl r hr)
  have hφs : ∀ t z, z ≤ s t → F ⊥ z ≤ s (t + 1) := fun t z hz =>
    le_iInf₂ fun r hr => ((F.mono bot_le) z).trans (hrow t z hz r hr)
  have hsH : y ≤ s H := le_iInf₂ fun r _ => by rw [show H + J r - H = J r by omega]; exact hJy r
  have hsH1 : s (H + 1) ≤ ⨅ r ∈ R, envE F H r y := by
    refine iInf₂_mono fun r hr => ?_
    unfold envE; rw [if_pos hy]
    refine le_sInf ?_
    rintro _ ⟨j, hj, rfl⟩
    rw [show H + 1 + J r - H = J r + 1 by omega]
    exact uA r (by have := hJmax r hr j hj; omega)
  have hfar : ∀ t, s (H + 1 + t) ⊓ w ≤ c := fun t =>
    (inf_le_inf_right w ((hA (Nat.le_add_right (H + 1) t)).trans hsH1)).trans hviol
  obtain ⟨r0, hr0⟩ := hR
  obtain ⟨N, hN⟩ := hland r0 (hRZ r0 hr0)
  have hex : ∃ k, height H (s (H + 1 + k)) ≤ 2 := by
    refine ⟨N, ?_⟩
    have : s (H + 1 + N) ≤ (F r0)^[N] (⊤ : α) := (iInf₂_le r0 hr0).trans (uA r0 (by omega))
    have := (height_strictMono hn).monotone this; omega
  set k := Nat.find hex with hkdef
  have hQlow : height H (s (H + 1 + k)) ≤ 2 := Nat.find_spec hex
  have hzhi : 2 < height H (s (H + k)) := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, Nat.add_zero]; have := (height_strictMono hn).monotone hsH; omega
    · have := Nat.find_min hex (show k - 1 < k by omega)
      rw [show H + 1 + (k - 1) = H + k by omega] at this; omega
  set z := s (H + k) with hzdef
  set Q := s (H + 1 + k) with hQdef
  have hidx : H + k + 1 = H + 1 + k := by omega
  have hφzQ : F ⊥ z ≤ Q := by have := hφs (H + k) z le_rfl; rwa [hidx] at this
  have hφzc : F ⊥ z ≤ c := (le_inf hφzQ (((F ⊥).mono le_top).trans hφw)).trans (hfar k)
  have hφz0 : F ⊥ z ≠ ⊥ := fun e => by have := hZT z e; omega
  have hφz : F ⊥ z = c := eq_atom_of_le hn hφzc hφz0 hc1
  have hcz : c ≤ F c z := hφz ▸ (F.mono bot_le) z
  have hczQ : F c z ≤ Q := by have := hsF (H + k); rwa [hidx] at this
  have hlt : c < F c z := lt_of_le_of_ne hcz fun e => hTbZ c hc0 z hzhi (e ▸ le_rfl)
  have hQ2 : height H Q = 2 := by
    have := height_strictMono hn (lt_of_lt_of_le hlt hczQ); omega
  have hcQ : c ≤ Q := hcz.trans hczQ
  have hQφ : Q ⊓ F ⊥ ⊤ ≤ c := (inf_le_inf_left Q hφw).trans (hfar k)
  have hφQ : F ⊥ Q ≤ c := by
    have h1 : F ⊥ Q ≤ s (H + 1 + k + 1) := hφs _ Q le_rfl
    rw [show H + 1 + k + 1 = H + 1 + (k + 1) by omega] at h1
    exact (le_inf h1 (((F ⊥).mono le_top).trans hφw)).trans (hfar (k + 1))
  by_cases hQ0 : F ⊥ Q = ⊥
  · exfalso
    exact hNSL Q hQ0 hQ2 (line_selfLand_seq hn hZT hs0 hanti hsF rfl hQ2 hc1 (hTbZ c hc0) hQφ hcQ (hland Q hQ0))
  · obtain ⟨j, hj, hmin⟩ :=
      line_selfLand_seq hn hZT hs0 hanti hsF rfl hQ2 hc1 (hTbZ c hc0) hQφ le_rfl (hland c hc0)
    exact ⟨j, by rw [hj]; omega, hmin, by rw [hj]; exact eq_atom_of_le hn hφQ hQ0 hc1⟩

/-- **EnvViolFix holds in W0.** -/
theorem envViolFix_W0 {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    (htop : 2 < height H (⊤ : α)) : EnvViolFix F H := by
  intro w c y hwt hwh hφw hc0 hc1 hcw hy hyw hviol
  have hcb : c ≠ ⊥ := fun e => by rw [e, height_bot_eq_zero] at hc1; omega
  unfold envNv at hviol
  rw [if_pos ⟨hc0, by omega⟩, if_neg hcb] at hviol
  split_ifs at hviol with hne
  · exact envViol_fixed_gen hn ha hk2 htop hne (fun r hr => hr.2.2) (fun r hr => hr.1) hc0 hc1 hφw hy hviol
  · exact envViol_fixed_gen hn ha hk2 htop (R := {c}) ⟨c, rfl⟩ (fun r hr => hr ▸ le_rfl) (fun r hr => hr ▸ hc0)
      hc0 hc1 hφw hy (by simpa using hviol)

/-- **CertAtom holds for every map.** -/
theorem certAtom_all {H : ℕ} :
    ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ G : β →o β →o β, CertAtom G H :=
  certAtom_of_envViolFix2 fun _ _ hnb _ ha hk2 htop w c y hwt hwh hφw hc0 hc1 hcw hy hyw hviol _ _ =>
    envViolFix_W0 hnb ha hk2 htop w c y hwt hwh hφw hc0 hc1 hcw hy hyw hviol

/-- **Cert1 from CertAtom**: the μ-fixed atom's own landing is a height-2 certificate. -/
theorem cert1_of_certAtom {H : ℕ} (hn : NoChain α (H + 1)) (hC : CertAtom F H) : Cert1 F H := by
  intro ha hk2 htop hnt
  obtain ⟨q, hqR, hq1, i, hi, hmin, hφ⟩ := hC ha hk2 htop hnt
  have hq0 : F ⊥ q = ⊥ := (mem_one_iff ha).1 hqR
  refine ⟨q, q, i, hq0, le_rfl, hq1, ?_, hφ.ge⟩
  set p := (F q)^[i] (⊤ : α) with hp
  have hqp : q ≤ p := by
    have h1 : F ⊥ p ≤ F q p := (F.mono bot_le) p
    have h2 : F q p ≤ p := by
      have := iter_antitone_of_le (F q).monotone (le_top : F q ⊤ ≤ ⊤) (Nat.le_succ i)
      rwa [Function.iterate_succ_apply'] at this
    exact hφ ▸ h1.trans h2
  have hpq : p ≠ q := fun e => by
    have hqb : q ≠ ⊥ := fun e' => by rw [e', height_bot_eq_zero] at hq1; omega
    exact hqb (by rw [← hφ, e, hq0])
  have := height_strictMono hn (lt_of_le_of_ne hqp (Ne.symm hpq)); omega

/-- **GoodAtom1 holds for every map.** -/
theorem goodAtom1_all {H : ℕ} (β : Type u) [CompleteLattice β] (hn : NoChain β (H + 1)) (G : β →o β →o β) :
    GoodAtom1 G H :=
  goodAtom1_of_cert1 hn (cert1_of_certAtom hn (certAtom_all β hn G))

/-- **BackGood1 at k = 1 holds for every map** (`backGood1_one_of_goodAtom1`). -/
theorem backGood1_one_all {H : ℕ} (β : Type u) [CompleteLattice β] (hn : NoChain β (H + 1)) (G : β →o β →o β)
    (hall : ∀ z ∈ Rk G 2, height H z ≤ 2) (htop : (⊤ : β) ∉ Rk G 2) :
    ∃ g ∈ Rk G 1, 1 ≤ height H g ∧ g ≠ ⊤ ∧ IsGood G g :=
  backGood1_one_of_goodAtom1 hn (goodAtom1_all β hn G) hall htop

end Mordor.OrbitHeight
