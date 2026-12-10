import Mordor.DiagBackGood

/-!
# PhiBase (brief run 38): the virtual base row of an on-time element at level `k`

For `q` of height `k`, `Φ_q(y) = ⨆_{r ⋖ q} F(r, y)` is the join of the rows of the lower covers of `q`. No row is
named: the base is the whole set of lower covers. At level 1 every atom `c` has the single lower cover `⊥`, so
`Φ_c = φ = F(⊥, ·)` and the lemmas below are the level-1 ones (`trap_seq`, `line_selfLand_seq`,
`envViol_fixed_gen` of EnvViolProof.lean) with `φ` replaced by `Φ_q` and heights `1, 2` replaced by `k, k + 1`.

* `phiK_trap` (ΦTrap): `R_{k+1}` tight, `q ∈ R_k`, `h(z) ≥ k + 2`, `Φ_q(z) ≤ q` ⟹ `Φ_q(z) = q`.
* `trap_seqK`, `line_selfLand_seqK`: the sequence trap at level `k`.
* `good_of_superDesc` (SDCell): a cell `q ≤ F(q, p)` at an element `p` of height `k + 1` of ANY super-descent of row
  `q` (a decreasing sequence from `⊤` with `F(q, s_j) ≤ s_{j+1}`) makes `q` good.
* `PhiCert`, `good_of_phiCert`, `cutMaps_all_of_phiCert`: the row-free certificate and its payoff.
* `envViol_goodK`: the level-`k` violator lemma for an on-time `q` whose lower covers all lie in `R_{k-1}`.
* Ladder audit: `certK_up` (with an exiting landing every row of `R_{k-1}` between the certificate row and `q`
  certifies), `good_of_rise_pred`, `phiFix_of_cellExit` (full base + exiting cell ⟹ Φ-fixed: the bridge from
  CertAtomK-type cells to PhiCert), `cellK_of_good` / `isGood_iff_cellK` (OwnCellK: an on-time element of `R_k`
  is good iff `q ≤ F(q, λ_k q)`, so ResGood ⟺ CellK and the row of CertAtomK is unused by its payoff).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- The virtual base row of `q`: the join of the rows of the lower covers of `q`. -/
noncomputable def phiK (F : α →o α →o α) (q y : α) : α := ⨆ r ∈ {r : α | r ⋖ q}, F r y

theorem phiK_le_row (q y : α) : phiK F q y ≤ F q y :=
  iSup₂_le fun r hr => (F.mono (show r ≤ q from (hr : r ⋖ q).le)) y

theorem le_phiK {q r : α} (hr : r ⋖ q) (y : α) : F r y ≤ phiK F q y :=
  le_iSup₂ (f := fun r (_ : r ∈ {r : α | r ⋖ q}) => F r y) r hr

theorem phiK_mono (q : α) : Monotone (phiK F q) := fun _ _ h =>
  iSup₂_mono fun r _ => (F r).mono h

/-- In finite height, every element strictly below `q` lies below a lower cover of `q`. -/
theorem exists_covBy_of_lt {H : ℕ} (hn : NoChain α (H + 1)) :
    ∀ n : ℕ, ∀ x q : α, H - height H x ≤ n → x < q → ∃ r, x ≤ r ∧ r ⋖ q := by
  intro n
  induction n with
  | zero =>
    intro x q hx hxq
    have h1 := height_strictMono hn hxq
    have h2 := height_le (H := H) q
    omega
  | succ n ih =>
    intro x q hx hxq
    by_cases hc : x ⋖ q
    · exact ⟨x, le_rfl, hc⟩
    · obtain ⟨z, hxz, hzq⟩ := (not_covBy_iff hxq).1 hc
      have h1 := height_strictMono hn hxz
      have h2 := height_le (H := H) z
      obtain ⟨r, hzr, hr⟩ := ih z q (by omega) hzq
      exact ⟨r, hxz.le.trans hzr, hr⟩

theorem exists_covBy_of_lt' {H : ℕ} (hn : NoChain α (H + 1)) {x q : α} (hxq : x < q) : ∃ r, x ≤ r ∧ r ⋖ q :=
  exists_covBy_of_lt hn _ x q le_rfl hxq

/-- **TK**: with `R_{k+1}` tight, a row of `R_k` has no lower cell at a column of height `≥ k + 2`. -/
theorem tbK {H k : ℕ} (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) {x y : α} (hx : x ∈ Rk F k)
    (hy : k + 1 < height H y) : ¬ F x y ≤ x := fun h => by
  have := hk1 y (mem_succ_of_cell (k := k) hx le_rfl (Or.inl h)); omega

/-- **TaK**: with `R_{k+1}` tight, every row of `R_k` lands (its descent from `⊤` reaches height `≤ k + 1`). -/
theorem landK {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) {x : α}
    (hx : x ∈ Rk F k) : ∃ N, height H ((F x)^[N] (⊤ : α)) ≤ k + 1 := by
  obtain ⟨N, hN⟩ := rowDesc_reaches_a hn (F := F) x
  exact ⟨N, by rw [hN]; exact hk1 _ (mem_succ_of_a hx le_rfl)⟩

/-- **ΦTrap.** With `R_{k+1}` tight, `q ∈ R_k` and `h(z) ≥ k + 2`: `Φ_q(z) ≤ q` forces `Φ_q(z) = q`. -/
theorem phiK_trap {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {q z : α} (hqR : q ∈ Rk F k) (hz : k + 1 < height H z) (hle : phiK F q z ≤ q) : phiK F q z = q := by
  by_contra hne
  obtain ⟨r, hr, hcov⟩ := exists_covBy_of_lt' hn (lt_of_le_of_ne hle hne)
  exact tbK hk1 (Rk_down k hcov.le hqR) hz ((le_phiK hcov z).trans hr)

/-- **The sequence trap at level `k`** (`trap_seq` with `φ ↦ Φ_q`, heights `1, 2 ↦ k, k + 1`). -/
theorem trap_seqK {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {s : ℕ → α} {q l r : α} {m : ℕ} (hqR : q ∈ Rk F k) (hs0 : s 0 = ⊤) (hanti : ∀ j, s (j + 1) ≤ s j)
    (hsF : ∀ j, F q (s j) ≤ s (j + 1)) (hm : s m = l) (hl : height H l = k + 1)
    (hq : height H q = k) (hlφ : l ⊓ phiK F q ⊤ ≤ q)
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
      have hlow : ¬ k + 1 < height H y := by
        intro hhi
        have hΦ : phiK F q y ≤ q :=
          (le_inf ((phiK_le_row q y).trans h1) (phiK_mono q le_top)).trans hlφ
        have hΦq := phiK_trap hn hk1 hqR hhi hΦ
        have hqF : q ≤ F q y := hΦq.symm.le.trans (phiK_le_row q y)
        have h2 := height_strictMono hn hlt
        have hFq : q = F q y := eq_of_le_of_height_ge hn hqF (by omega)
        exact tbK hk1 hqR hhi (le_of_eq hFq.symm)
      exact (eq_of_le_of_height_ge hn hly (by omega)).symm
  have := key m le_rfl
  rw [Nat.sub_self, hs0, inf_top_eq] at this
  exact this

/-- **`line_selfLand` at level `k`**: every landing row `x ≥ q` lands first at `l`. -/
theorem line_selfLand_seqK {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {s : ℕ → α} {q l x : α} {m : ℕ} (hqR : q ∈ Rk F k) (hs0 : s 0 = ⊤) (hanti : ∀ j, s (j + 1) ≤ s j)
    (hsF : ∀ j, F q (s j) ≤ s (j + 1)) (hm : s m = l) (hl : height H l = k + 1)
    (hq : height H q = k) (hlφ : l ⊓ phiK F q ⊤ ≤ q) (hqx : q ≤ x)
    (hland : ∃ N, height H ((F x)^[N] (⊤ : α)) ≤ k + 1) :
    ∃ j, (F x)^[j] (⊤ : α) = l ∧ ∀ i < j, k + 1 < height H ((F x)^[i] (⊤ : α)) := by
  classical
  have claim : ∀ i, l ≤ (F x)^[i] (⊤ : α) ∨ ∃ j ≤ i, (F x)^[j] (⊤ : α) = l := by
    intro i
    induction i with
    | zero => exact Or.inl le_top
    | succ i ih =>
      rcases ih with h | ⟨j, hj, hjp⟩
      · by_cases hrp : (F x)^[i] (⊤ : α) = l
        · exact Or.inr ⟨i, by omega, hrp⟩
        · left
          rw [Function.iterate_succ_apply']
          by_contra hnp
          set r := (F x)^[i] (⊤ : α)
          have hdesc : F x r ≤ r := by
            have := iter_antitone_of_le (F x).monotone (le_top : F x ⊤ ≤ ⊤) (Nat.le_succ i)
            rwa [Function.iterate_succ_apply'] at this
          have hqr : F q r ≤ F x r := (F.mono hqx) r
          exact hrp (trap_seqK hn hk1 hqR hs0 hanti hsF hm hl hq hlφ h (hqr.trans hdesc)
            (fun h' => hnp (h'.trans hqr)))
      · exact Or.inr ⟨j, by omega, hjp⟩
  have hex : ∃ j, (F x)^[j] (⊤ : α) = l := by
    obtain ⟨N, hN⟩ := hland
    rcases claim N with h | ⟨j, -, hj⟩
    · exact ⟨N, (eq_of_le_of_height_ge hn h (by omega)).symm⟩
    · exact ⟨j, hj⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
  have hne : (F x)^[j] (⊤ : α) ≠ l := Nat.find_min hex hj
  rcases claim j with h | ⟨j', hj', hj'p⟩
  · have := height_strictMono hn (lt_of_le_of_ne h (Ne.symm hne)); omega
  · exact absurd hj'p (Nat.find_min hex (by omega))

/-- **SDCell.** A super-descent of row `q` (`s 0 = ⊤`, decreasing, `F q (s j) ≤ s (j + 1)`) through `p` of height
`k + 1` with `q ≤ F q p` makes `q` good (`DL` holds along any super-descent; `base_good_of_DL`). -/
theorem good_of_superDesc {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {s : ℕ → α} {q : α} {m : ℕ} (hqR : q ∈ Rk F k) (hq : height H q = k) (hs0 : s 0 = ⊤)
    (hanti : ∀ j, s (j + 1) ≤ s j) (hsF : ∀ j, F q (s j) ≤ s (j + 1)) (hp : height H (s m) = k + 1)
    (hcell : q ≤ F q (s m)) : IsGood F q := by
  have hA : Antitone s := antitone_nat_of_succ_le hanti
  have hdl : DL F q (s m) := by
    intro y hy
    have key : ∀ i ≤ m, y ≤ s i := by
      intro i
      induction i with
      | zero => intro _; rw [hs0]; exact le_top
      | succ i ih =>
        intro hi
        have h1 : s m ⊔ y ≤ s i := sup_le (hA (by omega)) (ih (by omega))
        exact hy.trans (((F q).mono h1).trans (hsF i))
    exact key m le_rfl
  exact base_good_of_DL hn hk1 hqR hq hp hcell hdl

/-- **A Φ-fixed landing certifies.** `Φ_q(p) = q` at an element `p` of height `≤ k + 1` on row `q`'s descent. -/
theorem isGood_of_phiFix {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {q : α} (hqR : q ∈ Rk F k) (hq : height H q = k) {i : ℕ} (hle : height H ((F q)^[i] (⊤ : α)) ≤ k + 1)
    (hfix : phiK F q ((F q)^[i] (⊤ : α)) = q) : IsGood F q :=
  isGood_of_landCell hn hk1 hqR hq hle (hfix.symm.le.trans (phiK_le_row q _))

/-- **PhiCert(k)** (conjecture, row-free): in the level-`k` world some `q ∈ R_k` of height `k` rises (`q < a q`) or is
**Φ-fixed**: `Φ_q(λ_k q) = q`, where `λ_k q` is the first element of height `≤ k + 1` on row `q`'s descent from `⊤`. -/
def PhiCert (F : α →o α →o α) (H k : ℕ) : Prop :=
  (⊤ : α) ∉ Rk F (k + 1) → (∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) → ¬ (∀ z ∈ Rk F k, height H z ≤ k) →
    ∃ q ∈ Rk F k, height H q = k ∧ (q < a F q ∨ ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ k + 1 ∧
      (∀ j < i, k + 1 < height H ((F q)^[j] (⊤ : α))) ∧ phiK F q ((F q)^[i] (⊤ : α)) = q)

theorem good_of_phiCert {H k : ℕ} (hn : NoChain α (H + 1)) (hC : PhiCert F H k)
    (htop : (⊤ : α) ∉ Rk F (k + 1)) (hall : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    (hnt : ¬ (∀ z ∈ Rk F k, height H z ≤ k)) :
    ∃ g ∈ Rk F k, k ≤ height H g ∧ g ≠ ⊤ ∧ IsGood F g := by
  obtain ⟨q, hqR, hq, hc⟩ := hC htop hall hnt
  refine ⟨q, hqR, hq.ge, fun e => htop (Rk_mono (Nat.le_succ k) (e ▸ hqR)), ?_⟩
  rcases hc with hr | ⟨i, hle, -, hfix⟩
  · exact Or.inl hr.le
  · exact isGood_of_phiFix hn hall hqR hq hle hfix

/-- **Cut for every map from PhiCert on the diagonal-free residue.** -/
theorem cutMaps_all_of_phiCert {H : ℕ}
    (hC : ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ (G : β →o β →o β) (k : ℕ),
      2 ≤ k → DiagFree G H k → PhiCert G H k)
    (β : Type u) [CompleteLattice β] [WellFoundedLT β] (hn : NoChain β (H + 1)) (G : β →o β →o β) :
    CutMaps G :=
  cutMaps_all_of_diagFree (fun β _ hn G k hk hf hnt htop hall =>
    good_of_phiCert hn (hC β hn G k hk hf) htop hall hnt) β hn G

/-- A landing row's descent stays above `y` with `h(y) > t` only at indices below `H` (any threshold `t`). -/
theorem idx_lt_of_le_descK {H t : ℕ} (hn : NoChain α (H + 1)) {x y : α} {j : ℕ} (hy : t < height H y)
    (hyj : y ≤ (F x)^[j] (⊤ : α)) (hland : ∃ N, height H ((F x)^[N] (⊤ : α)) ≤ t) : j < H := by
  classical
  set i := Nat.find hland with hidef
  have hi : height H ((F x)^[i] (⊤ : α)) ≤ t := Nat.find_spec hland
  have hmin : ∀ k < i, t < height H ((F x)^[k] (⊤ : α)) := fun k hk => by
    have := Nat.find_min hland hk; omega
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

/-- **The level-`k` violator lemma (full base).** `R_{k+1}` tight; `q ∈ R_k` of height `k` whose lower covers all lie
in `R_{k-1}`; `R` a nonempty set of rows of `R_k` above `q`; `w ≥ Φ_q(⊤)`; `h(y) ≥ k + 2`; and the violation
`(⨅_{x ∈ R} E_x(y)) ⊓ w ≤ q` (`E_x(y)` the first descent element of row `x` after its last one above `y`).
Then `q` is good (its landing is Φ-fixed). The meet of the shifted descents of ALL rows in `R` is the super-descent;
no row is chosen. -/
theorem envViol_goodK {H k : ℕ} (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {R : Set α} {q w y : α} (hR : R.Nonempty) (hRq : ∀ x ∈ R, q ≤ x) (hRk : ∀ x ∈ R, x ∈ Rk F k)
    (hqR : q ∈ Rk F k) (hq : height H q = k) (hfull : ∀ r, r ⋖ q → r ∈ Rk F (k - 1))
    (hΦw : phiK F q ⊤ ≤ w) (hy : k + 1 < height H y)
    (hviol : (⨅ x ∈ R, sInf (succSet F x y)) ⊓ w ≤ q) : IsGood F q := by
  classical
  have hland : ∀ x ∈ R, ∃ N, height H ((F x)^[N] (⊤ : α)) ≤ k + 1 := fun x hx => landK hn hk1 (hRk x hx)
  have uA : ∀ (r : α) {i j : ℕ}, i ≤ j → (F r)^[j] (⊤ : α) ≤ (F r)^[i] (⊤ : α) := fun r _ _ h =>
    iter_antitone_of_le (F r).monotone le_top h
  let J : α → ℕ := fun r => Nat.findGreatest (fun j => y ≤ (F r)^[j] (⊤ : α)) H
  have hJH : ∀ r, J r ≤ H := fun r => Nat.findGreatest_le H
  have hJy : ∀ r, y ≤ (F r)^[J r] (⊤ : α) := fun r =>
    Nat.findGreatest_spec (P := fun j => y ≤ (F r)^[j] (⊤ : α)) (Nat.zero_le H) (by simp)
  have hJmax : ∀ r ∈ R, ∀ j, y ≤ (F r)^[j] (⊤ : α) → j ≤ J r := fun r hr j hj =>
    Nat.le_findGreatest (idx_lt_of_le_descK hn hy hj (hland r hr)).le hj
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
  have hqs : ∀ t z, z ≤ s t → F q z ≤ s (t + 1) := fun t z hz =>
    le_iInf₂ fun r hr => ((F.mono (hRq r hr)) z).trans (hrow t z hz r hr)
  have hsF : ∀ t, F q (s t) ≤ s (t + 1) := fun t => hqs t _ le_rfl
  have hsH : y ≤ s H := le_iInf₂ fun r _ => by rw [show H + J r - H = J r by omega]; exact hJy r
  have hsH1 : s (H + 1) ≤ ⨅ r ∈ R, sInf (succSet F r y) := by
    refine iInf₂_mono fun r hr => ?_
    refine le_sInf ?_
    rintro _ ⟨j, hj, rfl⟩
    rw [show H + 1 + J r - H = J r + 1 by omega]
    exact uA r (by have := hJmax r hr j hj; omega)
  have hfar : ∀ t, s (H + 1 + t) ⊓ w ≤ q := fun t =>
    (inf_le_inf_right w ((hA (Nat.le_add_right (H + 1) t)).trans hsH1)).trans hviol
  obtain ⟨r0, hr0⟩ := hR
  obtain ⟨N, hN⟩ := hland r0 hr0
  have hex : ∃ m, height H (s (H + 1 + m)) ≤ k + 1 := by
    refine ⟨N, ?_⟩
    have : s (H + 1 + N) ≤ (F r0)^[N] (⊤ : α) := (iInf₂_le r0 hr0).trans (uA r0 (by omega))
    have := (height_strictMono hn).monotone this; omega
  set m := Nat.find hex with hmdef
  have hQlow : height H (s (H + 1 + m)) ≤ k + 1 := Nat.find_spec hex
  have hzhi : k + 1 < height H (s (H + m)) := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · have e : H + m = H := by omega
      rw [e]; have := (height_strictMono hn).monotone hsH; omega
    · have := Nat.find_min hex (show m - 1 < m by omega)
      rw [show H + 1 + (m - 1) = H + m by omega] at this; omega
  set z := s (H + m) with hzdef
  set Q := s (H + 1 + m) with hQdef
  have hidx : H + m + 1 = H + 1 + m := by omega
  have hqzQ : F q z ≤ Q := by have := hqs (H + m) z le_rfl; rwa [hidx] at this
  have hΦz : phiK F q z ≤ q :=
    (le_inf ((phiK_le_row q z).trans hqzQ) ((phiK_mono q le_top).trans hΦw)).trans (hfar m)
  have hΦq := phiK_trap hn hk1 hqR hzhi hΦz
  have hqz : q ≤ F q z := hΦq.symm.le.trans (phiK_le_row q z)
  have hlt : q < F q z := lt_of_le_of_ne hqz (fun e => tbK hk1 hqR hzhi (le_of_eq e.symm))
  have hQ : height H Q = k + 1 := by
    have := height_strictMono hn (lt_of_lt_of_le hlt hqzQ); omega
  have hqQ : q ≤ Q := hlt.le.trans hqzQ
  have hQφ : Q ⊓ phiK F q ⊤ ≤ q := (inf_le_inf_left Q hΦw).trans (hfar m)
  have hΦQ : phiK F q Q ≤ q := by
    have h1 : phiK F q Q ≤ s (H + 1 + m + 1) := (phiK_le_row q Q).trans (hqs _ Q le_rfl)
    rw [show H + 1 + m + 1 = H + 1 + (m + 1) by omega] at h1
    exact (le_inf h1 ((phiK_mono q le_top).trans hΦw)).trans (hfar (m + 1))
  by_cases hfix : phiK F q Q = q
  · obtain ⟨j, hj, -⟩ :=
      line_selfLand_seqK hn hk1 hqR hs0 hanti hsF hQdef.symm hQ hq hQφ le_rfl (landK hn hk1 hqR)
    exact isGood_of_phiFix hn hk1 hqR hq (by rw [hj]; omega) (by rw [hj]; exact hfix)
  · exfalso
    obtain ⟨r, hr, hcov⟩ := exists_covBy_of_lt' hn (lt_of_le_of_ne hΦQ hfix)
    have hrR : r ∈ Rk F (k - 1) := hfull r hcov
    have hcell : F r Q ≤ r := (le_phiK hcov Q).trans hr
    have hQR : Q ∈ Rk F k := by
      have := mem_succ_of_cell (k := k - 1) hrR le_rfl (Or.inl hcell)
      rwa [Nat.sub_add_cancel hk] at this
    obtain ⟨j, hj, -⟩ :=
      line_selfLand_seqK hn hk1 hqR hs0 hanti hsF hQdef.symm hQ hq hQφ hqQ (landK hn hk1 hQR)
    have hQt : Q ≠ ⊤ := fun e => by
      have := (height_strictMono hn).monotone (le_top : z ≤ ⊤)
      rw [e] at hQ; omega
    exact not_good_of_ahead hn hk1 hQR (by omega) hQt (Or.inr ⟨j, hj⟩)

/-! ### Ladder audit of CertAtomK / CKmox -/

/-- **Maximality is free once the landing exits.** If `λ = (F q)^[i] ⊤` (height `≤ k + 1`) lies outside `R_k`, a
certificate `F r λ = q` passes to every `r' ∈ R_{k-1}` with `r ≤ r' ≤ q`. So CKox ⟹ CKmox (r on time, landing
exits ⟹ some maximal row of `R_{k-1} ∩ ↓q` certifies), and CKx ⟹ CKmx. -/
theorem certK_up {H k : ℕ} (hn : NoChain α (H + 1)) (hk : 1 ≤ k) {q r r' : α} {i : ℕ}
    (hq : height H q = k) (hle : height H ((F q)^[i] (⊤ : α)) ≤ k + 1) (hex : (F q)^[i] (⊤ : α) ∉ Rk F k)
    (hr'R : r' ∈ Rk F (k - 1)) (hrr' : r ≤ r') (hr'q : r' ≤ q) (hF : F r ((F q)^[i] (⊤ : α)) = q) :
    F r' ((F q)^[i] (⊤ : α)) = q := by
  set l := (F q)^[i] (⊤ : α) with hl
  have h1 : q ≤ F r' l := hF ▸ (F.mono hrr') l
  have h2 : F r' l ≤ l := by
    have := rowIter_succ_le (F := F) (x := q) (s := ⊤) le_top i
    rw [Function.iterate_succ_apply'] at this
    exact ((F.mono hr'q) l).trans this
  by_contra hne
  have hlt : q < F r' l := lt_of_le_of_ne h1 (Ne.symm hne)
  have h3 := height_strictMono hn hlt
  have heq : F r' l = l := eq_of_le_of_height_ge hn h2 (by omega)
  apply hex
  have := mem_succ_of_a (k := k - 1) hr'R (le_a heq.symm.le)
  rwa [Nat.sub_add_cancel hk] at this

/-- **A rise one stage down settles the level.** `x ∈ R_{k-1}`, `x ≤ a x`, `h(a x) ≥ k`, `⊤ ∉ R_{k+1}`: then `a x` is a
good element of `R_k` of height `≥ k` (it is diagonal). In the residue's contradiction world no row of `R_{k-1}`
rises to height `≥ k` (extends `not_rise_of_diagFree` to `i = k - 1`). -/
theorem good_of_rise_pred {H k : ℕ} (hk : 1 ≤ k) {x : α} (hx : x ∈ Rk F (k - 1)) (hxa : x ≤ a F x)
    (hh : k ≤ height H (a F x)) (htop : (⊤ : α) ∉ Rk F (k + 1)) :
    ∃ g ∈ Rk F k, k ≤ height H g ∧ g ≠ ⊤ ∧ IsGood F g := by
  have haR : a F x ∈ Rk F k := by
    have := mem_succ_of_a (k := k - 1) hx le_rfl
    rwa [Nat.sub_add_cancel hk] at this
  exact ⟨a F x, haR, hh, fun e => htop (Rk_mono (Nat.le_succ k) (e ▸ haR)), Or.inl (le_a (le_diag_of_a hxa))⟩

/-- **CellExit ⟹ Φ-fixed (full base).** If every lower cover of `q` lies in `R_{k-1}`, `F(q, l) = q` and `l ∉ R_k`,
then `Φ_q(l) = q`. (A lower cover `r` with `Φ_q(l) ≤ r` would have the lower cell `F(r, l) ≤ r`, putting `l` in `R_k`.)
So for a full-base on-time `q`, a cell `F(q, λ_k q) = q` with exiting landing is a PhiCert witness. -/
theorem phiFix_of_cellExit {H k : ℕ} (hn : NoChain α (H + 1)) (hk : 1 ≤ k) {q l : α}
    (hfull : ∀ r, r ⋖ q → r ∈ Rk F (k - 1)) (hF : F q l = q) (hex : l ∉ Rk F k) : phiK F q l = q := by
  have hle : phiK F q l ≤ q := (phiK_le_row (F := F) q l).trans hF.le
  by_contra hne
  obtain ⟨r, hr, hcov⟩ := exists_covBy_of_lt' hn (lt_of_le_of_ne hle hne)
  have hcell : F r l ≤ r := (le_phiK hcov l).trans hr
  apply hex
  have := mem_succ_of_cell (k := k - 1) (hfull r hcov) le_rfl (Or.inl hcell)
  rwa [Nat.sub_add_cancel hk] at this

/-- **OwnCellK** (ladder audit: CellK is the target in other words). In the level-`k` world (`R_{k+1}` tight), an
on-time good `q ∈ R_k` has its own cell at its landing: `q ≤ F(q, λ_k q)`. With `isGood_of_landCell` (converse):
for on-time `q ∈ R_k`, `IsGood q ⟺ q ≤ F(q, λ_k q)`. So ResGood(k) ⟺ CellK(k) := ∃ on-time `q ∈ R_k` with
`q ≤ F(q, λ_k q)`, and the row `r ∈ R_{k-1}` in CertAtomK is content the payoff never uses. -/
theorem cellK_of_good {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {q : α} (hqR : q ∈ Rk F k) (hqt : q ≠ ⊤) (hg : IsGood F q) :
    ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ k + 1 ∧ (∀ j < i, k + 1 < height H ((F q)^[j] (⊤ : α))) ∧
      q ≤ F q ((F q)^[i] (⊤ : α)) := by
  classical
  have hland := landK hn hk1 hqR
  set i := Nat.find hland with hidef
  have hi : height H ((F q)^[i] (⊤ : α)) ≤ k + 1 := Nat.find_spec hland
  have hmin : ∀ j < i, k + 1 < height H ((F q)^[j] (⊤ : α)) := fun j hj => by
    have := Nat.find_min hland hj; omega
  refine ⟨i, hi, hmin, ?_⟩
  have hA : ∀ {a b : ℕ}, a ≤ b → (F q)^[b] (⊤ : α) ≤ (F q)^[a] (⊤ : α) := fun h =>
    iter_antitone_of_le (F q).monotone le_top h
  rw [← Function.iterate_succ_apply' (F q) i]
  rcases hg with hr | ⟨m, hm⟩
  · exact hr.trans (a_le_iter le_top _)
  · -- the descent meets `q` at `m`; the landing index is strictly before `m` (a lower cell at a column of height
    -- `≥ k + 2` is excluded by `tbK`), so the element after the landing is still above `q`.
    have hm0 : m ≠ 0 := by
      intro e; rw [e, Function.iterate_zero_apply] at hm; exact hqt hm.symm
    have him : i < m := by
      by_contra hc
      have hmi : m - 1 < i := by omega
      have hh := hmin (m - 1) hmi
      have hc' : F q ((F q)^[m - 1] (⊤ : α)) ≤ q := by
        have e : (m - 1).succ = m := by omega
        rw [← Function.iterate_succ_apply' (F q) (m - 1), e, hm]
      exact tbK hk1 hqR hh hc'
    exact hm.symm.le.trans (hA (by omega : i.succ ≤ m))

/-- **OwnCellK as an equivalence** for on-time `q ∈ R_k`, `q ≠ ⊤`: good iff it has its own cell at its landing. -/
theorem isGood_iff_cellK {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {q : α} (hqR : q ∈ Rk F k) (hq : height H q = k) (hqt : q ≠ ⊤) :
    IsGood F q ↔ ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ k + 1 ∧ (∀ j < i, k + 1 < height H ((F q)^[j] (⊤ : α))) ∧
      q ≤ F q ((F q)^[i] (⊤ : α)) :=
  ⟨cellK_of_good hn hk1 hqR hqt, fun ⟨_, hle, _, hc⟩ => isGood_of_landCell hn hk1 hqR hq hle hc⟩

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.envViol_goodK
#print axioms Mordor.OrbitHeight.cutMaps_all_of_phiCert
#print axioms Mordor.OrbitHeight.good_of_superDesc
#print axioms Mordor.OrbitHeight.certK_up
#print axioms Mordor.OrbitHeight.good_of_rise_pred
#print axioms Mordor.OrbitHeight.line_selfLand_seqK
#print axioms Mordor.OrbitHeight.phiFix_of_cellExit
#print axioms Mordor.OrbitHeight.cellK_of_good
#print axioms Mordor.OrbitHeight.isGood_iff_cellK
