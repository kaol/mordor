import Mordor.EnvViolProof
import Mordor.HeightInduction

/-!
# DiagBackGood (brief run 37): the diagonal stage collapse carries BackGood1 down to level 1

For `r ≤ F r r` the upper interval `[r, ⊤]` is `F`-invariant (`diagPostInv`, §34.3z¹⁵⁷) and its restriction
`G = restr (diagPostInv hd)` has
* stages inside the shifted global stages (`Rk_restr`: `r ∈ R_i ⇒ R^G_j ⊆ R_{i+j}`),
* heights `h(r) + h_G(x) ≤ h(x)` (`height_val_Icc`),
* the same row descents from `⊤` and `a_G ≤ a`, so `G`-goodness is `F`-goodness (`isGood_of_restr`).

Hence (`backGood1At_of_diag`) BackGood1 at level `k` for `G` gives BackGood1 at level `i + k` for `F` whenever
`r ∈ R_i`, `i ≤ h(r)`. This is a right inverse of the §34.3z²⁵⁷ stage lift (`1 ⊕ L` has the diagonal base `⊥_L ∈ R′_1`).

With `backGood1_one_all` (§34.3z³⁴³) as the base and strong induction on the level:
* `backGood1At_of_diag_pred`: a diagonal `r ∈ R_{k-1}`, `h(r) ≥ k - 1`, gives BackGood1 at level `k` outright.
* `backGood1_all_of_diagFree`: BackGood1 (hence RestartGood, hence Cut at edge-height `≤ H`) for every map follows
  from its **diagonal-free residue** `DiagFree`: levels `k ≥ 2` where no `r ∈ R_i` (`1 ≤ i < k`) with `i ≤ h(r)` has
  `r ≤ F r r`.
* `a_bot_of_diagFree`: in the residue `a ⊥ = ⊥` (otherwise `a ⊥ ∈ R_1` is a diagonal base).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- BackGood1 at one level `k`. -/
def BackGood1At (F : α →o α →o α) (H k : ℕ) : Prop :=
  (⊤ : α) ∉ Rk F (k + 1) → (∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) →
    ∃ g ∈ Rk F k, k ≤ height H g ∧ g ≠ ⊤ ∧ IsGood F g

theorem backGood1_iff_at {H : ℕ} : BackGood1 F H ↔ ∀ k, BackGood1At F H k := Iff.rfl

section Up
variable {r : α} [Fact (r ≤ (⊤ : α))] (hd : r ≤ F r r)

theorem restr_iter_val (x : Set.Icc r (⊤ : α)) :
    ∀ i : ℕ, (((restr (diagPostInv hd) x)^[i] ⊤ : Set.Icc r (⊤ : α)) : α) = (F x.1)^[i] ⊤
  | 0 => rfl
  | i + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← restr_iter_val x i]; rfl

/-- Goodness in the upper interval is goodness in `L`. -/
theorem isGood_of_restr (x : Set.Icc r (⊤ : α)) (hg : IsGood (restr (diagPostInv hd)) x) : IsGood F x.1 := by
  rcases hg with h | ⟨i, hi⟩
  · exact Or.inl ((Subtype.coe_le_coe.2 h).trans (restr_a_le (diagPostInv hd) x))
  · exact Or.inr ⟨i, by rw [← restr_iter_val hd x i, hi]⟩

end Up

/-- Heights add along the upper interval. -/
theorem height_val_Icc {H : ℕ} (hn : NoChain α (H + 1)) {r : α} [Fact (r ≤ (⊤ : α))] (x : Set.Icc r (⊤ : α)) :
    height H r + height H x ≤ height H x.1 := by
  have h1 := chainTo_val_Icc (height H r) (chainTo_height (H := H) r) (height H x) x
    (chainTo_height (H := H) x)
  have hle : height H x + height H r ≤ H := by
    by_contra h
    exact hn x.1 (chainTo_mono' _ (H + 1) _ h1 (by omega))
  have := le_height hle h1
  omega

/-- **The diagonal stage collapse.** BackGood1 at level `k` on `[r, ⊤]` gives BackGood1 at level `i + k` on `L`. -/
theorem backGood1At_of_diag {H i k : ℕ} (hn : NoChain α (H + 1)) {r : α} (hd : r ≤ F r r)
    (hrR : r ∈ Rk F i) (hri : i ≤ height H r)
    (hBG : haveI : Fact (r ≤ (⊤ : α)) := ⟨le_top⟩; BackGood1At (restr (diagPostInv hd)) H k) :
    BackGood1At F H (i + k) := by
  haveI : Fact (r ≤ (⊤ : α)) := ⟨le_top⟩
  intro htop hall
  have hsub := Rk_restr (diagPostInv hd) hrR
  have htop' : (⊤ : Set.Icc r (⊤ : α)) ∉ Rk (restr (diagPostInv hd)) (k + 1) := fun h =>
    htop (by have := hsub (k + 1) _ h; rwa [show i + (k + 1) = i + k + 1 by omega] at this)
  have hall' : ∀ z ∈ Rk (restr (diagPostInv hd)) (k + 1), height H z ≤ k + 1 := by
    intro z hz
    have h1 := hall z.1 (by have := hsub (k + 1) z hz; rwa [show i + (k + 1) = i + k + 1 by omega] at this)
    have h2 := height_val_Icc hn z
    omega
  obtain ⟨g, hgR, hgk, hgt, hg⟩ := hBG htop' hall'
  refine ⟨g.1, hsub k g hgR, ?_, fun e => hgt (Subtype.ext e), isGood_of_restr hd g hg⟩
  have := height_val_Icc hn g
  omega

/-- BackGood1 at level `0` is trivial. -/
theorem backGood1At_zero {H : ℕ} : BackGood1At F H 0 := fun htop _ =>
  ⟨⊥, bot_mem_Rk 0, Nat.zero_le _, fun e => htop (e ▸ bot_mem_Rk 1), Or.inl bot_le⟩

/-- **One diagonal base one level down suffices** (level-1 theorem in the interval). -/
theorem backGood1At_of_diag_pred {H k : ℕ} (hn : NoChain α (H + 1)) {r : α} (hd : r ≤ F r r)
    (hrR : r ∈ Rk F k) (hrk : k ≤ height H r) : BackGood1At F H (k + 1) := by
  haveI : Fact (r ≤ (⊤ : α)) := ⟨le_top⟩
  exact backGood1At_of_diag hn hd hrR hrk fun htop hall =>
    backGood1_one_all _ (noChain_mono (noChain_Icc_top hn r) (by omega)) _ hall htop

/-- The **diagonal-free residue** at level `k`: no `r ∈ R_i` with `1 ≤ i < k`, `i ≤ h(r)` and `r ≤ F r r`. -/
def DiagFree (F : α →o α →o α) (H k : ℕ) : Prop :=
  ∀ i r, 1 ≤ i → i < k → r ∈ Rk F i → i ≤ height H r → ¬ r ≤ F r r

/-- In the residue `a ⊥ = ⊥` (else `a ⊥ ∈ R_1` is a diagonal base of height `≥ 1`). -/
theorem a_bot_of_diagFree {H k : ℕ} (hn : NoChain α (H + 1)) (hk : 2 ≤ k) (hf : DiagFree F H k) :
    a F ⊥ = ⊥ := by
  by_contra ha
  have hm : a F ⊥ ∈ Rk F 1 := by
    rw [Rk_succ]; exact ⟨a F ⊥, le_rfl, Or.inr (Or.inl ⟨⊥, show (⊥ : α) ∈ Rk F 0 from le_rfl, rfl⟩)⟩
  exact hf 1 _ le_rfl (by omega) hm (one_le_height_of_ne_bot ha (one_le_H_of_ne_bot hn ha))
    (le_diag_of_a bot_le)

/-- In the residue no on-time-or-ahead `x ∈ R_i`, `i + 1 < k`, rises (`x < a x` makes `a x` a diagonal base). -/
theorem not_rise_of_diagFree {H k i : ℕ} (hn : NoChain α (H + 1)) (hf : DiagFree F H k) (hik : i + 1 < k)
    {x : α} (hx : x ∈ Rk F i) (hxi : i ≤ height H x) : ¬ x < a F x := by
  intro hlt
  have hm : a F x ∈ Rk F (i + 1) := by
    rw [Rk_succ]; exact ⟨a F x, le_rfl, Or.inr (Or.inl ⟨x, hx, rfl⟩)⟩
  have := height_strictMono hn hlt
  exact hf (i + 1) _ (by omega) hik hm (by omega) (le_diag_of_a hlt.le)

/-- **Tight levels are free given the lower levels**: with BackGood1 at every level `< k`, a tight `R_k` (with
`⊤ ∉ R_{k+1}`) has a good top (the `topGood_of_restartGood` recursion, per level). -/
theorem topGood_of_backGood1_below {H : ℕ} (hn : NoChain α (H + 1)) :
    ∀ k, (∀ j < k, BackGood1At F H j) → (⊤ : α) ∉ Rk F (k + 1) → (∀ z ∈ Rk F k, height H z ≤ k) →
      ∃ p ∈ Rk F k, height H p = k ∧ IsGood F p
  | 0, _, _, _ => ⟨⊥, show (⊥ : α) ∈ Set.Iic ⊥ from le_rfl, height_bot_eq_zero, Or.inl bot_le⟩
  | k + 1, hb, htop, hall => by
    have htop' : (⊤ : α) ∉ Rk F (k + 1) := fun h => htop (Rk_mono (Nat.le_succ _) h)
    by_cases hk : ∀ z ∈ Rk F k, height H z ≤ k
    · obtain ⟨p, hpR, hp, hg⟩ := topGood_of_backGood1_below hn k (fun j hj => hb j (by omega)) htop' hk
      have hpt : p ≠ ⊤ := fun e => htop' (Rk_mono (Nat.le_succ _) (e ▸ hpR))
      exact topGood_succ hn hall hpR hp hpt hg
    · obtain ⟨g, hgR, hgk, hgt, hg⟩ := hb k (by omega) htop' hall
      have hgk' : height H g = k := by
        by_contra hne
        exact not_good_of_ahead hn hall hgR (by omega) hgt hg
      exact topGood_succ hn hall hgR hgk' hgt hg

/-- **BackGood1 for every map from its diagonal-free residue**, by strong induction on the level, with
`backGood1_one_all` as the base and `backGood1At_of_diag` as the step. -/
theorem backGood1At_all_of_diagFree {H : ℕ}
    (hres : ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ (G : β →o β →o β) (k : ℕ),
      2 ≤ k → DiagFree G H k → ¬ (∀ z ∈ Rk G k, height H z ≤ k) → BackGood1At G H k) :
    ∀ (k : ℕ) (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ G : β →o β →o β, BackGood1At G H k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro β _ hn G
    rcases Nat.lt_or_ge k 2 with hk | hk
    · rcases Nat.lt_or_ge k 1 with hk0 | hk1
      · obtain rfl : k = 0 := by omega
        exact backGood1At_zero
      · obtain rfl : k = 1 := by omega
        exact fun htop hall => backGood1_one_all β hn G hall htop
    · by_cases hfree : DiagFree G H k
      · by_cases htk : ∀ z ∈ Rk G k, height H z ≤ k
        · intro htop _
          obtain ⟨p, hpR, hp, hg⟩ :=
            topGood_of_backGood1_below hn k (fun j hj => IH j hj β hn G) htop htk
          exact ⟨p, hpR, hp.ge, fun e => htop (Rk_mono (Nat.le_succ k) (e ▸ hpR)), hg⟩
        · exact hres β hn G k hk hfree htk
      · simp only [DiagFree, not_forall, not_not] at hfree
        obtain ⟨i, r, hi1, hik, hrR, hri, hd⟩ := hfree
        haveI : Fact (r ≤ (⊤ : β)) := ⟨le_top⟩
        have := backGood1At_of_diag (k := k - i) hn hd hrR hri
          (IH (k - i) (by omega) _ (noChain_mono (noChain_Icc_top hn r) (by omega)) _)
        rwa [show i + (k - i) = k by omega] at this

theorem backGood1_all_of_diagFree {H : ℕ}
    (hres : ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ (G : β →o β →o β) (k : ℕ),
      2 ≤ k → DiagFree G H k → ¬ (∀ z ∈ Rk G k, height H z ≤ k) → BackGood1At G H k)
    (β : Type u) [CompleteLattice β] (hn : NoChain β (H + 1)) (G : β →o β →o β) : BackGood1 G H :=
  fun k => backGood1At_all_of_diagFree hres k β hn G

/-- **Cut at edge-height `≤ H` for every map from the diagonal-free residue of BackGood1.** -/
theorem cutMaps_all_of_diagFree {H : ℕ}
    (hres : ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ (G : β →o β →o β) (k : ℕ),
      2 ≤ k → DiagFree G H k → ¬ (∀ z ∈ Rk G k, height H z ≤ k) → BackGood1At G H k)
    (β : Type u) [CompleteLattice β] [WellFoundedLT β] (hn : NoChain β (H + 1)) (G : β →o β →o β) :
    CutMaps G :=
  cutMaps_of_restartGood hn (restartGood_of_backGood1 hn (backGood1_all_of_diagFree hres β hn G))

/-! ### Programme B's payoff: route C's certificate at level `k` (brief run 37)

`CertAtomK F H k`: some `q ∈ R_k` of height `k` and a row `r ∈ R_{k-1}` below it send the landing of row `q` (its first
descent element of height `≤ k + 1`) back to `q`. At `k = 1`, `r = ⊥` this is `CertAtom`. Only `R_{k+1}` tight is used
in the payoff (no tightness of `R_k`): `q ≤ F q λ` with `λ` on the row-`q` descent, then `base_good_of_DL`. -/

/-- **One landing cell certifies an on-time element** (with `R_{k+1}` tight only). -/
theorem isGood_of_landCell {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {q : α} (hqR : q ∈ Rk F k) (hq : height H q = k) {i : ℕ} (hle : height H ((F q)^[i] (⊤ : α)) ≤ k + 1)
    (hcell : q ≤ F q ((F q)^[i] (⊤ : α))) : IsGood F q := by
  have hdec : F q ((F q)^[i] (⊤ : α)) ≤ (F q)^[i] (⊤ : α) := by
    have := rowIter_succ_le (F := F) (x := q) (s := ⊤) le_top i
    rwa [Function.iterate_succ_apply'] at this
  have hqp : q ≤ (F q)^[i] (⊤ : α) := hcell.trans hdec
  by_cases hp : height H ((F q)^[i] (⊤ : α)) = k + 1
  · exact base_good_of_DL hn hk1 hqR hq hp hcell (dl_of_rowDesc rfl)
  · exact Or.inr ⟨i, (eq_of_le_of_height_ge hn hqp (by omega)).symm⟩

/-- **CertAtomK** (conjecture of brief run 37 at `k ≥ 2`; `k = 1`, `r = ⊥` is `CertAtom`). -/
def CertAtomK (F : α →o α →o α) (H k : ℕ) : Prop :=
  (⊤ : α) ∉ Rk F (k + 1) → (∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) → ¬ (∀ z ∈ Rk F k, height H z ≤ k) →
    ∃ q ∈ Rk F k, height H q = k ∧ ∃ r ∈ Rk F (k - 1), r ≤ q ∧ ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ k + 1 ∧
      (∀ j < i, k + 1 < height H ((F q)^[j] (⊤ : α))) ∧ F r ((F q)^[i] (⊤ : α)) = q

/-- **CertAtomK gives BackGood1 at level `k`** (the case `R_k` tight is RestartGood one level down; here only the
non-tight case is needed, and it is supplied by CertAtomK). -/
theorem good_of_certAtomK {H k : ℕ} (hn : NoChain α (H + 1)) (hC : CertAtomK F H k)
    (htop : (⊤ : α) ∉ Rk F (k + 1)) (hall : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    (hnt : ¬ (∀ z ∈ Rk F k, height H z ≤ k)) :
    ∃ g ∈ Rk F k, k ≤ height H g ∧ g ≠ ⊤ ∧ IsGood F g := by
  obtain ⟨q, hqR, hq, r, -, hrq, i, hle, -, hF⟩ := hC htop hall hnt
  have hcell : q ≤ F q ((F q)^[i] (⊤ : α)) := by
    have h1 : F r ((F q)^[i] (⊤ : α)) ≤ F q ((F q)^[i] (⊤ : α)) := (F.mono hrq) _
    rw [hF] at h1; exact h1
  exact ⟨q, hqR, hq.ge, fun e => htop (Rk_mono (Nat.le_succ k) (e ▸ hqR)),
    isGood_of_landCell hn hall hqR hq hle hcell⟩

/-- **Cut for every map from CertAtomK on the diagonal-free residue** (programme B's payoff through the lead). -/
theorem cutMaps_all_of_certAtomK {H : ℕ}
    (hC : ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ (G : β →o β →o β) (k : ℕ),
      2 ≤ k → DiagFree G H k → CertAtomK G H k)
    (β : Type u) [CompleteLattice β] [WellFoundedLT β] (hn : NoChain β (H + 1)) (G : β →o β →o β) :
    CutMaps G :=
  cutMaps_all_of_diagFree (fun β _ hn G k hk hf hnt htop hall =>
    good_of_certAtomK hn (hC β hn G k hk hf) htop hall hnt) β hn G

/-! ### Ladder-audit corollaries of `backGood1_one_all` (brief run 37) -/

/-- RestartGood at one index from BackGood1 at that index (`restartGood_of_backGood1`, per level). -/
theorem restartGoodAt_of_backGood1At {H k : ℕ} (hn : NoChain α (H + 1)) (hb : BackGood1At F H k)
    (htop : (⊤ : α) ∉ Rk F (k + 2)) (hall : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) :
    ∃ p ∈ Rk F (k + 1), height H p = k + 1 ∧ IsGood F p := by
  obtain ⟨g, hgR, hgk, hgt, hg⟩ := hb (fun h => htop (Rk_mono (Nat.le_succ _) h)) hall
  have hgk' : height H g = k := by
    by_contra hne
    exact not_good_of_ahead hn hall hgR (by omega) hgt hg
  exact topGood_succ hn hall hgR hgk' hgt hg

/-- **RestartGood at index 1 holds for every map** (the smallest restart, `R_1` non-tight, `R_2` tight). -/
theorem restartGood_one_all {H : ℕ} (hn : NoChain α (H + 1)) (htop : (⊤ : α) ∉ Rk F 3)
    (hall : ∀ z ∈ Rk F 2, height H z ≤ 2) : ∃ p ∈ Rk F 2, height H p = 2 ∧ IsGood F p :=
  restartGoodAt_of_backGood1At (k := 1) hn (fun htop hall => backGood1_one_all α hn F hall htop) htop hall

/-- **GoodBase at level 1 holds for every map** (§34.3z²⁴⁸'s open case; `not_good_of_ahead` makes it on time). -/
theorem goodBase_one_all {H : ℕ} (hn : NoChain α (H + 1)) (hk : ∀ z ∈ Rk F 2, height H z ≤ 2)
    (hH : 3 < height H (⊤ : α)) : ∃ p ∈ Rk F 1, height H p = 1 ∧ IsGood F p := by
  have htop : (⊤ : α) ∉ Rk F 2 := fun h => by have := hk _ h; omega
  obtain ⟨g, hgR, hg1, hgt, hg⟩ := backGood1_one_all α hn F hk htop
  refine ⟨g, hgR, ?_, hg⟩
  by_contra hne
  exact not_good_of_ahead hn hk hgR (by omega) hgt hg

/-- GoodBase at level `j` from BackGood1 at level `j`. -/
theorem goodBaseAt_of_backGood1At {H j : ℕ} (hn : NoChain α (H + 1)) (hb : BackGood1At F H j)
    (hk : ∀ z ∈ Rk F (j + 1), height H z ≤ j + 1) (hH : j + 2 < height H (⊤ : α)) :
    ∃ p ∈ Rk F j, height H p = j ∧ IsGood F p := by
  have htop : (⊤ : α) ∉ Rk F (j + 1) := fun h => by have := hk _ h; omega
  obtain ⟨g, hgR, hgj, hgt, hg⟩ := hb htop hk
  refine ⟨g, hgR, ?_, hg⟩
  by_contra hne
  exact not_good_of_ahead hn hk hgR (by omega) hgt hg

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.restartGood_one_all
#print axioms Mordor.OrbitHeight.goodBase_one_all
#print axioms Mordor.OrbitHeight.goodBaseAt_of_backGood1At
#print axioms Mordor.OrbitHeight.topGood_of_backGood1_below
#print axioms Mordor.OrbitHeight.good_of_certAtomK
#print axioms Mordor.OrbitHeight.cutMaps_all_of_certAtomK
#print axioms Mordor.OrbitHeight.backGood1At_all_of_diagFree
#print axioms Mordor.OrbitHeight.cutMaps_all_of_diagFree
#print axioms Mordor.OrbitHeight.backGood1At_of_diag_pred
#print axioms Mordor.OrbitHeight.not_rise_of_diagFree
