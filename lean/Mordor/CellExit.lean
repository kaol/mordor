import Mordor.LevelKTransfer
import Mordor.LateCover

/-!
# CellExit (§34.3z³⁵¹, from brief run 40): own cells exit, CellFix holds, PhiCert ⟺ ResGood

Installed from brief run 40 (verdict §34.3z³⁵¹); `commonLanding_of_good` added by the worker.

* `phiFix_of_gap_ohBelow` (**PhiGap**): for `q` of height `k`, `q ≤ l`, `Φ_q(l) ≤ q` and `l ∉ R_k`, given OHAt below
  `k`: `Φ_q(l) = q`. A lower cover `r` with `Φ_q(l) ≤ r` has the lower cell `F(r, l) ≤ r`; in `R_{k-1}` it puts `l`
  into `R_k`; outside `R_{k-1}` it is diagonal pre-fixed (`r ≤ q ≤ l`) and `diagGood_of_ohBelow` puts it back.
  This is the step of `lateCover_of_ohBelow`, freed from the landing configuration.
* `phiFix_of_cellExit_ohBelow`: the full-base hypothesis of `phiFix_of_cellExit` (PhiBase.lean) is not needed.
* `CellExitK`, `CellFixK`, `cellFix_of_cellExit_ohBelow` (`_le_four`): CellFix(k) ⟸ CellExit(k).
* `phiCert_of_resGood_cellFix`: in the level-`k` world, ResGood(k) ∧ CellFix(k) ⟹ PhiCert(k).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **PhiGap**: below an exiting `l ≥ q`, the virtual base row cannot drop strictly under `q`. -/
theorem phiFix_of_gap_ohBelow {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    {q l : α} (hq : height H q = k) (hql : q ≤ l) (hle : phiK F q l ≤ q) (hex : l ∉ Rk F k) :
    phiK F q l = q := by
  by_contra hne
  obtain ⟨r, hr, hcov⟩ := exists_covBy_of_lt' hn (lt_of_le_of_ne hle hne)
  have hcell : F r l ≤ r := (le_phiK hcov l).trans hr
  have hrR : r ∈ Rk F (k - 1) := by
    have hpre : F r r ≤ r := ((F r).mono (hcov.le.trans hql)).trans hcell
    have hrh : height H r < k := by have := height_strictMono hn hcov.lt; omega
    exact Rk_mono (by omega) (diagGood_of_ohBelow IH hn hpre hrh)
  apply hex
  have := mem_succ_of_cell (k := k - 1) hrR le_rfl (Or.inl hcell)
  rwa [Nat.sub_add_cancel hk] at this

/-- **CellExit ⟹ Φ-fixed, no full base** (given OHAt below `k`): `F(q, l) = q`, `F(q, l) ≤ l` (true at every point of
row `q`'s descent from `⊤`) and `l ∉ R_k` give `Φ_q(l) = q`. -/
theorem phiFix_of_cellExit_ohBelow {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    {q l : α} (hq : height H q = k) (hF : F q l = q) (hdec : F q l ≤ l) (hex : l ∉ Rk F k) :
    phiK F q l = q :=
  phiFix_of_gap_ohBelow IH hn hk hq (hF ▸ hdec) ((phiK_le_row (F := F) q l).trans hF.le) hex

/-- **CellExit(k)** (conjecture): an on-time `q ∈ R_k` whose first landing `λ` (height `≤ k + 1`) is a cell,
`F(q, λ) = q`, has `λ ∉ R_k`. -/
def CellExitK (F : α →o α →o α) (H k : ℕ) : Prop :=
  ∀ q i, q ∈ Rk F k → height H q = k → height H ((F q)^[i] (⊤ : α)) ≤ k + 1 →
    (∀ j < i, k + 1 < height H ((F q)^[j] (⊤ : α))) → F q ((F q)^[i] (⊤ : α)) = q → (F q)^[i] (⊤ : α) ∉ Rk F k

/-- **CellFix(k)** (frontier rung): the same cell is Φ-fixed. -/
def CellFixK (F : α →o α →o α) (H k : ℕ) : Prop :=
  ∀ q i, q ∈ Rk F k → height H q = k → height H ((F q)^[i] (⊤ : α)) ≤ k + 1 →
    (∀ j < i, k + 1 < height H ((F q)^[j] (⊤ : α))) → F q ((F q)^[i] (⊤ : α)) = q →
      phiK F q ((F q)^[i] (⊤ : α)) = q

/-- **CellFix ⟸ CellExit**, given OHAt below `k`. -/
theorem cellFix_of_cellExit_ohBelow {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hX : CellExitK F H k) : CellFixK F H k := by
  intro q i hqR hq hl hmin hF
  have hdec : F q ((F q)^[i] (⊤ : α)) ≤ (F q)^[i] (⊤ : α) := by
    have := rowIter_succ_le (F := F) (x := q) (s := ⊤) le_top i
    rwa [Function.iterate_succ_apply'] at this
  exact phiFix_of_cellExit_ohBelow IH hn hk hq hF hdec (hX q i hqR hq hl hmin hF)

/-- **CellFix ⟸ CellExit for `k ≤ 4`**, unconditionally (`ohAt_lt_four`). -/
theorem cellFix_of_cellExit_le_four {H k : ℕ} (hk4 : k ≤ 4) (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hX : CellExitK F H k) : CellFixK F H k :=
  cellFix_of_cellExit_ohBelow (fun H' h => ohAt_lt_four H' (by omega)) hn hk hX

/-- **ResGood ∧ CellFix ⟹ PhiCert.** An on-time good `q` has its own cell `q ≤ F(q, λ) ≤ λ` (`cellK_of_good`); as
`h λ ≤ k + 1 = h q + 1`, either `F(q, λ) = q` (CellFix gives `Φ_q(λ) = q`) or `F(q, λ) = λ`, and then `λ` is a fixed
point of row `q` above `q`, so `q ≤ λ ≤ a q`, a rise unless `a q = q` — and `a q = q` makes `q` its own fixed point
on the descent, i.e. `λ = q` and `F(q, λ) = q` after all. -/
theorem phiCert_of_resGood_cellFix {H k : ℕ} (hn : NoChain α (H + 1)) (hC : CellFixK F H k)
    (hRG : (⊤ : α) ∉ Rk F (k + 1) → (∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) → ¬ (∀ z ∈ Rk F k, height H z ≤ k) →
      ∃ g ∈ Rk F k, k ≤ height H g ∧ g ≠ ⊤ ∧ IsGood F g) :
    PhiCert F H k := by
  intro htop hall hnt
  obtain ⟨q, hqR, hqk, hqt, hg⟩ := hRG htop hall hnt
  have hq : height H q = k := by
    have hqh : height H q ≤ k + 1 := hall q (Rk_mono (Nat.le_succ k) hqR)
    by_contra hne
    exact not_good_of_ahead hn hall hqR (by omega) hqt hg
  obtain ⟨i, hl, hmin, hcell⟩ := cellK_of_good hn hall hqR hqt hg
  set l := (F q)^[i] (⊤ : α) with hldef
  have hdec : F q l ≤ l := by
    have := rowIter_succ_le (F := F) (x := q) (s := ⊤) le_top i
    rwa [Function.iterate_succ_apply'] at this
  refine ⟨q, hqR, hq, ?_⟩
  rcases eq_or_lt_of_le hcell with e | hlt
  · exact Or.inr ⟨i, hl, hmin, hC q i hqR hq hl hmin e.symm⟩
  · -- `q < F(q, l) ≤ l`, with `h l ≤ k + 1`: so `F(q, l) = l`, a fixed point of row `q`
    have hql : q < l := lt_of_lt_of_le hlt hdec
    have hfix : F q l = l := by
      rcases eq_or_lt_of_le hdec with e | hlt2
      · exact e
      · exfalso
        have h1 := height_strictMono hn hlt
        have h2 := height_strictMono hn hlt2
        omega
    have hla : l ≤ a F q := le_a hfix.ge
    exact Or.inl (lt_of_lt_of_le hql hla)

/-- **The cell trap** (`trap_seqK` with the meet condition `l ⊓ Φ_q(⊤) ≤ q` replaced by the own cell
`q ≤ F(q, l)`): at a column `y ≥ l` the row value `F(q, y)` is `≥ q`, so a strict drop below `l` lands exactly on `q`,
which `tbK` forbids at height `≥ k + 2`. -/
theorem trap_seqK_cell {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {s : ℕ → α} {q l r : α} {m : ℕ} (hqR : q ∈ Rk F k) (hs0 : s 0 = ⊤) (hanti : ∀ j, s (j + 1) ≤ s j)
    (hsF : ∀ j, F q (s j) ≤ s (j + 1)) (hm : s m = l) (hl : height H l = k + 1)
    (hq : height H q = k) (hcell : q ≤ F q l)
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
        have hqF : q ≤ F q y := hcell.trans ((F q).mono hly)
        have h2 := height_strictMono hn hlt
        have hFq : q = F q y := eq_of_le_of_height_ge hn hqF (by omega)
        exact tbK hk1 hqR hhi (le_of_eq hFq.symm)
      exact (eq_of_le_of_height_ge hn hly (by omega)).symm
  have := key m le_rfl
  rw [Nat.sub_self, hs0, inf_top_eq] at this
  exact this

/-- **`line_selfLand` at an own cell**: every landing row `x ≥ q` lands first at `l`. -/
theorem line_selfLand_seqK_cell {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {s : ℕ → α} {q l x : α} {m : ℕ} (hqR : q ∈ Rk F k) (hs0 : s 0 = ⊤) (hanti : ∀ j, s (j + 1) ≤ s j)
    (hsF : ∀ j, F q (s j) ≤ s (j + 1)) (hm : s m = l) (hl : height H l = k + 1)
    (hq : height H q = k) (hcell : q ≤ F q l) (hqx : q ≤ x)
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
          exact hrp (trap_seqK_cell hn hk1 hqR hs0 hanti hsF hm hl hq hcell h (hqr.trans hdesc)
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

/-- **CellExit holds** in the level-`k` world (`⊤ ∉ R_{k+1}`, `R_{k+1}` tight): a landing cell `F(q, λ) = q` of an
on-time `q ∈ R_k` has `λ ∉ R_k`. The landing is not `q` (else the step into it is a lower cell of row `q` at a
column of height `≥ k + 2`, against `tbK`), so `h λ = k + 1`; if `λ ∈ R_k`, row `λ` lands (`landK`) and, by the cell
trap, lands first at `λ` itself — so `λ` is good and ahead, against `not_good_of_ahead`. -/
theorem cellExit_world {H k : ℕ} (hn : NoChain α (H + 1)) (htop : (⊤ : α) ∉ Rk F (k + 1))
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) : CellExitK F H k := by
  intro q i hqR hq hl hmin hF hR
  set l := (F q)^[i] (⊤ : α) with hldef
  have hdec : F q l ≤ l := by
    have := rowIter_succ_le (F := F) (x := q) (s := ⊤) le_top i
    rwa [Function.iterate_succ_apply'] at this
  have hql : q ≤ l := hF ▸ hdec
  have hlt : l ≠ ⊤ := fun e => htop (Rk_mono (Nat.le_succ k) (e ▸ hR))
  have hlk : height H l = k + 1 := by
    by_contra hne
    have hlq : q = l := eq_of_le_of_height_ge hn hql (by omega)
    have hi : i ≠ 0 := by
      intro e; apply hlt; rw [hldef, e, Function.iterate_zero_apply]
    have hh := hmin (i - 1) (by omega)
    have hc : F q ((F q)^[i - 1] (⊤ : α)) ≤ q := by
      have e : (i - 1).succ = i := by omega
      have e2 : F q ((F q)^[i - 1] (⊤ : α)) = l := by
        rw [hldef, ← Function.iterate_succ_apply' (F q) (i - 1), e]
      exact (e2.trans hlq.symm).le
    exact tbK hk1 hqR hh hc
  obtain ⟨j, hj, -⟩ := line_selfLand_seqK_cell (s := fun j => (F q)^[j] (⊤ : α)) (m := i) (x := l) hn hk1 hqR
    (by simp) (fun j => iter_antitone_of_le (F q).monotone le_top (Nat.le_succ j))
    (fun j => by show F q ((F q)^[j] (⊤ : α)) ≤ (F q)^[j + 1] (⊤ : α); rw [Function.iterate_succ_apply'])
    rfl hlk hq hF.symm.le hql (landK hn hk1 hR)
  exact not_good_of_ahead hn hk1 hR (by omega) hlt (Or.inr ⟨j, hj⟩)

/-- **Own cells exit** (generalizes `cellExit_world`): in the level-`k` world, an on-time `q ∈ R_k` with its own cell
`q ≤ F(q, λ)` at its first landing `λ` has `λ ∉ R_k` (and `λ ≠ q`, `h λ = k + 1`). -/
theorem landExit_of_ownCell {H k : ℕ} (hn : NoChain α (H + 1)) (htop : (⊤ : α) ∉ Rk F (k + 1))
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) {q : α} {i : ℕ} (hqR : q ∈ Rk F k) (hq : height H q = k)
    (hl : height H ((F q)^[i] (⊤ : α)) ≤ k + 1) (hmin : ∀ j < i, k + 1 < height H ((F q)^[j] (⊤ : α)))
    (hcell : q ≤ F q ((F q)^[i] (⊤ : α))) :
    (F q)^[i] (⊤ : α) ∉ Rk F k ∧ (F q)^[i] (⊤ : α) ≠ q ∧ height H ((F q)^[i] (⊤ : α)) = k + 1 := by
  set l := (F q)^[i] (⊤ : α) with hldef
  have hdec : F q l ≤ l := by
    have := rowIter_succ_le (F := F) (x := q) (s := ⊤) le_top i
    rwa [Function.iterate_succ_apply'] at this
  have hql : q ≤ l := hcell.trans hdec
  have hne : l ≠ q := by
    intro hlq
    have hlt : l ≠ ⊤ := fun e => htop (Rk_mono (Nat.le_succ k) (e ▸ hlq ▸ hqR))
    have hi : i ≠ 0 := by
      intro e; apply hlt; rw [hldef, e, Function.iterate_zero_apply]
    have hh := hmin (i - 1) (by omega)
    have e : (i - 1).succ = i := by omega
    have e2 : F q ((F q)^[i - 1] (⊤ : α)) = l := by
      rw [hldef, ← Function.iterate_succ_apply' (F q) (i - 1), e]
    exact tbK hk1 hqR hh (e2.trans hlq).le
  have hlk : height H l = k + 1 := by
    have := height_strictMono hn (lt_of_le_of_ne hql (Ne.symm hne)); omega
  refine ⟨fun hR => ?_, hne, hlk⟩
  have hlt : l ≠ ⊤ := fun e => htop (Rk_mono (Nat.le_succ k) (e ▸ hR))
  obtain ⟨j, hj, -⟩ := line_selfLand_seqK_cell (s := fun j => (F q)^[j] (⊤ : α)) (m := i) (x := l) hn hk1 hqR
    (by simp) (fun j => iter_antitone_of_le (F q).monotone le_top (Nat.le_succ j))
    (fun j => by show F q ((F q)^[j] (⊤ : α)) ≤ (F q)^[j + 1] (⊤ : α); rw [Function.iterate_succ_apply'])
    rfl hlk hq hcell hql (landK hn hk1 hR)
  exact not_good_of_ahead hn hk1 hR (by omega) hlt (Or.inr ⟨j, hj⟩)

/-- **ExitCell normal form of ResGood**: in the level-`k` world, an on-time `q ∈ R_k`, `q ≠ ⊤`, is good iff its first
landing `λ` EXITS `R_k` and carries its own cell `q ≤ F(q, λ)`. -/
theorem isGood_iff_exitCell {H k : ℕ} (hn : NoChain α (H + 1)) (htop : (⊤ : α) ∉ Rk F (k + 1))
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) {q : α} (hqR : q ∈ Rk F k) (hq : height H q = k)
    (hqt : q ≠ ⊤) :
    IsGood F q ↔ ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ k + 1 ∧ (∀ j < i, k + 1 < height H ((F q)^[j] (⊤ : α))) ∧
      (F q)^[i] (⊤ : α) ∉ Rk F k ∧ q ≤ F q ((F q)^[i] (⊤ : α)) := by
  constructor
  · intro hg
    obtain ⟨i, hl, hmin, hc⟩ := cellK_of_good hn hk1 hqR hqt hg
    exact ⟨i, hl, hmin, (landExit_of_ownCell hn htop hk1 hqR hq hl hmin hc).1, hc⟩
  · rintro ⟨i, hl, hmin, -, hc⟩
    exact (isGood_iff_cellK hn hk1 hqR hq hqt).2 ⟨i, hl, hmin, hc⟩

/-- **CellFix holds** in the level-`k` world, given OHAt below `k`. -/
theorem cellFix_world_ohBelow {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (htop : (⊤ : α) ∉ Rk F (k + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) : CellFixK F H k :=
  cellFix_of_cellExit_ohBelow IH hn hk (cellExit_world hn htop hk1)

/-- **CellFix holds** in the level-`k` world for `k ≤ 4`. -/
theorem cellFix_world_le_four {H k : ℕ} (hk4 : k ≤ 4) (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (htop : (⊤ : α) ∉ Rk F (k + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) : CellFixK F H k :=
  cellFix_of_cellExit_le_four hk4 hn hk (cellExit_world hn htop hk1)

/-- **PhiCert ⟺ ResGood** (normal form): ResGood(k) ⟹ PhiCert(k), given OHAt below `k`. -/
theorem phiCert_of_resGood_ohBelow {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hRG : (⊤ : α) ∉ Rk F (k + 1) → (∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) → ¬ (∀ z ∈ Rk F k, height H z ≤ k) →
      ∃ g ∈ Rk F k, k ≤ height H g ∧ g ≠ ⊤ ∧ IsGood F g) :
    PhiCert F H k := by
  intro htop hall hnt
  exact phiCert_of_resGood_cellFix hn (cellFix_world_ohBelow IH hn hk htop hall) hRG htop hall hnt

/-- **PhiCert ⟺ ResGood for `k ≤ 4`**. -/
theorem phiCert_of_resGood_le_four {H k : ℕ} (hk4 : k ≤ 4) (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hRG : (⊤ : α) ∉ Rk F (k + 1) → (∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) → ¬ (∀ z ∈ Rk F k, height H z ≤ k) →
      ∃ g ∈ Rk F k, k ≤ height H g ∧ g ≠ ⊤ ∧ IsGood F g) :
    PhiCert F H k :=
  phiCert_of_resGood_ohBelow (fun H' h => ohAt_lt_four H' (by omega)) hn hk hRG

/-- **CommonLanding** (worker, §34.3z³⁵¹): a good on-time `q ∈ R_k` makes every row `x ∈ R_k` above it land first at
`q`'s own first landing (`line_selfLand_seqK_cell` with `q`'s own cell). -/
theorem commonLanding_of_good {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {q x : α} (hqR : q ∈ Rk F k) (hq : height H q = k) (hqt : q ≠ ⊤) (hg : IsGood F q) (hxR : x ∈ Rk F k)
    (hqx : q ≤ x) :
    ∃ i j, height H ((F q)^[i] (⊤ : α)) ≤ k + 1 ∧ (∀ j' < i, k + 1 < height H ((F q)^[j'] (⊤ : α))) ∧
      (F x)^[j] (⊤ : α) = (F q)^[i] (⊤ : α) ∧ ∀ j' < j, k + 1 < height H ((F x)^[j'] (⊤ : α)) := by
  obtain ⟨i, hl, hmin, hc⟩ := cellK_of_good hn hk1 hqR hqt hg
  have hdec : F q ((F q)^[i] (⊤ : α)) ≤ (F q)^[i] (⊤ : α) := by
    have := rowIter_succ_le (F := F) (x := q) (s := ⊤) le_top i
    rwa [Function.iterate_succ_apply'] at this
  have hlk : height H ((F q)^[i] (⊤ : α)) = k + 1 := by
    have hql : q ≤ (F q)^[i] (⊤ : α) := hc.trans hdec
    by_contra hne
    have hlq : q = (F q)^[i] (⊤ : α) := eq_of_le_of_height_ge hn hql (by omega)
    have hi : i ≠ 0 := by
      intro e; apply hqt; rw [hlq, e, Function.iterate_zero_apply]
    have hh := hmin (i - 1) (by omega)
    have e : (i - 1).succ = i := by omega
    have e2 : F q ((F q)^[i - 1] (⊤ : α)) = (F q)^[i] (⊤ : α) := by
      rw [← Function.iterate_succ_apply' (F q) (i - 1), e]
    exact tbK hk1 hqR hh (e2.trans hlq.symm).le
  obtain ⟨j, hj, hjmin⟩ := line_selfLand_seqK_cell (s := fun j => (F q)^[j] (⊤ : α)) (m := i) (x := x) hn hk1 hqR
    (by simp) (fun j => iter_antitone_of_le (F q).monotone le_top (Nat.le_succ j))
    (fun j => by show F q ((F q)^[j] (⊤ : α)) ≤ (F q)^[j + 1] (⊤ : α); rw [Function.iterate_succ_apply'])
    rfl hlk hq hc hqx (landK hn hk1 hxR)
  exact ⟨i, j, hl, hmin, hj, hjmin⟩

end Mordor.OrbitHeight

