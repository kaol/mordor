import Mordor.IntervalCut
import Mordor.PairTrap

/-!
# Brief run 35: the IH on a constructed map (RaiseLift, envelope hull, ReduceN)

* `trap_dom`, `domCoLand_dom`: `trap_of_tb` / `domCoLand` (LateParent) with the dominating row `F x` replaced by ANY monotone
  `g ≥ F q` pointwise (the proofs only use `F q ≤ F x` pointwise).
* `fixed_of_raise` (**RaiseLift**): if `G` has the same row `⊥` as `F` (`G ⊥ = F ⊥`) and raises every atom row of `Z`
  (`F q ≤ G q`), a μ-fixed atom of `G` is a μ-fixed atom of `F` (Tb of `F` at `q` from `hk2`; no Tb for `G` needed).
* `certAtom_of_raiseCut`: `F` in W0; `G` a raise of `F` with `G` in W0 (`hk2`); a candidate cut `w` that is an atom
  cut of `G`; the IH on `[⊥, w]`. Then `F` has a μ-fixed atom (`certAtom_of_atomCut` applied to `G`).
* `envN` (**envelope hull**, notion V4 / column RN4 of the brief): rows of `Z` of height ≤ 2 other than `⊥` become
  `⨅ {E m y : m ∈ Z a line above x}` when such lines exist and `E x y` otherwise, where `E x y = sInf (succSet F x y)`
  at high `y` and `F x y` at low `y`; row `⊥` stays; other rows become `⊤`. It is monotone, raises every row, and lies
  in W0 (`w0_of_T`).
* `certAtom_of_envCut`, `ReduceN`, `certAtom_of_reduceN_IH`: CertAtom for every map follows from **ReduceN** (in W0 with
  no μ-fixed atom and a candidate cut, some candidate cut is an atom cut of `envN G`), with the IH on proper `Iic w`.
  `reduceN_of_reduceAc`: ReduceAc ⟹ ReduceN (ReduceN is weaker).
* `ReduceR`, `reduceR_of_reduceN`, `certAtom_of_reduceR_IH`: the weakest form, SOME raise in W0 has an atom cut.
* `certAtom_of_JLand`: the frontier's JLand ("[paper, one gap]", §335 ladder) PROVED: in W0, if the virtual row
  `J(y) = ⨆_{x ∈ Z} F(x, y)` lands, `F` has a μ-fixed atom. Raise every nonzero row to `J` (rows outside `Z` are free
  for `w0_of_T`), apply `certAtom_of_topRow` at `x = ⊤`, lift with `fixed_of_raise`. No lowering of rows is needed.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- Iterates from `⊤` of a pointwise smaller monotone map are smaller. -/
theorem iter_le_of_le {f g : α →o α} (hfg : ∀ y, f y ≤ g y) : ∀ i : ℕ, f^[i] (⊤ : α) ≤ g^[i] ⊤
  | 0 => le_rfl
  | i + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (f.mono (iter_le_of_le hfg i)).trans (hfg _)

/-- **Trap, virtual row.** `trap_of_tb` with the dominating row `F x` replaced by a monotone `g ≥ F q`. -/
theorem trap_dom {H : ℕ} (hn : NoChain α (H + 1)) {g : α →o α} {q p r : α} {m : ℕ}
    (hFg : ∀ y, F q y ≤ g y) (hm : g^[m] (⊤ : α) = p)
    (hp : height H p = 2) (hq : height H q = 1) (hqp : q ≤ F q p)
    (hTb : ∀ y, 2 < height H y → ¬ F q y ≤ q) (hpr : p ≤ r) (hrr : F q r ≤ r) (hnp : ¬ p ≤ F q r) : r = p := by
  have hsp : ∀ j ≤ m, p ≤ g^[j] (⊤ : α) := fun j hj =>
    hm ▸ iter_antitone_of_le g.monotone (le_top : g ⊤ ≤ ⊤) hj
  have key : ∀ t ≤ m, r ⊓ g^[m - t] (⊤ : α) = p := by
    intro t
    induction t with
    | zero => intro _; rw [Nat.sub_zero, hm]; exact inf_eq_right.2 hpr
    | succ t ih =>
      intro ht
      have IH := ih (by omega)
      set j := m - (t + 1) with hj
      have hjs : m - t = j + 1 := by omega
      rw [hjs, Function.iterate_succ_apply'] at IH
      set sj := g^[j] (⊤ : α)
      have hpy : p ≤ r ⊓ sj := le_inf hpr (hsp j (by omega))
      have h1 : F q (r ⊓ sj) ≤ p := by
        rw [← IH]
        exact le_inf (((F q).mono inf_le_left).trans hrr) (((F q).mono inf_le_right).trans (hFg sj))
      have h2 : F q (r ⊓ sj) ≤ F q r := (F q).mono inf_le_left
      have h3 : q ≤ F q (r ⊓ sj) := hqp.trans ((F q).mono hpy)
      have hne : F q (r ⊓ sj) ≠ p := fun e => hnp (e ▸ h2)
      have hlt : F q (r ⊓ sj) < p := lt_of_le_of_ne h1 hne
      have h4 := height_strictMono hn hlt
      have h5 : F q (r ⊓ sj) = q := (eq_of_le_of_height_ge hn h3 (by omega)).symm
      have hlow : ¬ 2 < height H (r ⊓ sj) := fun hh => hTb _ hh h5.le
      exact (eq_of_le_of_height_ge hn hpy (by omega)).symm
  have := key m le_rfl
  rwa [Nat.sub_self, Function.iterate_zero, id, inf_top_eq] at this

/-- **DomCoLand, virtual row.** If a monotone `g ≥ F q` reaches `p` (height 2) from `⊤`, `q` is an atom with
`q ≤ F(q, p)` and Tb at `q`, then `p` is row `q`'s landing. -/
theorem domCoLand_dom {H : ℕ} (hn : NoChain α (H + 1)) {g : α →o α} {q p : α} {m : ℕ}
    (hFg : ∀ y, F q y ≤ g y) (hm : g^[m] (⊤ : α) = p)
    (hp : height H p = 2) (hq : height H q = 1) (hqp : q ≤ F q p)
    (hTb : ∀ y, 2 < height H y → ¬ F q y ≤ q) :
    ∃ k, (F q)^[k] (⊤ : α) = p ∧ ∀ j < k, 2 < height H ((F q)^[j] (⊤ : α)) := by
  have claim : ∀ i, p ≤ (F q)^[i] (⊤ : α) ∨ ∃ j ≤ i, (F q)^[j] (⊤ : α) = p := by
    intro i
    induction i with
    | zero => exact Or.inl le_top
    | succ i ih =>
      rcases ih with h | ⟨j, hj, hjp⟩
      · by_cases hrp : (F q)^[i] (⊤ : α) = p
        · exact Or.inr ⟨i, by omega, hrp⟩
        · left
          rw [Function.iterate_succ_apply']
          by_contra hnp
          have hrr : F q ((F q)^[i] (⊤ : α)) ≤ (F q)^[i] (⊤ : α) := by
            have := iter_antitone_of_le (F q).monotone (le_top : F q ⊤ ≤ ⊤) (Nat.le_succ i)
            rwa [Function.iterate_succ_apply'] at this
          exact hrp (trap_dom hn hFg hm hp hq hqp hTb h hrr hnp)
      · exact Or.inr ⟨j, by omega, hjp⟩
  have hdom : (F q)^[m] (⊤ : α) ≤ p := hm ▸ iter_le_of_le hFg m
  have hex : ∃ j, (F q)^[j] (⊤ : α) = p := by
    rcases claim m with h | ⟨j, -, hj⟩
    · exact ⟨m, le_antisymm hdom h⟩
    · exact ⟨j, hj⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
  have hne : (F q)^[j] (⊤ : α) ≠ p := Nat.find_min hex hj
  rcases claim j with h | ⟨j', hj', hj'p⟩
  · have := height_strictMono hn (lt_of_le_of_ne h (Ne.symm hne)); omega
  · exact absurd hj'p (Nat.find_min hex (by omega))

/-- Same row `⊥` gives the same `a(⊥)`. -/
theorem a_bot_of_rowBot {G : α →o α →o α} (hGb : ∀ y, G ⊥ y = F ⊥ y) (ha : a F ⊥ = ⊥) : a G ⊥ = ⊥ := by
  have e : G ⊥ = F ⊥ := OrderHom.ext _ _ (funext hGb)
  show OrderHom.gfp (G ⊥) = ⊥
  rw [e]; exact ha

/-- **RaiseLift.** `G ⊥ = F ⊥`, `G` raises every atom row of `Z`, `F` in W0 (`a(⊥) = ⊥`, `hk2`): a μ-fixed atom of
`G` is a μ-fixed atom of `F`. -/
theorem fixed_of_raise {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    {G : α →o α →o α} (hGb : ∀ y, G ⊥ y = F ⊥ y)
    (hraise : ∀ q, F ⊥ q = ⊥ → height H q = 1 → ∀ y, F q y ≤ G q y)
    (hG : ∃ q ∈ Rk G 1, height H q = 1 ∧ ∃ i, height H ((G q)^[i] (⊤ : α)) ≤ 2 ∧
      (∀ j < i, 2 < height H ((G q)^[j] (⊤ : α))) ∧ G ⊥ ((G q)^[i] (⊤ : α)) = q) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ 2 ∧
      (∀ j < i, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[i] (⊤ : α)) = q := by
  obtain ⟨q, hqR, hq1, i, hi, -, hfix⟩ := hG
  have haG := a_bot_of_rowBot hGb ha
  have hq0 : F ⊥ q = ⊥ := by rw [← hGb]; exact (mem_one_iff haG).1 hqR
  set p := (G q)^[i] (⊤ : α) with hpdef
  have hFp : F ⊥ p = q := by rw [← hGb]; exact hfix
  have hqp : q ≤ F q p := hFp ▸ (F.mono bot_le) p
  have hGp : G q p ≤ p := by
    have := iter_antitone_of_le (G q).monotone (le_top : G q ⊤ ≤ ⊤) (Nat.le_succ i)
    rwa [Function.iterate_succ_apply'] at this
  have hqle : q ≤ p := hqp.trans ((hraise q hq0 hq1 p).trans hGp)
  have hqne : q ≠ p := fun e => by
    have h' : q ≤ a F ⊥ := le_a (F := F) (by rw [← e] at hFp; exact hFp.ge)
    rw [ha, le_bot_iff] at h'
    rw [h', height_bot_eq_zero] at hq1; omega
  have hp2 : height H p = 2 := by
    have := height_strictMono hn (lt_of_le_of_ne hqle hqne); omega
  obtain ⟨k, hk, hmin⟩ := domCoLand_dom hn (g := G q) (hraise q hq0 hq1) rfl hp2 hq1 hqp
    (tb_of_tight hk2 ((mem_one_iff ha).2 hq0))
  exact ⟨q, (mem_one_iff ha).2 hq0, hq1, k, by rw [hk]; omega, hmin, by rw [hk]; exact hFp⟩

/-- **The IH on a constructed map.** `F` in W0; `G` a raise of `F` (same row `⊥`, atom rows of `Z` raised) with `G` in
W0 (`hk2G`); a candidate cut `w` that is an atom cut of `G`; CertAtom on `[⊥, w]`. Then `F` has a μ-fixed atom. -/
theorem certAtom_of_raiseCut {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    {G : α →o α →o α} (hGb : ∀ y, G ⊥ y = F ⊥ y)
    (hraise : ∀ q, F ⊥ q = ⊥ → height H q = 1 → ∀ y, F q y ≤ G q y)
    (hk2G : ∀ z ∈ Rk G 2, height H z ≤ 2) {w : α} (hφw : F ⊥ ⊤ ≤ w) (hwh : 2 < height H w)
    (hTbw : ∀ c, F ⊥ c = ⊥ → height H c = 1 → c ≤ w → ∀ y, 2 < height H y → y ≤ w → ¬ G c y ⊓ w ≤ c)
    (hIH : ∀ G' : Set.Iic w →o Set.Iic w →o Set.Iic w, CertAtom G' H) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ 2 ∧
      (∀ j < i, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[i] (⊤ : α)) = q := by
  have haG := a_bot_of_rowBot hGb ha
  refine fixed_of_raise hn ha hk2 hGb hraise ?_
  exact certAtom_of_atomCut (F := G) hn haG hk2G (by rw [hGb]; exact hφw) hwh
    (fun c hc => hTbw c (by rw [← hGb]; exact hc)) hIH

/-! ## The envelope hull `envN` -/

open Classical in
/-- The descent envelope of row `x` at column `y` (`sInf succSet` at high columns, `F x y` at low ones). -/
noncomputable def envE (F : α →o α →o α) (H : ℕ) (x y : α) : α :=
  if 2 < height H y then sInf (succSet F x y) else F x y

theorem le_envE {H : ℕ} (x y : α) : F x y ≤ envE F H x y := by
  unfold envE; split_ifs
  · exact le_sInf_succSet le_rfl le_rfl
  · exact le_rfl

theorem envE_mono_y {H : ℕ} (hn : NoChain α (H + 1)) (x : α) : Monotone (envE F H x) := by
  intro y y' hyy
  have hh := (height_strictMono hn).monotone hyy
  unfold envE
  split_ifs with h1 h2
  · exact sInf_succSet_mono hyy
  · omega
  · exact le_sInf_succSet le_rfl hyy
  · exact (F x).mono hyy

/-- Ta for the envelope of a landing row (the envelope never lies above a high column). -/
theorem envE_ta {H : ℕ} (hn : NoChain α (H + 1)) {x : α} (hl : ∃ i, height H ((F x)^[i] (⊤ : α)) ≤ 2)
    {y : α} (hy : 2 < height H y) : ¬ y ≤ envE F H x y := by
  intro hle
  unfold envE at hle; rw [if_pos hy] at hle
  have hall : ∀ j, y ≤ (F x)^[j] (⊤ : α) := by
    intro j; induction j with
    | zero => exact le_top
    | succ j ih => exact hle.trans (sInf_le ⟨j, ih, rfl⟩)
  obtain ⟨i, hi⟩ := hl
  have := (height_strictMono hn).monotone (hall i); omega

/-- The lines of `Z` above `x`. -/
def upLines (F : α →o α →o α) (H : ℕ) (x : α) : Set α := {m | F ⊥ m = ⊥ ∧ height H m = 2 ∧ x ≤ m}

open Classical in
/-- **The envelope hull** (values). -/
noncomputable def envNv (F : α →o α →o α) (H : ℕ) (x y : α) : α :=
  if F ⊥ x = ⊥ ∧ height H x ≤ 2 then
    (if x = ⊥ then F ⊥ y else if (upLines F H x).Nonempty then ⨅ m ∈ upLines F H x, envE F H m y else envE F H x y)
  else ⊤

theorem le_envNv {H : ℕ} (x y : α) : F x y ≤ envNv F H x y := by
  unfold envNv
  split_ifs with h1 h2 h3
  · rw [h2]
  · exact le_iInf₂ fun m hm => ((F.mono hm.2.2) y).trans (le_envE m y)
  · exact le_envE x y
  · exact le_top

theorem envNv_mono_y {H : ℕ} (hn : NoChain α (H + 1)) (x : α) : Monotone (envNv F H x) := by
  intro y y' hyy
  unfold envNv
  split_ifs with h1 h2 h3
  · exact (F ⊥).mono hyy
  · exact iInf₂_mono fun m _ => envE_mono_y hn m hyy
  · exact envE_mono_y hn x hyy
  · exact le_rfl

theorem envNv_mono_x {H : ℕ} (hn : NoChain α (H + 1)) {x x' : α} (hxx : x ≤ x') (y : α) :
    envNv F H x y ≤ envNv F H x' y := by
  by_cases hA' : F ⊥ x' = ⊥ ∧ height H x' ≤ 2
  · have hh := (height_strictMono hn).monotone hxx
    have hA : F ⊥ x = ⊥ ∧ height H x ≤ 2 :=
      ⟨le_bot_iff.1 (((F ⊥).mono hxx).trans (le_of_eq hA'.1)), by omega⟩
    by_cases hx0 : x = ⊥
    · have e : envNv F H x y = F ⊥ y := by unfold envNv; rw [if_pos hA, if_pos hx0]
      rw [e]; exact ((F.mono bot_le) y).trans (le_envNv x' y)
    · have hx'0 : x' ≠ ⊥ := fun e => hx0 (le_bot_iff.1 (e ▸ hxx))
      by_cases hU' : (upLines F H x').Nonempty
      · have hsub : upLines F H x' ⊆ upLines F H x := fun m hm => ⟨hm.1, hm.2.1, hxx.trans hm.2.2⟩
        have hU : (upLines F H x).Nonempty := hU'.mono hsub
        unfold envNv; rw [if_pos hA, if_pos hA', if_neg hx0, if_neg hx'0, if_pos hU, if_pos hU']
        exact le_iInf₂ fun m hm => iInf₂_le m (hsub hm)
      · have hx'1 : height H x' ≤ 1 := by
          by_contra hc
          exact hU' ⟨x', hA'.1, by omega, le_rfl⟩
        have h1 : 1 ≤ height H x := by
          have := height_strictMono hn (bot_lt_iff_ne_bot.2 hx0); rw [height_bot_eq_zero] at this; omega
        rw [eq_of_le_of_height_ge hn hxx (by omega)]
  · unfold envNv; rw [if_neg hA']; exact le_top

/-- **The envelope hull** as a monotone map. -/
noncomputable def envN {H : ℕ} (hn : NoChain α (H + 1)) (F : α →o α →o α) : α →o α →o α :=
  ⟨fun x => ⟨envNv F H x, envNv_mono_y hn x⟩, fun _ _ h y => envNv_mono_x hn h y⟩

theorem envN_apply {H : ℕ} (hn : NoChain α (H + 1)) (x y : α) : envN hn F x y = envNv F H x y := rfl

theorem envN_bot {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (y : α) : envN hn F ⊥ y = F ⊥ y := by
  rw [envN_apply]; unfold envNv
  rw [if_pos ⟨bot_bot_of_a ha, by rw [height_bot_eq_zero]; omega⟩, if_pos rfl]

/-- **The envelope hull is in W0.** -/
theorem envN_hk2 {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    (htop : 2 < height H (⊤ : α)) : ∀ z ∈ Rk (envN hn F) 2, height H z ≤ 2 := by
  obtain ⟨hZT, hTa, hland, hTbZ, -⟩ := w0_facts hn ha hk2 htop
  have hGb : ∀ y, envN hn F ⊥ y = F ⊥ y := envN_bot hn ha
  have haG := a_bot_of_rowBot hGb ha
  have hZ : ∀ z, envN hn F ⊥ z = ⊥ ↔ F ⊥ z = ⊥ := fun z => by rw [hGb]
  have hTaG : ∀ x, envN hn F ⊥ x = ⊥ → ∀ y, 2 < height H y → ¬ y ≤ envN hn F x y := by
    intro x hx0 y hy hle
    have hx0' := (hZ x).1 hx0
    have hx := hZT x hx0'
    rw [envN_apply] at hle; unfold envNv at hle; rw [if_pos ⟨hx0', hx⟩] at hle
    split_ifs at hle with h2 h3
    · exact hTa ⊥ (bot_bot_of_a ha) y hy hle
    · obtain ⟨m, hm⟩ := h3
      exact envE_ta hn (hland m hm.1) hy (hle.trans (iInf₂_le m hm))
    · exact envE_ta hn (hland x hx0') hy hle
  have hTbG : ∀ x, envN hn F ⊥ x = ⊥ → ∀ y, 2 < height H y → ¬ envN hn F x y ≤ x := fun x hx0 y hy hle =>
    hTbZ x ((hZ x).1 hx0) y hy ((le_envNv x y).trans hle)
  -- `hk2` for `envN`, as in `w0_of_T` (Ta and Tb at every row of the zero fibre)
  intro z hz
  have hz' : z ∈ step (envN hn F) (Rk (envN hn F) 1) := by rw [← Rk_succ]; exact hz
  obtain ⟨y, hzy, hy | ⟨w, hw, rfl⟩ | hb⟩ := hz'
  · exact ((height_strictMono hn).monotone hzy).trans (hZT y ((hZ y).1 ((mem_one_iff haG).1 hy)))
  · obtain ⟨i, hi⟩ := (ta_iff_lands hn w).1 (hTaG w ((mem_one_iff haG).1 hw))
    have := (height_strictMono hn).monotone (hzy.trans (a_le_rowDesc (F := envN hn F) w i))
    omega
  · by_contra hh
    have hy : 2 < height H y := by have := (height_strictMono hn).monotone hzy; omega
    exact hTbG _ ((mem_one_iff haG).1 hb) y hy (le_of_eq (col_b y))

/-- **Atom cut of the envelope hull ⟹ CertAtom** (with the IH on `[⊥, w]`). -/
theorem certAtom_of_envCut {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    {w : α} (hφw : F ⊥ ⊤ ≤ w) (hwh : 2 < height H w)
    (hTbw : ∀ c, F ⊥ c = ⊥ → height H c = 1 → c ≤ w → ∀ y, 2 < height H y → y ≤ w →
      ¬ envN hn F c y ⊓ w ≤ c)
    (hIH : ∀ G' : Set.Iic w →o Set.Iic w →o Set.Iic w, CertAtom G' H) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ 2 ∧
      (∀ j < i, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[i] (⊤ : α)) = q := by
  have htop : 2 < height H (⊤ : α) := lt_of_lt_of_le hwh ((height_strictMono hn).monotone le_top)
  exact certAtom_of_raiseCut hn ha hk2 (envN_bot hn ha) (fun q _ _ y => le_envNv q y)
    (envN_hk2 hn ha hk2 htop) hφw hwh hTbw hIH

/-- **ReduceN**: in W0 with no μ-fixed atom and a candidate cut, some candidate cut is an atom cut of the envelope
hull. (ReduceAc with `G c y` replaced by `envN G c y` in the Tb_w clause.) -/
def ReduceN {β : Type u} [CompleteLattice β] (G : β →o β →o β) (H : ℕ) (hnb : NoChain β (H + 1)) : Prop :=
  a G ⊥ = ⊥ → (∀ z ∈ Rk G 2, height H z ≤ 2) → (⊤ : β) ∉ Rk G 2 → ¬ (∀ z ∈ Rk G 1, height H z ≤ 1) →
    (¬ ∃ q ∈ Rk G 1, height H q = 1 ∧ ∃ i, height H ((G q)^[i] (⊤ : β)) ≤ 2 ∧
        (∀ j < i, 2 < height H ((G q)^[j] (⊤ : β))) ∧ G ⊥ ((G q)^[i] (⊤ : β)) = q) →
    (∃ w : β, w ≠ ⊤ ∧ G ⊥ ⊤ ≤ w ∧ 2 < height H w) →
    ∃ w : β, w ≠ ⊤ ∧ G ⊥ ⊤ ≤ w ∧ 2 < height H w ∧
      ∀ c, G ⊥ c = ⊥ → height H c = 1 → c ≤ w → ∀ y, 2 < height H y → y ≤ w → ¬ envN hnb G c y ⊓ w ≤ c

/-- **ReduceAc ⟹ ReduceN** (an atom cut of `G` is an atom cut of `envN G`). -/
theorem reduceN_of_reduceAc {H : ℕ} (hn : NoChain α (H + 1)) (h : ReduceAc F H) :
    ReduceN F H hn := by
  intro ha hk2 htR hnt hno hc
  obtain ⟨w, hwt, hφw, hwh, hTbw⟩ := h ha hk2 htR hnt hno hc
  exact ⟨w, hwt, hφw, hwh, fun c hc0 hc1 hcw y hy hyw hle =>
    hTbw c hc0 hc1 hcw y hy hyw ((inf_le_inf_right w (le_envNv c y)).trans hle)⟩

/-- **CertAtom ⟸ ReduceN, IH form.** -/
theorem certAtom_of_reduceN_IH {H : ℕ}
    (hR : ∀ (β : Type u) [CompleteLattice β] (hnb : NoChain β (H + 1)) (G : β →o β →o β),
      (∀ w : β, w ≠ ⊤ → ∀ G' : Set.Iic w →o Set.Iic w →o Set.Iic w, CertAtom G' H) →
        ReduceN G H hnb) :
    ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ G : β →o β →o β, CertAtom G H := by
  refine certAtom_of_reduceA_IH fun β _ hn G hIH => ?_
  intro ha hk2 htR hnt hno
  exfalso
  have htop : 2 < height H (⊤ : β) := by
    obtain ⟨z, hzR, hz1⟩ : ∃ z ∈ Rk G 1, 1 < height H z := by
      by_contra hc; push_neg at hc; exact hnt hc
    have hz2 := hk2 z (Rk_mono (F := G) (by norm_num) hzR)
    have hzt : z ≠ ⊤ := fun e => htR (e ▸ Rk_mono (F := G) (by norm_num) hzR)
    have := height_strictMono hn (lt_top_iff_ne_top.2 hzt); omega
  by_cases hc : ∃ w : β, w ≠ ⊤ ∧ G ⊥ ⊤ ≤ w ∧ 2 < height H w
  · obtain ⟨w, hwt, hφw, hwh, hTbw⟩ := hR β hn G hIH ha hk2 htR hnt hno hc
    exact hno (certAtom_of_envCut hn ha hk2 hφw hwh hTbw (hIH w hwt))
  · push_neg at hc
    exact hno (certAtom_of_noCut hn ha hk2 htop fun w hw hφ => hc w hw hφ)

/-- **ReduceR** (the weakest form): in W0 with no μ-fixed atom and a candidate cut, SOME raise `G'` of `G` (same row
`⊥`, atom rows of the zero fibre raised) that lies in W0 (`hk2`) has a candidate cut that is an atom cut of `G'`. -/
def ReduceR {β : Type u} [CompleteLattice β] (G : β →o β →o β) (H : ℕ) : Prop :=
  a G ⊥ = ⊥ → (∀ z ∈ Rk G 2, height H z ≤ 2) → (⊤ : β) ∉ Rk G 2 → ¬ (∀ z ∈ Rk G 1, height H z ≤ 1) →
    (¬ ∃ q ∈ Rk G 1, height H q = 1 ∧ ∃ i, height H ((G q)^[i] (⊤ : β)) ≤ 2 ∧
        (∀ j < i, 2 < height H ((G q)^[j] (⊤ : β))) ∧ G ⊥ ((G q)^[i] (⊤ : β)) = q) →
    (∃ w : β, w ≠ ⊤ ∧ G ⊥ ⊤ ≤ w ∧ 2 < height H w) →
    ∃ G' : β →o β →o β, (∀ y, G' ⊥ y = G ⊥ y) ∧ (∀ q, G ⊥ q = ⊥ → height H q = 1 → ∀ y, G q y ≤ G' q y) ∧
      (∀ z ∈ Rk G' 2, height H z ≤ 2) ∧ ∃ w : β, w ≠ ⊤ ∧ G ⊥ ⊤ ≤ w ∧ 2 < height H w ∧
      ∀ c, G ⊥ c = ⊥ → height H c = 1 → c ≤ w → ∀ y, 2 < height H y → y ≤ w → ¬ G' c y ⊓ w ≤ c

/-- **ReduceN ⟹ ReduceR** (take `G' = envN G`). -/
theorem reduceR_of_reduceN {H : ℕ} (hn : NoChain α (H + 1)) (h : ReduceN F H hn) : ReduceR F H := by
  intro ha hk2 htR hnt hno hc
  have htop : 2 < height H (⊤ : α) := by
    obtain ⟨w, -, -, hwh⟩ := hc
    exact lt_of_lt_of_le hwh ((height_strictMono hn).monotone le_top)
  obtain ⟨w, hwt, hφw, hwh, hTbw⟩ := h ha hk2 htR hnt hno hc
  exact ⟨envN hn F, envN_bot hn ha, fun q _ _ y => le_envNv q y, envN_hk2 hn ha hk2 htop, w, hwt, hφw, hwh, hTbw⟩

/-- **CertAtom ⟸ ReduceR, IH form.** -/
theorem certAtom_of_reduceR_IH {H : ℕ}
    (hR : ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ G : β →o β →o β,
      (∀ w : β, w ≠ ⊤ → ∀ G' : Set.Iic w →o Set.Iic w →o Set.Iic w, CertAtom G' H) → ReduceR G H) :
    ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ G : β →o β →o β, CertAtom G H := by
  refine certAtom_of_reduceA_IH fun β _ hn G hIH => ?_
  intro ha hk2 htR hnt hno
  exfalso
  have htop : 2 < height H (⊤ : β) := by
    obtain ⟨z, hzR, hz1⟩ : ∃ z ∈ Rk G 1, 1 < height H z := by
      by_contra hc; push_neg at hc; exact hnt hc
    have hz2 := hk2 z (Rk_mono (F := G) (by norm_num) hzR)
    have hzt : z ≠ ⊤ := fun e => htR (e ▸ Rk_mono (F := G) (by norm_num) hzR)
    have := height_strictMono hn (lt_top_iff_ne_top.2 hzt); omega
  by_cases hc : ∃ w : β, w ≠ ⊤ ∧ G ⊥ ⊤ ≤ w ∧ 2 < height H w
  · obtain ⟨G', hGb, hraise, hk2G, w, hwt, hφw, hwh, hTbw⟩ := hR β hn G hIH ha hk2 htR hnt hno hc
    exact hno (certAtom_of_raiseCut hn ha hk2 hGb hraise hk2G hφw hwh hTbw (hIH w hwt))
  · push_neg at hc
    exact hno (certAtom_of_noCut hn ha hk2 htop fun w hw hφ => hc w hw hφ)

/-! ## JLand -/

/-- The join of the rows of the zero fibre, as a monotone map. -/
noncomputable def joinZ (F : α →o α →o α) : α →o α :=
  ⟨fun y => ⨆ x ∈ {x : α | F ⊥ x = ⊥}, F x y, fun _ _ h => iSup₂_mono fun x _ => (F x).mono h⟩

open Classical in
/-- Every nonzero row raised to `joinZ F`. -/
noncomputable def jRaiseV (F : α →o α →o α) (x y : α) : α := if x = ⊥ then F ⊥ y else joinZ F y

theorem bot_le_joinZ (ha : a F ⊥ = ⊥) (y : α) : F ⊥ y ≤ joinZ F y :=
  le_iSup₂ (f := fun x (_ : x ∈ {x : α | F ⊥ x = ⊥}) => F x y) ⊥ (bot_bot_of_a ha)

/-- The raise to `joinZ` as a monotone map (needs `a(⊥) = ⊥` for `F ⊥ ≤ joinZ F`). -/
noncomputable def jRaise (ha : a F ⊥ = ⊥) : α →o α →o α :=
  ⟨fun x => ⟨jRaiseV F x, fun y y' h => by
      unfold jRaiseV; split_ifs
      · exact (F ⊥).mono h
      · exact (joinZ F).mono h⟩,
   fun x x' hxx y => by
      show jRaiseV F x y ≤ jRaiseV F x' y
      unfold jRaiseV
      by_cases hx : x = ⊥
      · rw [if_pos hx]; split_ifs
        · exact le_rfl
        · exact bot_le_joinZ ha y
      · have hx' : x' ≠ ⊥ := fun e => hx (le_bot_iff.1 (e ▸ hxx))
        rw [if_neg hx, if_neg hx']⟩

theorem jRaise_apply (ha : a F ⊥ = ⊥) (x y : α) : jRaise ha x y = jRaiseV F x y := rfl

/-- **JLand ⟹ CertAtom** (closes the frontier's JLand gap). -/
theorem certAtom_of_JLand {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    (htop : 2 < height H (⊤ : α)) (hnt : ¬ ∀ z ∈ Rk F 1, height H z ≤ 1)
    (hJ : ∃ i, height H ((joinZ F)^[i] (⊤ : α)) ≤ 2) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ 2 ∧
      (∀ j < i, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[i] (⊤ : α)) = q := by
  obtain ⟨hZT, hTa, -, hTbZ, -⟩ := w0_facts hn ha hk2 htop
  set G := jRaise ha with hG
  have hGb : ∀ y, G ⊥ y = F ⊥ y := fun y => by rw [hG, jRaise_apply]; unfold jRaiseV; rw [if_pos rfl]
  have hGx : ∀ x, x ≠ ⊥ → G x = joinZ F := fun x hx => OrderHom.ext _ _ (funext fun y => by
    rw [hG, jRaise_apply]; unfold jRaiseV; rw [if_neg hx])
  have hraise : ∀ x, F ⊥ x = ⊥ → ∀ y, F x y ≤ G x y := fun x hx y => by
    by_cases h0 : x = ⊥
    · rw [h0, hGb]
    · rw [hGx x h0]
      exact le_iSup₂ (f := fun x (_ : x ∈ {x : α | F ⊥ x = ⊥}) => F x y) x hx
  have haG := a_bot_of_rowBot hGb ha
  have hZ : ∀ z, G ⊥ z = ⊥ ↔ F ⊥ z = ⊥ := fun z => by rw [hGb]
  have htop0 : (⊤ : α) ≠ ⊥ := fun e => by rw [e, height_bot_eq_zero] at htop; omega
  have hJta : ∀ y, 2 < height H y → ¬ y ≤ joinZ F y := by
    have := (ta_iff_lands hn (F := G) ⊤).2 (by rw [hGx ⊤ htop0]; exact hJ)
    rwa [hGx ⊤ htop0] at this
  have hTaG : ∀ x, G ⊥ x = ⊥ → ∀ y, 2 < height H y → ¬ y ≤ G x y := by
    intro x _ y hy
    by_cases h0 : x = ⊥
    · rw [h0, hGb]; exact hTa ⊥ (bot_bot_of_a ha) y hy
    · rw [hGx x h0]; exact hJta y hy
  have hTbG : ∀ x, G ⊥ x = ⊥ → ∀ y, 2 < height H y → ¬ G x y ≤ x := fun x hx y hy hle =>
    hTbZ x ((hZ x).1 hx) y hy ((hraise x ((hZ x).1 hx) y).trans hle)
  obtain ⟨z, hzR, hz1⟩ : ∃ z ∈ Rk F 1, 1 < height H z := by
    by_contra hc; push_neg at hc; exact hnt hc
  have hz0 := (mem_one_iff ha).1 hzR
  have hz2 : height H z = 2 := by have := hZT z hz0; omega
  obtain ⟨hk2G, -, -⟩ := w0_of_T (F := G) hn haG (fun z hz => hZT z ((hZ z).1 hz))
    ⟨z, (hZ z).2 hz0, hz2⟩ htop hTaG hTbG
  obtain ⟨i, hi, hmin⟩ := exists_first_low (F := G) (x := ⊤) (by rw [hGx ⊤ htop0]; exact hJ)
  have hGfix := certAtom_of_topRow (F := G) hn haG hk2G htop (x := ⊤) (fun _ _ _ => le_top) hi hmin
  exact fixed_of_raise hn ha hk2 hGb (fun q hq _ y => hraise q hq y) hGfix

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.fixed_of_raise
#print axioms Mordor.OrbitHeight.certAtom_of_raiseCut
#print axioms Mordor.OrbitHeight.envN_hk2
#print axioms Mordor.OrbitHeight.certAtom_of_envCut
#print axioms Mordor.OrbitHeight.reduceN_of_reduceAc
#print axioms Mordor.OrbitHeight.certAtom_of_reduceN_IH
#print axioms Mordor.OrbitHeight.reduceR_of_reduceN
#print axioms Mordor.OrbitHeight.certAtom_of_reduceR_IH
#print axioms Mordor.OrbitHeight.certAtom_of_JLand
