import Mordor.TripleCell
import Mathlib.Data.ZMod.Basic

/-!
# PointerCycle: pointer propagation around a depth-2 cycle (§34.3z³⁷³, from brief run 47)

Setting of `TightCycle.lean` / `EdgePolygon.lean`: `φ = F t` for the meet `t` of a cycle, `T` the least `φ`-prefixed
element above all cycle lines, `D = φ T ⊔ t`. "`z` is dominated by `z'`" means `z ≤ φ T ⊔ z'`.

* `closing_at`: the closing step of `noClosedCycleK_upI` for ANY `φ`-closed `c ≤ T` (not only `c = s`): if every
  line lies below `φ T ⊔ c` then `T ≤ c`.
* `dom_trans`: domination is transitive.
* `le_of_two_points`: a height-`k` element containing two distinct height-`(k−1)` elements below `D` is below `D`.
* `edge_le_of_nonflat`: a non-flat line (`φ l ≰ t`) through two closed rows puts their meet (height `k − 1`) below
  `φ T ⊔ t` (`line_image_le_edge`). So every PEAK line of the pointer argument is flat.
* `arrow_of_psi`: the arrow of `lineStep_point` for general `φ`: a hinge column `w ≤ T` with `φ w ≤ L₀` whose point
  `ψ = φ w ⊔ s` is not below a height-`k` point `p ≤ L₀` (`s ≤ p`) gives `L₀ ≤ φ T ⊔ p`.
* `hingeK_gen_w`: `hingeK_gen` exposing its column `w` (needed to feed `arrow_of_psi`).
* `cycle_pointer`: on `ZMod m`, a nonempty set closed under neighbour pointers with no mutual pair ("peak") is the
  whole cycle with all pointers in one direction.
* `all_dom_fwd`: a one-directional domination around the cycle makes every row dominated by every row.
* `pointer_closing`: the order skeleton of the pointer argument: rows `z i` (closed, below `T`), lines below
  `z i ⊔ z (i+1)`, a closed `c ≤ T`; every row not dominated by `c` has a pointer (forward `f i` or backward `b i`,
  each a domination), and no peak has both rows undominated by `c`. Then `T ≤ c`.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α]

/-- **Generalized closing.** -/
theorem closing_at {ι : Type*} {φ : α →o α} (L : ι → α) {T c : α} (hTp : φ T ≤ T)
    (hTmin : ∀ E, (∀ i, L i ≤ E) → φ E ≤ E → T ≤ E)
    (hL : ∀ i, L i ≤ φ T ⊔ c) (hcT : c ≤ T) (hc : ∀ A, A ≤ φ A ⊔ c → A ≤ c) : T ≤ c := by
  have hE : φ T ⊔ c ≤ T := sup_le hTp hcT
  have hpre : φ (φ T ⊔ c) ≤ φ T ⊔ c := (φ.mono hE).trans le_sup_left
  exact hc T (hTmin _ hL hpre)

/-- Domination is transitive. -/
theorem dom_trans {a b c d : α} (h1 : a ≤ d ⊔ b) (h2 : b ≤ d ⊔ c) : a ≤ d ⊔ c :=
  h1.trans (sup_le le_sup_left h2)

/-- Two distinct height-`(k−1)` points below `D` under a height-`k` element put it below `D`. -/
theorem le_of_two_points {H k : ℕ} (hn : NoChain α (H + 1)) {a b z D : α}
    (ha : height H a + 1 = k) (hb : height H b + 1 = k) (hz : height H z = k) (hab : a ≠ b)
    (haz : a ≤ z) (hbz : b ≤ z) (haD : a ≤ D) (hbD : b ≤ D) : z ≤ D := by
  have hba : ¬ b ≤ a := fun h => hab (eq_of_le_of_height_ge hn h (by omega)).symm
  have hlt : a < a ⊔ b := lt_of_le_of_ne le_sup_left (fun e => hba (le_sup_right.trans e.symm.le))
  have h1 := height_strictMono hn hlt
  have e : a ⊔ b = z := eq_of_le_of_height_ge hn (sup_le haz hbz) (by omega)
  rw [← e]; exact sup_le haD hbD

/-- **Non-flat lines put their edge meet below `φ T ⊔ t`.** -/
theorem edge_le_of_nonflat {H k : ℕ} (hn : NoChain α (H + 1)) {φ : α →o α} {c c' l t T : α}
    (hc : height H c = k) (hc' : height H c' = k) (hl : height H l = k + 1) (hcl : c ≤ l) (hc'l : c' ≤ l)
    (hpre : φ l ≤ l) (hcc : ∀ A, A ≤ φ A ⊔ c → A ≤ c) (hcc' : ∀ A, A ≤ φ A ⊔ c' → A ≤ c')
    (ht : height H t + 2 = k) (hte : t ≤ c ⊓ c') (he : height H (c ⊓ c') + 1 = k)
    (hlT : l ≤ T) (hflat : ¬ φ l ≤ t) : c ⊓ c' ≤ φ T ⊔ t := by
  have h1 : φ l ≤ c ⊓ c' := line_image_le_edge hn hc hc' hl hcl hc'l hpre hcc hcc'
  have hlt : t < φ l ⊔ t := lt_of_le_of_ne le_sup_right (fun e => hflat (le_sup_left.trans e.symm.le))
  have h2 := height_strictMono hn hlt
  have e : φ l ⊔ t = c ⊓ c' := eq_of_le_of_height_ge hn (sup_le h1 hte) (by omega)
  rw [← e]; exact sup_le_sup_right (φ.mono hlT) t

/-- **Arrow** (general `φ`). -/
theorem arrow_of_psi {H k : ℕ} (hn : NoChain α (H + 1)) {φ : α →o α} {s L₀ T w p : α}
    (h₀ : height H L₀ = k + 1) (hwT : w ≤ T) (hφw : φ w ≤ L₀) (hp : height H p = k) (hsp : s ≤ p)
    (hpL : p ≤ L₀) (hnp : ¬ φ w ⊔ s ≤ p) : L₀ ≤ φ T ⊔ p := by
  have hnp' : ¬ φ w ≤ p := fun h => hnp (sup_le h hsp)
  have hlt : p < φ w ⊔ p := lt_of_le_of_ne le_sup_right (fun e => hnp' (le_sup_left.trans e.symm.le))
  have h1 := height_strictMono hn hlt
  have e : φ w ⊔ p = L₀ := eq_of_le_of_height_ge hn (sup_le hφw hpL) (by omega)
  rw [← e]; exact sup_le_sup_right (φ.mono hwT) p

/-- **Row dichotomy** (the hinge-specific glue). A cycle row `z` (height `k`) between its lines `La` (through the
previous row `zp ≠ z`) and `Lb` (through the next row `zn ≠ z`), with one hinge column on each line (`wa ≤ T`,
`φ wa ≤ La`, `ψa = φ wa ⊔ t ∈ (t, z]`; likewise `wb`), and NO TRIPLE at `z` (`zp ⊓ z ≠ z ⊓ zn`): `z` is a D-row
(`z ≤ φ T ⊔ t`) or is dominated by a neighbour. -/
theorem row_pointer {H k : ℕ} (hn : NoChain α (H + 1)) {φ : α →o α} {t z zp zn La Lb wa wb T : α}
    (hz : height H z = k) (hzp : height H zp = k) (hzn : height H zn = k) (hpz : zp ≠ z) (hnz : zn ≠ z)
    (hLa : height H La = k + 1) (hLb : height H Lb = k + 1)
    (hzLa : z ≤ La) (hzpLa : zp ≤ La) (hzLb : z ≤ Lb) (hznLb : zn ≤ Lb)
    (ht : height H t + 2 = k) (htzp : t ≤ zp) (htzn : t ≤ zn)
    (hwaT : wa ≤ T) (hφa : φ wa ≤ La) (hψa : t < φ wa ⊔ t) (hψaz : φ wa ⊔ t ≤ z)
    (hwbT : wb ≤ T) (hφb : φ wb ≤ Lb) (hψb : t < φ wb ⊔ t) (hψbz : φ wb ⊔ t ≤ z)
    (hem : zp ⊓ z ≠ z ⊓ zn) :
    z ≤ φ T ⊔ t ∨ z ≤ φ T ⊔ zp ∨ z ≤ φ T ⊔ zn := by
  have haD : φ wa ⊔ t ≤ φ T ⊔ t := sup_le_sup_right (φ.mono hwaT) t
  have hbD : φ wb ⊔ t ≤ φ T ⊔ t := sup_le_sup_right (φ.mono hwbT) t
  have ha1 := height_strictMono hn hψa
  have hb1 := height_strictMono hn hψb
  have ha2 := (height_strictMono hn).monotone hψaz
  have hb2 := (height_strictMono hn).monotone hψbz
  by_cases hak : height H (φ wa ⊔ t) = k
  · left; have e := eq_of_le_of_height_ge hn hψaz (by omega); exact e ▸ haD
  by_cases hbk : height H (φ wb ⊔ t) = k
  · left; have e := eq_of_le_of_height_ge hn hψbz (by omega); exact e ▸ hbD
  by_cases hab : φ wa ⊔ t = φ wb ⊔ t
  swap
  · left; exact le_of_two_points hn (by omega) (by omega) hz hab hψaz hψbz haD hbD
  -- the two edge meets lie strictly below `z`
  have hlt_a : zp ⊓ z < z := lt_of_le_of_ne inf_le_right (fun e => hpz
    (eq_of_le_of_height_ge hn (e ▸ inf_le_left : z ≤ zp) (by omega)).symm)
  have hlt_b : z ⊓ zn < z := lt_of_le_of_ne inf_le_left (fun e => hnz
    (eq_of_le_of_height_ge hn (e ▸ inf_le_right : z ≤ zn) (by omega)).symm)
  have hha := height_strictMono hn hlt_a
  have hhb := height_strictMono hn hlt_b
  by_cases hpa : φ wa ⊔ t ≤ zp
  · -- `ψ` is the edge meet `zp ⊓ z`, hence not the other one, hence not below `zn`
    have e1 : φ wa ⊔ t = zp ⊓ z := eq_of_le_of_height_ge hn (le_inf hpa hψaz) (by omega)
    right; right
    have hnb : ¬ φ wb ⊔ t ≤ zn := by
      intro hle
      have e2 : φ wb ⊔ t = z ⊓ zn := eq_of_le_of_height_ge hn (le_inf hψbz hle) (by omega)
      exact hem (e1.symm.trans (hab.trans e2))
    exact (arrow_of_psi hn hLb hwbT hφb hzn htzn hznLb hnb).trans' hzLb
  · right; left
    exact (arrow_of_psi hn hLa hwaT hφa hzp htzp hzpLa hpa).trans' hzLa

variable {F : α →o α →o α}

/-- `hingeK_gen` exposing its column `w`: `L₀ ≤ w ≤ T`, `w` high, `F s w ≤ L₀`, and `ψ = F s w ⊔ s` lies in `(s, b]`. -/
theorem hingeK_gen_w {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ L₁ b : α}
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → ¬ F s B ≤ s)
    (hc₀ : ∀ A, A ≤ F s A ⊔ L₀ → A ≤ L₀) (hc₁ : ∀ A, A ≤ F s A ⊔ L₁ → A ≤ L₁)
    (h₀ : height H L₀ = k + 1) (h₁ : height H L₁ ≤ k + 1) (hb : height H b = k) (hsb : s ≤ b)
    (hb₀ : b ≤ L₀) (hb₁ : b ≤ L₁) (h10 : ¬ L₁ ≤ L₀)
    {T : α} (hT₀ : L₀ ≤ T) (hT₁ : L₁ ≤ T) (hTp : F s T ≤ T) :
    ∃ w, L₀ ≤ w ∧ w ≤ T ∧ k + 1 < height H w ∧ F s w ≤ L₀ ∧ s < F s w ⊔ s ∧ F s w ⊔ s ≤ b := by
  classical
  have h01 : ¬ L₀ ≤ L₁ := fun h => h10 (le_of_eq (eq_of_le_of_height_ge hn h (by omega)).symm)
  let S : Set α := {T | L₀ ≤ T ∧ L₁ ≤ T ∧ F s T ≤ T}
  have hTS : ∀ E ∈ S, sInf S ≤ E := fun E hE => sInf_le hE
  have hL₀U : L₀ ≤ sInf S := le_sInf fun E hE => hE.1
  have hL₁U : L₁ ≤ sInf S := le_sInf fun E hE => hE.2.1
  have hφU : F s (sInf S) ≤ sInf S := le_sInf fun E hE => ((F s).mono (hTS E hE)).trans hE.2.2
  set U := sInf S with hUdef
  have hUT : U ≤ T := hTS T ⟨hT₀, hT₁, hTp⟩
  have step1 : L₀ ≤ F s U ⊔ L₁ → False := by
    intro h
    have hle : F s U ⊔ L₁ ≤ U := sup_le hφU hL₁U
    have hE : F s U ⊔ L₁ ∈ S := ⟨h, le_sup_right, ((F s).mono hle).trans le_sup_left⟩
    exact h01 (hL₀U.trans (hc₁ U (hTS _ hE)))
  have hL₀lt : L₀ < U := lt_of_le_of_ne hL₀U (fun e => h10 (e ▸ hL₁U))
  have hUh : k + 1 < height H U := by have := height_strictMono hn hL₀lt; omega
  have hex : ∃ n, ∃ w, L₀ ≤ w ∧ w ≤ U ∧ F s w ⊔ L₀ ≤ w ∧ k + 1 < height H w ∧ height H w = n :=
    ⟨_, U, hL₀U, le_rfl, sup_le hφU hL₀U, hUh, rfl⟩
  obtain ⟨w, hw1, hwU, hwp, hwh, hwn⟩ := Nat.find_spec hex
  have hvlow : height H (F s w ⊔ L₀) ≤ k + 1 := by
    by_contra hvh
    push_neg at hvh
    by_cases heq : F s w ⊔ L₀ = w
    · have := hc₀ w (le_of_eq heq.symm)
      have := (height_strictMono hn).monotone this; omega
    · have hlt := height_strictMono hn (lt_of_le_of_ne hwp heq)
      have hvp : F s (F s w ⊔ L₀) ⊔ L₀ ≤ F s w ⊔ L₀ :=
        sup_le (((F s).mono hwp).trans le_sup_left) le_sup_right
      have := Nat.find_min' hex ⟨F s w ⊔ L₀, le_sup_right, hwp.trans hwU, hvp, hvh, rfl⟩
      omega
  have hvL : L₀ = F s w ⊔ L₀ := eq_of_le_of_height_ge hn le_sup_right (by rw [h₀]; exact hvlow)
  have hφw : F s w ≤ L₀ := hvL ▸ le_sup_left
  have hφws : ¬ F s w ≤ s := hne w hwh hw1
  have hφwU : F s w ≤ F s U := (F s).mono hwU
  set ψ := F s w ⊔ s with hψ
  have hsψ : s < ψ := lt_of_le_of_ne le_sup_right (fun e => hφws (le_sup_left.trans e.symm.le))
  have hψL : ψ ≤ L₀ := sup_le hφw (hsb.trans hb₀)
  have hψU : ψ ≤ F s U ⊔ s := sup_le_sup_right hφwU s
  have hsL₁ : s ≤ L₁ := hsb.trans hb₁
  have hψb : ψ ≤ b := by
    by_contra hnb
    have hblt : b < ψ ⊔ b := lt_of_le_of_ne le_sup_right (fun e => hnb (e ▸ le_sup_left))
    have hle : ψ ⊔ b ≤ L₀ := sup_le hψL hb₀
    have e : ψ ⊔ b = L₀ := eq_of_le_of_height_ge hn hle (by have := height_strictMono hn hblt; omega)
    exact step1 (e ▸ sup_le (hψU.trans (sup_le le_sup_left (hsL₁.trans le_sup_right))) (hb₁.trans le_sup_right))
  exact ⟨w, hw1, hwU.trans hUT, hwh, hφw, hsψ, hψb⟩

/-- **Cycle pointer lemma** (pure combinatorics on `ZMod m`). -/
theorem cycle_pointer {m : ℕ} [NeZero m] (S : Set (ZMod m)) (f b : ZMod m → Prop)
    (hptr : ∀ i ∈ S, (f i ∧ i + 1 ∈ S) ∨ (b i ∧ i - 1 ∈ S))
    (hnopeak : ∀ i, i ∈ S → i + 1 ∈ S → f i → b (i + 1) → False)
    (hne : S.Nonempty) : (∀ i, i ∈ S ∧ f i ∧ i + 1 ∈ S) ∨ (∀ i, i ∈ S ∧ b i ∧ i - 1 ∈ S) := by
  obtain ⟨i₀, hi₀⟩ := hne
  rcases hptr i₀ hi₀ with ⟨hf0, hS1⟩ | ⟨hb0, hS1⟩
  · left
    have key : ∀ n : ℕ, (i₀ + n) ∈ S ∧ f (i₀ + n) ∧ (i₀ + n + 1) ∈ S := by
      intro n
      induction n with
      | zero => simpa using ⟨hi₀, hf0, hS1⟩
      | succ n ih =>
        obtain ⟨hjS, hfj, hj1S⟩ := ih
        have e : (i₀ + ((n + 1 : ℕ) : ZMod m)) = i₀ + n + 1 := by push_cast; ring
        rw [e]
        rcases hptr _ hj1S with ⟨hf1, hS2⟩ | ⟨hb1, -⟩
        · exact ⟨hj1S, hf1, hS2⟩
        · exact (hnopeak _ hjS hj1S hfj hb1).elim
    intro i
    have := key (i - i₀).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  · right
    have key : ∀ n : ℕ, (i₀ - n) ∈ S ∧ b (i₀ - n) ∧ (i₀ - n - 1) ∈ S := by
      intro n
      induction n with
      | zero => simpa using ⟨hi₀, hb0, hS1⟩
      | succ n ih =>
        obtain ⟨hjS, hbj, hj1S⟩ := ih
        have e : (i₀ - ((n + 1 : ℕ) : ZMod m)) = i₀ - n - 1 := by push_cast; ring
        rw [e]
        rcases hptr _ hj1S with ⟨hf1, -⟩ | ⟨hb1, hS2⟩
        · have e2 : i₀ - (n : ZMod m) - 1 + 1 = i₀ - n := by ring
          exact (hnopeak _ hj1S (by rw [e2]; exact hjS) hf1 (by rw [e2]; exact hbj)).elim
        · exact ⟨hj1S, hb1, hS2⟩
    intro i
    have := key (i₀ - i).val
    rwa [ZMod.natCast_zmod_val, sub_sub_cancel] at this

/-- A one-directional domination around the cycle: every row is dominated by every row. -/
theorem all_dom_fwd {m : ℕ} [NeZero m] (z : ZMod m → α) (d : α) (hstep : ∀ i, z i ≤ d ⊔ z (i + 1)) :
    ∀ i j, z i ≤ d ⊔ z j := by
  have key : ∀ i (n : ℕ), z i ≤ d ⊔ z (i + n) := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : (i + ((n + 1 : ℕ) : ZMod m)) = i + n + 1 := by push_cast; ring
      rw [e]; exact dom_trans ih (hstep _)
  intro i j
  have := key i (j - i).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- **Pointer closing** (order skeleton of the pointer argument). -/
theorem pointer_closing {m : ℕ} [NeZero m] {φ : α →o α} (z L : ZMod m → α) {T c : α}
    (hTp : φ T ≤ T) (hTmin : ∀ E, (∀ i, L i ≤ E) → φ E ≤ E → T ≤ E)
    (hLz : ∀ i, L i ≤ z i ⊔ z (i + 1)) (hcT : c ≤ T) (hc : ∀ A, A ≤ φ A ⊔ c → A ≤ c)
    (hzT : ∀ i, z i ≤ T) (hzc : ∀ i, ∀ A, A ≤ φ A ⊔ z i → A ≤ z i) (hTz : ∀ i, ¬ T ≤ z i)
    (f b : ZMod m → Prop) (hf : ∀ i, f i → z i ≤ φ T ⊔ z (i + 1)) (hb : ∀ i, b i → z i ≤ φ T ⊔ z (i - 1))
    (hptr : ∀ i, ¬ z i ≤ φ T ⊔ c → f i ∨ b i)
    (hpeak : ∀ i, ¬ z i ≤ φ T ⊔ c → ¬ z (i + 1) ≤ φ T ⊔ c → f i → b (i + 1) → False) : T ≤ c := by
  classical
  by_cases hS : ∃ i, ¬ z i ≤ φ T ⊔ c
  · exfalso
    let S : Set (ZMod m) := {i | ¬ z i ≤ φ T ⊔ c}
    have hptrS : ∀ i ∈ S, (f i ∧ i + 1 ∈ S) ∨ (b i ∧ i - 1 ∈ S) := by
      intro i hi
      rcases hptr i hi with h | h
      · left; exact ⟨h, fun h1 => hi (dom_trans (hf i h) h1)⟩
      · right; exact ⟨h, fun h1 => hi (dom_trans (hb i h) h1)⟩
    rcases cycle_pointer S f b hptrS (fun i hi hi1 hfi hbi => hpeak i hi hi1 hfi hbi) hS with hall | hall
    · have hd := all_dom_fwd z (φ T) (fun i => hf i (hall i).2.1)
      have := closing_at (φ := φ) L hTp hTmin
        (fun i => (hLz i).trans (sup_le (hd i 0) (hd (i + 1) 0))) (hzT 0) (hzc 0)
      exact hTz 0 this
    · have hd := all_dom_fwd (fun i => z (-i)) (φ T) (fun i => by
        have := hb (-i) (hall (-i)).2.1
        show z (-i) ≤ φ T ⊔ z (-(i + 1))
        rw [show -(i + 1) = -i - 1 by ring]; exact this)
      have hd' : ∀ i j, z i ≤ φ T ⊔ z j := fun i j => by simpa using hd (-i) (-j)
      have := closing_at (φ := φ) L hTp hTmin
        (fun i => (hLz i).trans (sup_le (hd' i 0) (hd' (i + 1) 0))) (hzT 0) (hzc 0)
      exact hTz 0 this
  · push_neg at hS
    exact closing_at (φ := φ) L hTp hTmin (fun i => (hLz i).trans (sup_le (hS i) (hS (i + 1)))) hcT hc


/-- **PointerForm** (assembly of the pointer argument, §34.3z³⁷³). A cyclic family of height-`k` rows `z i` with
height-`(k+1)` lines `L i ⊇ z i, z (i+1)` (adjacent rows and lines distinct), all above `t` of height `k − 2`, lines and
rows `F t`-closed, LH (`hne`: no high column above a line with `F t B ≤ t`), no triple, and `T` the least `F t`-prefixed
element above the lines. Then for every closed `c` with `t ≤ c ≤ T` and `T ≰ c`, some adjacent pair of rows, neither
dominated by `c`, dominates each other (`z ≤ F t T ⊔ z'`): a **peak**. -/
theorem pointerForm {H k m : ℕ} [NeZero m] (hn : NoChain α (H + 1)) {t T : α} (z L : ZMod m → α)
    (hz : ∀ i, height H (z i) = k) (hL : ∀ i, height H (L i) = k + 1)
    (hzL : ∀ i, z i ≤ L i) (hzL' : ∀ i, z (i + 1) ≤ L i)
    (hzne : ∀ i, z i ≠ z (i + 1)) (hLne : ∀ i, L i ≠ L (i + 1))
    (ht : height H t + 2 = k) (htz : ∀ i, t ≤ z i)
    (hcl : ∀ i A, A ≤ F t A ⊔ L i → A ≤ L i) (hzc : ∀ i A, A ≤ F t A ⊔ z i → A ≤ z i)
    (hne : ∀ i B, k + 1 < height H B → L i ≤ B → ¬ F t B ≤ t)
    (htri : ∀ i, z i ⊓ z (i + 1) ≠ z (i + 1) ⊓ z (i + 2))
    (hLT : ∀ i, L i ≤ T) (hTp : F t T ≤ T) (hTmin : ∀ E, (∀ i, L i ≤ E) → F t E ≤ E → T ≤ E)
    {c : α} (htc : t ≤ c) (hcT : c ≤ T) (hc : ∀ A, A ≤ F t A ⊔ c → A ≤ c) (hTc : ¬ T ≤ c) :
    ∃ i, ¬ z i ≤ F t T ⊔ c ∧ ¬ z (i + 1) ≤ F t T ⊔ c ∧
      z i ≤ F t T ⊔ z (i + 1) ∧ z (i + 1) ≤ F t T ⊔ z i := by
  by_contra hno
  push_neg at hno
  apply hTc
  have hzL1 : ∀ i, z i ≤ L (i - 1) := fun i => by simpa using hzL' (i - 1)
  have hLz : ∀ i, L i ≤ z i ⊔ z (i + 1) := by
    intro i
    have hnle : ¬ z (i + 1) ≤ z i := fun h =>
      hzne i (eq_of_le_of_height_ge hn h (by rw [hz, hz])).symm
    have hlt : z i < z i ⊔ z (i + 1) :=
      lt_of_le_of_ne le_sup_left (fun e => hnle (le_sup_right.trans e.symm.le))
    have h1 := height_strictMono hn hlt
    have h2 := hz i
    have h3 := hL i
    exact (eq_of_le_of_height_ge hn (sup_le (hzL i) (hzL' i)) (by omega)).symm.le
  have hTz : ∀ i, ¬ T ≤ z i := by
    intro i h
    have := (height_strictMono hn).monotone ((hLT i).trans h)
    have h2 := hz i; have h3 := hL i; omega
  refine pointer_closing (φ := F t) z L hTp hTmin hLz hcT hc (fun i => (hzL i).trans (hLT i)) hzc hTz
    (fun i => z i ≤ F t T ⊔ z (i + 1)) (fun i => z i ≤ F t T ⊔ z (i - 1)) (fun i h => h) (fun i h => h)
    ?_ ?_
  · intro i hic
    have hLL : ∀ j, ¬ L (j + 1) ≤ L j := fun j h =>
      hLne j (eq_of_le_of_height_ge hn h (by rw [hL, hL])).symm
    have h10a : ¬ L i ≤ L (i - 1) := by simpa using hLL (i - 1)
    have h10b : ¬ L (i - 1) ≤ L i := fun h =>
      hLne (i - 1) (by simpa using (eq_of_le_of_height_ge hn h (by rw [hL, hL])))
    obtain ⟨wa, -, hwaT, -, hφa, hψa, hψaz⟩ := hingeK_gen_w (F := F) hn (s := t) (hne (i - 1)) (hcl (i - 1))
      (hcl i) (hL (i - 1)) (hL i).le (hz i) (htz i) (hzL1 i) (hzL i) h10a (hLT _) (hLT _) hTp
    obtain ⟨wb, -, hwbT, -, hφb, hψb, hψbz⟩ := hingeK_gen_w (F := F) hn (s := t) (hne i) (hcl i)
      (hcl (i - 1)) (hL i) (hL (i - 1)).le (hz i) (htz i) (hzL i) (hzL1 i) h10b (hLT _) (hLT _) hTp
    have hpz : z (i - 1) ≠ z i := by simpa using hzne (i - 1)
    have hem : z (i - 1) ⊓ z i ≠ z i ⊓ z (i + 1) := by
      have := htri (i - 1)
      rwa [show i - 1 + 1 = i by ring, show i - 1 + 2 = i + 1 by ring] at this
    rcases row_pointer hn (hz i) (hz (i - 1)) (hz (i + 1)) hpz (hzne i).symm (hL (i - 1)) (hL i)
      (hzL1 i) (hzL (i - 1)) (hzL i) (hzL' i) ht (htz _) (htz _) hwaT hφa hψa hψaz hwbT hφb hψb hψbz hem
      with h | h | h
    · exact (hic (h.trans (sup_le_sup_left htc _))).elim
    · exact Or.inr h
    · exact Or.inl h
  · intro i h1 h2 hf hb
    exact hno i h1 h2 hf (by simpa using hb)

/-- **Two disjoint peaks.** Under the hypotheses of `pointerForm` (and `t` closed), every triple-free LH cycle has two
peaks `l`, `j` (adjacent rows not below `D = F t T ⊔ t`, dominating each other) on disjoint row pairs. -/
theorem twoPeaks {H k m : ℕ} [NeZero m] (hn : NoChain α (H + 1)) {t T : α} (z L : ZMod m → α)
    (hz : ∀ i, height H (z i) = k) (hL : ∀ i, height H (L i) = k + 1)
    (hzL : ∀ i, z i ≤ L i) (hzL' : ∀ i, z (i + 1) ≤ L i)
    (hzne : ∀ i, z i ≠ z (i + 1)) (hLne : ∀ i, L i ≠ L (i + 1))
    (ht : height H t + 2 = k) (htz : ∀ i, t ≤ z i) (htc : ∀ A, A ≤ F t A ⊔ t → A ≤ t)
    (hcl : ∀ i A, A ≤ F t A ⊔ L i → A ≤ L i) (hzc : ∀ i A, A ≤ F t A ⊔ z i → A ≤ z i)
    (hne : ∀ i B, k + 1 < height H B → L i ≤ B → ¬ F t B ≤ t)
    (htri : ∀ i, z i ⊓ z (i + 1) ≠ z (i + 1) ⊓ z (i + 2))
    (hLT : ∀ i, L i ≤ T) (hTp : F t T ≤ T) (hTmin : ∀ E, (∀ i, L i ≤ E) → F t E ≤ E → T ≤ E) :
    ∃ l j, (¬ z l ≤ F t T ⊔ t ∧ ¬ z (l + 1) ≤ F t T ⊔ t ∧
        z l ≤ F t T ⊔ z (l + 1) ∧ z (l + 1) ≤ F t T ⊔ z l) ∧
      (¬ z j ≤ F t T ⊔ t ∧ ¬ z (j + 1) ≤ F t T ⊔ t ∧
        z j ≤ F t T ⊔ z (j + 1) ∧ z (j + 1) ≤ F t T ⊔ z j) ∧
      j ≠ l ∧ j ≠ l + 1 ∧ j + 1 ≠ l := by
  have hzT : ∀ i, z i ≤ T := fun i => (hzL i).trans (hLT i)
  have hTz : ∀ i, ¬ T ≤ z i := by
    intro i h
    have := (height_strictMono hn).monotone ((hLT i).trans h)
    have h2 := hz i; have h3 := hL i; omega
  have hTt : ¬ T ≤ t := fun h => hTz 0 (h.trans (htz 0))
  obtain ⟨l, hl1, hl2, hl3, hl4⟩ := pointerForm hn z L hz hL hzL hzL' hzne hLne ht htz hcl hzc hne htri
    hLT hTp hTmin le_rfl ((htz 0).trans (hzT 0)) htc hTt
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := pointerForm hn z L hz hL hzL hzL' hzne hLne ht htz hcl hzc hne htri
    hLT hTp hTmin (htz l) (hzT l) (hzc l) (hTz l)
  have hmono : ∀ x, ¬ x ≤ F t T ⊔ z l → ¬ x ≤ F t T ⊔ t :=
    fun x h h' => h (h'.trans (sup_le_sup_left (htz l) _))
  refine ⟨l, j, ⟨hl1, hl2, hl3, hl4⟩, ⟨hmono _ hj1, hmono _ hj2, hj3, hj4⟩, ?_, ?_, ?_⟩
  · rintro rfl; exact hj1 le_sup_right
  · rintro rfl; exact hj1 hl4
  · intro e; rw [e] at hj2; exact hj2 le_sup_right

/-- **LineGap from at most one peak** (normal form of LineGap). If any two peaks of a triple-free LH cycle overlap,
the cycle does not exist. -/
theorem lineGap_of_onePeak {H k m : ℕ} [NeZero m] (hn : NoChain α (H + 1)) {t T : α} (z L : ZMod m → α)
    (hz : ∀ i, height H (z i) = k) (hL : ∀ i, height H (L i) = k + 1)
    (hzL : ∀ i, z i ≤ L i) (hzL' : ∀ i, z (i + 1) ≤ L i)
    (hzne : ∀ i, z i ≠ z (i + 1)) (hLne : ∀ i, L i ≠ L (i + 1))
    (ht : height H t + 2 = k) (htz : ∀ i, t ≤ z i) (htc : ∀ A, A ≤ F t A ⊔ t → A ≤ t)
    (hcl : ∀ i A, A ≤ F t A ⊔ L i → A ≤ L i) (hzc : ∀ i A, A ≤ F t A ⊔ z i → A ≤ z i)
    (hne : ∀ i B, k + 1 < height H B → L i ≤ B → ¬ F t B ≤ t)
    (htri : ∀ i, z i ⊓ z (i + 1) ≠ z (i + 1) ⊓ z (i + 2))
    (hLT : ∀ i, L i ≤ T) (hTp : F t T ≤ T) (hTmin : ∀ E, (∀ i, L i ≤ E) → F t E ≤ E → T ≤ E)
    (hone : ∀ l j, (¬ z l ≤ F t T ⊔ t ∧ ¬ z (l + 1) ≤ F t T ⊔ t ∧
        z l ≤ F t T ⊔ z (l + 1) ∧ z (l + 1) ≤ F t T ⊔ z l) →
      (¬ z j ≤ F t T ⊔ t ∧ ¬ z (j + 1) ≤ F t T ⊔ t ∧
        z j ≤ F t T ⊔ z (j + 1) ∧ z (j + 1) ≤ F t T ⊔ z j) → j = l ∨ j = l + 1 ∨ j + 1 = l) : False := by
  obtain ⟨l, j, hl, hj, h1, h2, h3⟩ := twoPeaks hn z L hz hL hzL hzL' hzne hLne ht htz htc hcl hzc hne htri
    hLT hTp hTmin
  rcases hone l j hl hj with e | e | e
  · exact h1 e
  · exact h2 e
  · exact h3 e


/-- **Row dichotomy, hinge form.** As `row_pointer`, but naming the pointer by its hinge point: a non-D row with no
triple has a hinge point not below its previous row (column `wa` on `La`) or not below its next row (column `wb` on
`Lb`). -/
theorem row_hinge {H k : ℕ} (hn : NoChain α (H + 1)) {φ : α →o α} {t z zp zn wa wb T : α}
    (hz : height H z = k) (hzp : height H zp = k) (hzn : height H zn = k) (hpz : zp ≠ z) (hnz : zn ≠ z)
    (ht : height H t + 2 = k)
    (hwaT : wa ≤ T) (hψa : t < φ wa ⊔ t) (hψaz : φ wa ⊔ t ≤ z)
    (hwbT : wb ≤ T) (hψb : t < φ wb ⊔ t) (hψbz : φ wb ⊔ t ≤ z)
    (hem : zp ⊓ z ≠ z ⊓ zn) :
    z ≤ φ T ⊔ t ∨ ¬ φ wa ⊔ t ≤ zp ∨ ¬ φ wb ⊔ t ≤ zn := by
  have haD : φ wa ⊔ t ≤ φ T ⊔ t := sup_le_sup_right (φ.mono hwaT) t
  have hbD : φ wb ⊔ t ≤ φ T ⊔ t := sup_le_sup_right (φ.mono hwbT) t
  have ha1 := height_strictMono hn hψa
  have hb1 := height_strictMono hn hψb
  have ha2 := (height_strictMono hn).monotone hψaz
  have hb2 := (height_strictMono hn).monotone hψbz
  by_cases hak : height H (φ wa ⊔ t) = k
  · left; have e := eq_of_le_of_height_ge hn hψaz (by omega); exact e ▸ haD
  by_cases hbk : height H (φ wb ⊔ t) = k
  · left; have e := eq_of_le_of_height_ge hn hψbz (by omega); exact e ▸ hbD
  by_cases hab : φ wa ⊔ t = φ wb ⊔ t
  swap
  · left; exact le_of_two_points hn (by omega) (by omega) hz hab hψaz hψbz haD hbD
  have hlt_a : zp ⊓ z < z := lt_of_le_of_ne inf_le_right (fun e => hpz
    (eq_of_le_of_height_ge hn (e ▸ inf_le_left : z ≤ zp) (by omega)).symm)
  have hlt_b : z ⊓ zn < z := lt_of_le_of_ne inf_le_left (fun e => hnz
    (eq_of_le_of_height_ge hn (e ▸ inf_le_right : z ≤ zn) (by omega)).symm)
  have hha := height_strictMono hn hlt_a
  have hhb := height_strictMono hn hlt_b
  by_cases hpa : φ wa ⊔ t ≤ zp
  · have e1 : φ wa ⊔ t = zp ⊓ z := eq_of_le_of_height_ge hn (le_inf hpa hψaz) (by omega)
    right; right
    intro hle
    have e2 : φ wb ⊔ t = z ⊓ zn := eq_of_le_of_height_ge hn (le_inf hψbz hle) (by omega)
    exact hem (e1.symm.trans (hab.trans e2))
  · right; left; exact hpa

/-- **A hinge column on every line** (§34.3z³⁷⁴). On a line `L₀` through two closed height-`k` rows `b, b'` above `t`,
paired with a second line `L₁ ∌` (`¬ L₁ ≤ L₀`) through `b`: if `L₀` is non-flat (`F t L₀ ≰ t`) the line itself is a
column (its image lies below the edge meet `b ⊓ b'`, `line_image_le_edge`), so HT is needed only when `L₀` is flat. -/
theorem lineColumn {H k : ℕ} (hn : NoChain α (H + 1)) {t T L₀ L₁ b b' : α}
    (hne : F t L₀ ≤ t → ∀ B, k + 1 < height H B → L₀ ≤ B → ¬ F t B ≤ t)
    (hc₀ : ∀ A, A ≤ F t A ⊔ L₀ → A ≤ L₀) (hc₁ : ∀ A, A ≤ F t A ⊔ L₁ → A ≤ L₁)
    (h₀ : height H L₀ = k + 1) (h₁ : height H L₁ ≤ k + 1) (hb : height H b = k) (hb' : height H b' = k)
    (htb : t ≤ b) (hb₀ : b ≤ L₀) (hb'₀ : b' ≤ L₀) (hb₁ : b ≤ L₁) (h10 : ¬ L₁ ≤ L₀) (hpre : F t L₀ ≤ L₀)
    (hcb : ∀ A, A ≤ F t A ⊔ b → A ≤ b) (hcb' : ∀ A, A ≤ F t A ⊔ b' → A ≤ b')
    (hT₀ : L₀ ≤ T) (hT₁ : L₁ ≤ T) (hTp : F t T ≤ T) :
    ∃ w, w ≤ T ∧ F t w ≤ L₀ ∧ t < F t w ⊔ t ∧ F t w ⊔ t ≤ b := by
  by_cases hf : F t L₀ ≤ t
  · obtain ⟨w, -, hwT, -, hφw, hψ, hψb⟩ := hingeK_gen_w (F := F) hn (s := t) (hne hf) hc₀ hc₁ h₀ h₁ hb htb
      hb₀ hb₁ h10 hT₀ hT₁ hTp
    exact ⟨w, hwT, hφw, hψ, hψb⟩
  · refine ⟨L₀, hT₀, hpre, lt_of_le_of_ne le_sup_right (fun e => hf (le_sup_left.trans e.symm.le)), ?_⟩
    exact sup_le ((line_image_le_edge hn hb hb' h₀ hb₀ hb'₀ hpre hcb hcb').trans inf_le_left) htb

/-- **PointerForm, hinge form.** Under the hypotheses of `pointerForm`, for every closed `c` with `t ≤ c ≤ T` and
`T ≰ c` there is a line `L i` whose two rows are not dominated by `c` and each carry a hinge column on `L i` whose
point is not below the other row: the brief's PEAK (neither hinge point is the edge meet). -/
theorem pointerFormHinge {H k m : ℕ} [NeZero m] (hn : NoChain α (H + 1)) {t T : α} (z L : ZMod m → α)
    (hz : ∀ i, height H (z i) = k) (hL : ∀ i, height H (L i) = k + 1)
    (hzL : ∀ i, z i ≤ L i) (hzL' : ∀ i, z (i + 1) ≤ L i)
    (hzne : ∀ i, z i ≠ z (i + 1)) (hLne : ∀ i, L i ≠ L (i + 1))
    (ht : height H t + 2 = k) (htz : ∀ i, t ≤ z i)
    (hcl : ∀ i A, A ≤ F t A ⊔ L i → A ≤ L i) (hzc : ∀ i A, A ≤ F t A ⊔ z i → A ≤ z i)
    (hLpre : ∀ i, F t (L i) ≤ L i)
    (hne : ∀ i, F t (L i) ≤ t → ∀ B, k + 1 < height H B → L i ≤ B → ¬ F t B ≤ t)
    (htri : ∀ i, z i ⊓ z (i + 1) ≠ z (i + 1) ⊓ z (i + 2))
    (hLT : ∀ i, L i ≤ T) (hTp : F t T ≤ T) (hTmin : ∀ E, (∀ i, L i ≤ E) → F t E ≤ E → T ≤ E)
    {c : α} (htc : t ≤ c) (hcT : c ≤ T) (hc : ∀ A, A ≤ F t A ⊔ c → A ≤ c) (hTc : ¬ T ≤ c) :
    ∃ i, ¬ z i ≤ F t T ⊔ c ∧ ¬ z (i + 1) ≤ F t T ⊔ c ∧
      (∃ w, w ≤ T ∧ F t w ≤ L i ∧ t < F t w ⊔ t ∧ F t w ⊔ t ≤ z i ∧ ¬ F t w ⊔ t ≤ z (i + 1)) ∧
      (∃ w, w ≤ T ∧ F t w ≤ L i ∧ t < F t w ⊔ t ∧ F t w ⊔ t ≤ z (i + 1) ∧ ¬ F t w ⊔ t ≤ z i) := by
  by_contra hno
  push_neg at hno
  apply hTc
  have hzL1 : ∀ i, z i ≤ L (i - 1) := fun i => by simpa using hzL' (i - 1)
  have hLz : ∀ i, L i ≤ z i ⊔ z (i + 1) := by
    intro i
    have hnle : ¬ z (i + 1) ≤ z i := fun h =>
      hzne i (eq_of_le_of_height_ge hn h (by rw [hz, hz])).symm
    have hlt : z i < z i ⊔ z (i + 1) :=
      lt_of_le_of_ne le_sup_left (fun e => hnle (le_sup_right.trans e.symm.le))
    have h1 := height_strictMono hn hlt
    have h2 := hz i
    have h3 := hL i
    exact (eq_of_le_of_height_ge hn (sup_le (hzL i) (hzL' i)) (by omega)).symm.le
  have hTz : ∀ i, ¬ T ≤ z i := by
    intro i h
    have := (height_strictMono hn).monotone ((hLT i).trans h)
    have h2 := hz i; have h3 := hL i; omega
  refine pointer_closing (φ := F t) z L hTp hTmin hLz hcT hc (fun i => (hzL i).trans (hLT i)) hzc hTz
    (fun i => ∃ w, w ≤ T ∧ F t w ≤ L i ∧ t < F t w ⊔ t ∧ F t w ⊔ t ≤ z i ∧ ¬ F t w ⊔ t ≤ z (i + 1))
    (fun i => ∃ w, w ≤ T ∧ F t w ≤ L (i - 1) ∧ t < F t w ⊔ t ∧ F t w ⊔ t ≤ z i ∧ ¬ F t w ⊔ t ≤ z (i - 1))
    ?_ ?_ ?_ ?_
  · rintro i ⟨w, hwT, hφw, -, -, hnp⟩
    exact (arrow_of_psi hn (hL i) hwT hφw (hz (i + 1)) (htz _) (hzL' i) hnp).trans' (hzL i)
  · rintro i ⟨w, hwT, hφw, -, -, hnp⟩
    exact (arrow_of_psi hn (hL (i - 1)) hwT hφw (hz (i - 1)) (htz _) (hzL (i - 1)) hnp).trans' (hzL1 i)
  · intro i hic
    have hLL : ∀ j, ¬ L (j + 1) ≤ L j := fun j h =>
      hLne j (eq_of_le_of_height_ge hn h (by rw [hL, hL])).symm
    have h10a : ¬ L i ≤ L (i - 1) := by simpa using hLL (i - 1)
    have h10b : ¬ L (i - 1) ≤ L i := fun h =>
      hLne (i - 1) (by simpa using (eq_of_le_of_height_ge hn h (by rw [hL, hL])))
    obtain ⟨wa, hwaT, hφa, hψa, hψaz⟩ := lineColumn (F := F) hn (hne (i - 1)) (hcl (i - 1)) (hcl i)
      (hL (i - 1)) (hL i).le (hz i) (hz (i - 1)) (htz i) (hzL1 i) (hzL (i - 1)) (hzL i) h10a (hLpre (i - 1))
      (hzc i) (hzc (i - 1)) (hLT _) (hLT _) hTp
    obtain ⟨wb, hwbT, hφb, hψb, hψbz⟩ := lineColumn (F := F) hn (hne i) (hcl i) (hcl (i - 1))
      (hL i) (hL (i - 1)).le (hz i) (hz (i + 1)) (htz i) (hzL i) (hzL' i) (hzL1 i) h10b (hLpre i)
      (hzc i) (hzc (i + 1)) (hLT _) (hLT _) hTp
    have hpz : z (i - 1) ≠ z i := by simpa using hzne (i - 1)
    have hem : z (i - 1) ⊓ z i ≠ z i ⊓ z (i + 1) := by
      have := htri (i - 1)
      rwa [show i - 1 + 1 = i by ring, show i - 1 + 2 = i + 1 by ring] at this
    rcases row_hinge (φ := F t) hn (hz i) (hz (i - 1)) (hz (i + 1)) hpz (hzne i).symm ht hwaT hψa hψaz
      hwbT hψb hψbz hem with h | h | h
    · exact (hic (h.trans (sup_le_sup_left htc _))).elim
    · exact Or.inr ⟨wa, hwaT, hφa, hψa, hψaz, h⟩
    · exact Or.inl ⟨wb, hwbT, hφb, hψb, hψbz, h⟩
  · rintro i h1 h2 hf ⟨w, hwT, hφw, hψ, hψz, hnp⟩
    obtain ⟨w', hw'T, hφw', hψ', hψ'z, hnp'⟩ := hf
    have := hno i h1 h2 ⟨w', hw'T, hφw', hψ', hψ'z, hnp'⟩ w hwT (by simpa using hφw) hψ hψz
    exact hnp (by simpa using this)

/-- **Peak lines are flat.** A line `l` through two closed height-`k` rows `a ≠ b` above `t` (`h t = k − 2`), with
`F t l ≤ l` and `l ≤ T`, and a hinge column of `a` whose point lies below `a` but not below `b`: if `a` is not below
`D = F t T ⊔ t`, then `F t l ≤ t`. -/
theorem peak_flat {H k : ℕ} (hn : NoChain α (H + 1)) {t T a b l w : α}
    (ha : height H a = k) (hb : height H b = k) (hl : height H l = k + 1) (hal : a ≤ l) (hbl : b ≤ l)
    (hpre : F t l ≤ l) (hca : ∀ A, A ≤ F t A ⊔ a → A ≤ a) (hcb : ∀ A, A ≤ F t A ⊔ b → A ≤ b)
    (ht : height H t + 2 = k) (hta : t ≤ a) (htb : t ≤ b) (hab : a ≠ b) (hlT : l ≤ T)
    (hwT : w ≤ T) (hψ : t < F t w ⊔ t) (hψa : F t w ⊔ t ≤ a) (hψb : ¬ F t w ⊔ t ≤ b)
    (hnD : ¬ a ≤ F t T ⊔ t) : F t l ≤ t := by
  by_contra hflat
  have h1 : F t l ≤ a ⊓ b := line_image_le_edge hn ha hb hl hal hbl hpre hca hcb
  have hte : t ≤ a ⊓ b := le_inf hta htb
  have hlt : a ⊓ b < a := lt_of_le_of_ne inf_le_left (fun e => hab
    (eq_of_le_of_height_ge hn (e ▸ inf_le_right : a ≤ b) (by omega)))
  have hh1 := height_strictMono hn hlt
  have hh2 := (height_strictMono hn).monotone hte
  by_cases he : height H (a ⊓ b) + 1 = k
  · have hemD := edge_le_of_nonflat (φ := F t) hn ha hb hl hal hbl hpre hca hcb ht hte he hlT hflat
    have hψD : F t w ⊔ t ≤ F t T ⊔ t := sup_le_sup_right ((F t).mono hwT) t
    have hψ1 := height_strictMono hn hψ
    have hψ2 := (height_strictMono hn).monotone hψa
    by_cases hk : height H (F t w ⊔ t) = k
    · exact hnD ((eq_of_le_of_height_ge hn hψa (by omega)) ▸ hψD)
    · have hne' : F t w ⊔ t ≠ a ⊓ b := fun e => hψb (e ▸ inf_le_right)
      exact hnD (le_of_two_points hn (by omega) he ha hne' hψa inf_le_left hψD hemD)
  · have e : t = a ⊓ b := eq_of_le_of_height_ge hn hte (by omega)
    exact hflat (e ▸ h1)

/-- **Two flat PEAKs.** Under the hypotheses of `pointerFormHinge` (with `t` closed and the lines `F t`-prefixed),
every triple-free LH cycle has two PEAKs (hinge form) on disjoint row pairs, both rows of each not below
`D = F t T ⊔ t`, and both PEAK lines flat over `t`. -/
theorem twoFlatPeaks {H k m : ℕ} [NeZero m] (hn : NoChain α (H + 1)) {t T : α} (z L : ZMod m → α)
    (hz : ∀ i, height H (z i) = k) (hL : ∀ i, height H (L i) = k + 1)
    (hzL : ∀ i, z i ≤ L i) (hzL' : ∀ i, z (i + 1) ≤ L i)
    (hzne : ∀ i, z i ≠ z (i + 1)) (hLne : ∀ i, L i ≠ L (i + 1))
    (ht : height H t + 2 = k) (htz : ∀ i, t ≤ z i) (htc : ∀ A, A ≤ F t A ⊔ t → A ≤ t)
    (hcl : ∀ i A, A ≤ F t A ⊔ L i → A ≤ L i) (hzc : ∀ i A, A ≤ F t A ⊔ z i → A ≤ z i)
    (hLpre : ∀ i, F t (L i) ≤ L i)
    (hne : ∀ i, F t (L i) ≤ t → ∀ B, k + 1 < height H B → L i ≤ B → ¬ F t B ≤ t)
    (htri : ∀ i, z i ⊓ z (i + 1) ≠ z (i + 1) ⊓ z (i + 2))
    (hLT : ∀ i, L i ≤ T) (hTp : F t T ≤ T) (hTmin : ∀ E, (∀ i, L i ≤ E) → F t E ≤ E → T ≤ E) :
    ∃ l j, ¬ z l ≤ F t T ⊔ t ∧ ¬ z (l + 1) ≤ F t T ⊔ t ∧ ¬ z j ≤ F t T ⊔ t ∧ ¬ z (j + 1) ≤ F t T ⊔ t ∧
      F t (L l) ≤ t ∧ F t (L j) ≤ t ∧ j ≠ l ∧ j ≠ l + 1 ∧ j + 1 ≠ l := by
  have hzT : ∀ i, z i ≤ T := fun i => (hzL i).trans (hLT i)
  have hTz : ∀ i, ¬ T ≤ z i := by
    intro i h
    have := (height_strictMono hn).monotone ((hLT i).trans h)
    have h2 := hz i; have h3 := hL i; omega
  have hTt : ¬ T ≤ t := fun h => hTz 0 (h.trans (htz 0))
  obtain ⟨l, hl1, hl2, ⟨wl, hwlT, -, hψl, hψlz, hnl⟩, ⟨wl', hwl'T, hφl', -, -, hnl'⟩⟩ :=
    pointerFormHinge hn z L hz hL hzL hzL' hzne hLne ht htz hcl hzc hLpre hne htri hLT hTp hTmin le_rfl
      ((htz 0).trans (hzT 0)) htc hTt
  obtain ⟨j, hj1, hj2, ⟨wj, hwjT, -, hψj, hψjz, hnj⟩, -⟩ :=
    pointerFormHinge hn z L hz hL hzL hzL' hzne hLne ht htz hcl hzc hLpre hne htri hLT hTp hTmin (htz l) (hzT l)
      (hzc l) (hTz l)
  have hmono : ∀ x, ¬ x ≤ F t T ⊔ z l → ¬ x ≤ F t T ⊔ t :=
    fun x h h' => h (h'.trans (sup_le_sup_left (htz l) _))
  have hl4 : z (l + 1) ≤ F t T ⊔ z l :=
    (arrow_of_psi hn (hL l) hwl'T hφl' (hz l) (htz l) (hzL l) hnl').trans' (hzL' l)
  refine ⟨l, j, hl1, hl2, hmono _ hj1, hmono _ hj2, ?_, ?_, ?_, ?_, ?_⟩
  · exact peak_flat hn (hz l) (hz (l + 1)) (hL l) (hzL l) (hzL' l) (hLpre l) (hzc l) (hzc (l + 1)) ht (htz _)
      (htz _) (hzne l) (hLT l) hwlT hψl hψlz hnl hl1
  · exact peak_flat hn (hz j) (hz (j + 1)) (hL j) (hzL j) (hzL' j) (hLpre j) (hzc j) (hzc (j + 1)) ht (htz _)
      (htz _) (hzne j) (hLT j) hwjT hψj hψjz hnj (hmono _ hj1)
  · rintro rfl; exact hj1 le_sup_right
  · rintro rfl; exact hj1 hl4
  · intro e; rw [e] at hj2; exact hj2 le_sup_right

end Mordor.OrbitHeight
