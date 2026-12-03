import Mordor.SelfExist

/-!
# SelfWalk (with ExitPierce): the self-colour walk never stalls, and SelfStarLand ⟸ well-foundedness of the walk (brief run 29)

Setting as in `SelfExist.lean` (one file; Part 1 is ExitPierce, below): `Col` is a set of atoms ("colours"), each `x ∈ Col` has a low element
`L x = (F x)^[k x] ⊤` of its own descent (its landing), `K(x)` = members of `Col` below `L x`.  `hkb` says that no
bad pair is a K-edge (`y ≤ L x ⟹ K(x) ∩ K(y) ≠ ∅`).  A **node** is a colour `c` with `c ≤ L c` and `φ(L c) = ⊥`
(a self-colour landing in `Z`).  `Sm m` is the set `S(m)` (atoms below `m` landing at `m`); only its defining
properties are used.  A **witness** at the node `c` is a colour `τ ≤ L c` with no member of `S(L c)` below `L τ`.

* `selfWit` (no Tb, no NoFix, no hint failure): if the node `c` has a witness `τ`, it has a witness `e` that is a
  self-colour (`e ≤ L e`), with `L e ≠ L c` and `e` a high-column `φ`-value.  Proof: `hkb c τ` gives `e ∈ K(c) ∩ K(τ)`;
  `e ∉ S(L c)`.  If `e ≤ L e`: `L e` is a line (`hCG`), `sharedAtom` makes `e` high-column, and an `S`-member on
  `L e` would force `L e = L c`.  Otherwise `hkb τ e` and `hkb c e` give `f ∈ K(τ) ∩ K(e)`, `g ∈ K(c) ∩ K(e)`, and
  `noTriangle` on `L c, L τ, L e` with atoms `e, g, f` leaves only cases forcing `L c = L τ`, so `c ≤ L τ`: absurd.
* `exitAbsorb`: an exit line `L` (atom `e ≤ φ(L)` and a second atom `f` on `L`) lies below every landing through `f`.
  Closedness (`land_capture`) only; no ZT.
* `selfZExist` (NoFix as `φ(L x) ≠ x` for colours): ZT, ColourGain at one colour and no K-edge bad pair give a node.
  Proof: `selfExist_contra` gives a self-colour `c`; if `L c` exits, its exit colour `e ≠ c` (NoFix) is a self-colour
  (`exitAbsorb` or `e ∈ K(e)`), `L e ≠ L c` (NoFix), and `L e ∈ Z` by `witness_exit_fixed` and NoFix.
* `walkStep`: with NoFix, the self witness of `selfWit` is itself a node: every non-star node has a walk edge.
* `selfStarLand_of_wf` (conditional): if the walk relation `c ⇒ e` (nodes, `e ≤ L c`, `L e ≠ L c`, no `S(L c)`-member
  below `L e`, `e` high-column) is well-founded, some node's landing is a star.  On a finite lattice well-founded ⟺
  acyclic, so **SelfStarLand ⟸ WalkAcyclic**, and with `selfZExist`, **KEdge ⟸ WalkAcyclic** (the hint-failure
  hypothesis of SelfStarLand is not used).

## Part 1: ExitPierce

Setting as in `PLSTrap.lean`: `F` monotone in both arguments, `φ = F ⊥`, `NoChain α (H+1)`.  Only ZT (`hne`) and the
closedness of landings (`land_capture`) are used; `a(⊥) = ⊥` only to get height 2 for a self-exit.  No Tb, no NoFix,
no ColourGain, no colours.

* `exitPierce`: if the landing `L = (F x)^[i] ⊤` has height 2 and exits (`φ(L) ≠ ⊥`), and another landing
  `M = (F y)^[j] ⊤` (height `≤ 2`, `M ≰ L`) shares an atom `s` with `L`, then `s = φ(L)`.
  Proof: `sharedAtom` gives a high `w ≥ L` with `φ(w) = s`; `⊥ ≠ φ(L) ≤ φ(w) = s`.
* `witness_exit_fixed` (the walk's case A): an atom `τ` lying below its own low landing `L' = λ(τ)` and below a
  second landing `m ≠ L'` of height 2: if `L'` exits, then `φ(L') = τ`, i.e. `τ` is μ-fixed.  So under NoFix every
  case-A step of the self-colour walk lands in `Z`.
* `selfExit_shift`: restatement of `exitPierce`: an atom of an exit line `L` other than its exit colour `φ(L)` lies on
  no other low landing `M ≰ L`.
* `walk_no_three`: three atoms `c₀, c₁, c₂` (`c₀ ≠ c₁ ≠ c₂`), with low landings `m₀, m₁, m₂` (any rows), `m₀ ≠ m₁ ≠ m₂`, `c_k ≤ m_k`, `c₁ ≤ m₀`, `c₂ ≤ m₁`, `c₀ ≤ m₂`: impossible (`noTriangle` + `join_of_two_atoms`).  With the
  two-cycle case (immediate from `join_of_two_atoms`) the self-colour walk has no cycle of length `≤ 3`.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **ExitPierce.** An exit landing of height 2 shares with any other landing only its exit colour. -/
theorem exitPierce {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    {x y : α} {i j : ℕ} (hL2 : height H ((F x)^[i] (⊤ : α)) = 2) (hex : F ⊥ ((F x)^[i] (⊤ : α)) ≠ ⊥)
    (hM : height H ((F y)^[j] (⊤ : α)) ≤ 2) (hML : ¬ (F y)^[j] (⊤ : α) ≤ (F x)^[i] (⊤ : α))
    {s : α} (hs : height H s = 1) (hsL : s ≤ (F x)^[i] (⊤ : α)) (hsM : s ≤ (F y)^[j] (⊤ : α)) :
    F ⊥ ((F x)^[i] (⊤ : α)) = s := by
  obtain ⟨w, -, hLw, hφw⟩ := sharedAtom hn (fun B hB _ => hne B hB) (fun A hA => land_capture le_rfl hA)
    (fun A hA => land_capture le_rfl hA) hL2 hM hs hsL hsM hML
  have hle : F ⊥ ((F x)^[i] (⊤ : α)) ≤ s := hφw ▸ (F ⊥).mono hLw
  have h1 : 1 ≤ height H (F ⊥ ((F x)^[i] (⊤ : α))) := by
    have := height_strictMono hn (bot_lt_iff_ne_bot.2 hex); rw [height_bot_eq_zero] at this; omega
  exact eq_of_le_of_height_ge hn hle (by omega)

/-- **Case A of the walk.** A self-atom `τ` (below its own low landing `L'`) that also lies below a second landing
`m ≠ L'` of height 2 is μ-fixed if `L'` exits: `φ(L') = τ`. -/
theorem witness_exit_fixed {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥) {x τ : α} {i j : ℕ}
    (hm2 : height H ((F x)^[i] (⊤ : α)) = 2) (hL : height H ((F τ)^[j] (⊤ : α)) ≤ 2) (hτ1 : height H τ = 1)
    (hτm : τ ≤ (F x)^[i] (⊤ : α)) (hτL : τ ≤ (F τ)^[j] (⊤ : α))
    (hmL : (F τ)^[j] (⊤ : α) ≠ (F x)^[i] (⊤ : α)) (hex : F ⊥ ((F τ)^[j] (⊤ : α)) ≠ ⊥) :
    F ⊥ ((F τ)^[j] (⊤ : α)) = τ := by
  have hdesc : F ⊥ ((F τ)^[j] (⊤ : α)) ≤ (F τ)^[j] (⊤ : α) := by
    have h := iter_antitone_of_le (F τ).monotone (le_top : F τ ⊤ ≤ ⊤) (Nat.le_succ j)
    rw [Function.iterate_succ_apply'] at h
    exact ((F.mono bot_le) _).trans h
  obtain ⟨-, -, hL2⟩ := phi_low_colour hn ha hL hex hdesc
  have hML : ¬ (F x)^[i] (⊤ : α) ≤ (F τ)^[j] (⊤ : α) := fun h =>
    hmL (eq_of_le_of_height_ge hn h (by omega)).symm
  exact exitPierce hn hne hL2 hex (by omega) hML hτ1 hτL hτm

/-- **Self-exit.** If the landing `L` of height 2 exits with exit colour `e`, an atom `t ≠ e` of `L` lies on no other
low landing `M` with `M ≰ L`. -/
theorem selfExit_shift {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    {x y : α} {i j : ℕ} (hL2 : height H ((F x)^[i] (⊤ : α)) = 2) (hex : F ⊥ ((F x)^[i] (⊤ : α)) ≠ ⊥)
    (hM : height H ((F y)^[j] (⊤ : α)) ≤ 2) (hML : ¬ (F y)^[j] (⊤ : α) ≤ (F x)^[i] (⊤ : α))
    {t : α} (ht : height H t = 1) (htL : t ≤ (F x)^[i] (⊤ : α)) (hte : t ≠ F ⊥ ((F x)^[i] (⊤ : α))) :
    ¬ t ≤ (F y)^[j] (⊤ : α) := fun htM =>
  hte (exitPierce hn hne hL2 hex hM hML ht htL htM).symm

/-- **No 3-cycle of the walk.** Three pairwise distinct atoms on three pairwise distinct low landings in the cyclic
pattern `c₁ ≤ m₀, m₁`, `c₂ ≤ m₁, m₂`, `c₀ ≤ m₂, m₀` are impossible. -/
theorem walk_no_three {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    {r₀ r₁ r₂ c₀ c₁ c₂ : α} {i₀ i₁ i₂ : ℕ}
    (h₀ : height H ((F r₀)^[i₀] (⊤ : α)) ≤ 2) (h₁ : height H ((F r₁)^[i₁] (⊤ : α)) ≤ 2)
    (h₂ : height H ((F r₂)^[i₂] (⊤ : α)) ≤ 2)
    (hc₀ : height H c₀ = 1) (hc₁ : height H c₁ = 1) (hc₂ : height H c₂ = 1)
    (d01 : c₀ ≠ c₁) (d12 : c₁ ≠ c₂)
    (e01 : (F r₀)^[i₀] (⊤ : α) ≠ (F r₁)^[i₁] (⊤ : α)) (e12 : (F r₁)^[i₁] (⊤ : α) ≠ (F r₂)^[i₂] (⊤ : α))
    (a00 : c₀ ≤ (F r₀)^[i₀] (⊤ : α)) (a10 : c₁ ≤ (F r₀)^[i₀] (⊤ : α))
    (a11 : c₁ ≤ (F r₁)^[i₁] (⊤ : α)) (a21 : c₂ ≤ (F r₁)^[i₁] (⊤ : α))
    (a22 : c₂ ≤ (F r₂)^[i₂] (⊤ : α)) (a02 : c₀ ≤ (F r₂)^[i₂] (⊤ : α)) : False := by
  -- two distinct atoms on two low landings force them equal
  have two : ∀ {p q A B : α}, height H p = 1 → height H q = 1 → p ≠ q → p ≤ A → q ≤ A → p ≤ B → q ≤ B →
      height H A ≤ 2 → height H B ≤ 2 → A = B := by
    intro p q A B hp hq hpq hpA hqA hpB hqB hA hB
    rw [(join_of_two_atoms hn hp hq hpq hpA hqA hA).1, (join_of_two_atoms hn hp hq hpq hpB hqB hB).1]
  -- noTriangle with x = c₁ (m₀, m₁), y = c₀ (m₀, m₂), z = c₂ (m₁, m₂)
  rcases noTriangle hn (fun B hB _ => hne B hB) h₀ h₁ h₂ hc₁ hc₀ hc₂ a10 a00 a11 a21 a02 a22 with h | h | h
  · exact e12 (two hc₁ hc₂ d12 a11 a21 h a22 h₁ h₂)
  · exact e01 (two hc₀ hc₁ d01 a00 a10 h a11 h₀ h₁)
  · exact e01 (two hc₁ hc₂ d12 a10 h a11 a21 h₀ h₁)


/-- Two distinct atoms below two elements of height `≤ 2` make the elements equal. -/
theorem eq_of_two_atoms {H : ℕ} (hn : NoChain α (H + 1)) {p q A B : α} (hp : height H p = 1)
    (hq : height H q = 1) (hpq : p ≠ q) (hpA : p ≤ A) (hqA : q ≤ A) (hpB : p ≤ B) (hqB : q ≤ B)
    (hA : height H A ≤ 2) (hB : height H B ≤ 2) : A = B := by
  rw [(join_of_two_atoms hn hp hq hpq hpA hqA hA).1, (join_of_two_atoms hn hp hq hpq hpB hqB hB).1]

/-- **SelfWit.** A node with a witness has a self-colour witness, high-column, landing elsewhere. -/
theorem selfWit {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    (Col : α → Prop) (hCol1 : ∀ x, Col x → height H x = 1) (k : α → ℕ)
    (hlow : ∀ x, Col x → height H ((F x)^[k x] (⊤ : α)) ≤ 2)
    (hCG : ∀ x, Col x → ∃ d, Col d ∧ d ≠ x ∧ d ≤ (F x)^[k x] (⊤ : α))
    (hkb : ∀ x y, Col x → Col y → y ≤ (F x)^[k x] (⊤ : α) →
      ∃ e, Col e ∧ e ≤ (F x)^[k x] (⊤ : α) ∧ e ≤ (F y)^[k y] (⊤ : α))
    {c τ : α} (hc : Col c) (hτ : Col τ) (hm2 : height H ((F c)^[k c] (⊤ : α)) = 2)
    (S : Set α) (hcS : c ∈ S) (hSm : ∀ q ∈ S, height H q = 1 ∧ q ≤ (F c)^[k c] (⊤ : α))
    (hSdef : ∀ q, Col q → q ≤ (F c)^[k c] (⊤ : α) → (F q)^[k q] (⊤ : α) = (F c)^[k c] (⊤ : α) → q ∈ S)
    (hτm : τ ≤ (F c)^[k c] (⊤ : α)) (hwit : ∀ q ∈ S, ¬ q ≤ (F τ)^[k τ] (⊤ : α)) :
    ∃ e, Col e ∧ e ≤ (F c)^[k c] (⊤ : α) ∧ e ≤ (F e)^[k e] (⊤ : α) ∧
      (F e)^[k e] (⊤ : α) ≠ (F c)^[k c] (⊤ : α) ∧ (∀ q ∈ S, ¬ q ≤ (F e)^[k e] (⊤ : α)) ∧
      ∃ w, 2 < height H w ∧ F ⊥ w = e := by
  set m := (F c)^[k c] (⊤ : α) with hmdef
  obtain ⟨e, he, hem, heτ⟩ := hkb c τ hc hτ hτm
  have heS : e ∉ S := fun h => hwit e h heτ
  have hLe : (F e)^[k e] (⊤ : α) ≠ m := fun h => heS (hSdef e he hem h)
  by_cases hself : e ≤ (F e)^[k e] (⊤ : α)
  · -- `e` is a self-colour witness
    obtain ⟨d, hd, hde, hdL⟩ := hCG e he
    have hLe2 : height H ((F e)^[k e] (⊤ : α)) = 2 :=
      (join_of_two_atoms hn (hCol1 d hd) (hCol1 e he) hde hdL hself (hlow e he)).2
    have hnle : ¬ (F e)^[k e] (⊤ : α) ≤ m := fun h => hLe (eq_of_le_of_height_ge hn h (by omega))
    obtain ⟨w, hw, -, hφw⟩ := sharedAtom hn (fun B hB _ => hne B hB) (fun A hA => land_capture le_rfl hA)
      (fun A hA => land_capture le_rfl hA) hm2 (hlow e he) (hCol1 e he) hem hself hnle
    refine ⟨e, he, hem, hself, hLe, ?_, w, hw, hφw⟩
    intro q hq hqL
    have hqe : q ≠ e := fun h => heS (h ▸ hq)
    exact hLe (eq_of_two_atoms hn (hSm q hq).1 (hCol1 e he) hqe hqL hself (hSm q hq).2 hem
      (hlow e he) (by omega))
  · exfalso
    obtain ⟨f, hf, hfτ, hfe⟩ := hkb τ e hτ he heτ
    obtain ⟨g, hg, hgm, hge⟩ := hkb c e hc he hem
    -- `L c = L τ` puts `c` below `L τ`
    have hfin : m = (F τ)^[k τ] (⊤ : α) → False := fun h => hwit c hcS (h ▸ (hSm c hcS).2)
    rcases noTriangle hn (fun B hB _ => hne B hB) (le_of_eq hm2) (hlow τ hτ) (hlow e he)
        (hCol1 e he) (hCol1 g hg) (hCol1 f hf) hem hgm heτ hfτ hge hfe with h | h | h
    · exact hself h
    · have hgne : g ≠ e := fun h' => hself (h' ▸ hge)
      exact hfin (eq_of_two_atoms hn (hCol1 g hg) (hCol1 e he) hgne hgm hem h heτ (by omega) (hlow τ hτ))
    · have hfne : f ≠ e := fun h' => hself (h' ▸ hfe)
      exact hfin (eq_of_two_atoms hn (hCol1 f hf) (hCol1 e he) hfne h hem hfτ heτ (by omega) (hlow τ hτ))

/-- **ExitAbsorb.** If `e ≤ φ(L)` and `f ≠ e` are atoms of the low landing `L`, every landing through `f` lies above `L`. -/
theorem exitAbsorb {H : ℕ} (hn : NoChain α (H + 1)) {x y e f : α} {i j : ℕ}
    (hL : height H ((F x)^[i] (⊤ : α)) ≤ 2) (he : height H e = 1) (hf : height H f = 1) (hef : e ≠ f)
    (heL : e ≤ (F x)^[i] (⊤ : α)) (hfL : f ≤ (F x)^[i] (⊤ : α)) (hφ : e ≤ F ⊥ ((F x)^[i] (⊤ : α)))
    (hfM : f ≤ (F y)^[j] (⊤ : α)) : (F x)^[i] (⊤ : α) ≤ (F y)^[j] (⊤ : α) := by
  have hj := (join_of_two_atoms hn he hf hef heL hfL hL).1
  refine land_capture hfM ?_
  calc (F x)^[i] (⊤ : α) = e ⊔ f := hj
    _ ≤ F ⊥ ((F x)^[i] (⊤ : α)) ⊔ f := sup_le_sup_right hφ f

/-- **SelfZExist.** ZT, ColourGain at one colour, no K-edge bad pair and NoFix give a self-colour landing in `Z`. -/
theorem selfZExist {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    (Col : α → Prop) (hCol1 : ∀ x, Col x → height H x = 1) (k : α → ℕ)
    (hlow : ∀ x, Col x → height H ((F x)^[k x] (⊤ : α)) ≤ 2)
    {c₀ : α} (hc₀ : Col c₀) (hCG : ∃ d, Col d ∧ d ≠ c₀ ∧ d ≤ (F c₀)^[k c₀] (⊤ : α))
    (hkb : ∀ x y, Col x → Col y → y ≤ (F x)^[k x] (⊤ : α) →
      ∃ e, Col e ∧ e ≤ (F x)^[k x] (⊤ : α) ∧ e ≤ (F y)^[k y] (⊤ : α))
    (hexCol : ∀ x, Col x → F ⊥ ((F x)^[k x] (⊤ : α)) ≠ ⊥ → Col (F ⊥ ((F x)^[k x] (⊤ : α))))
    (hNF : ∀ x, Col x → F ⊥ ((F x)^[k x] (⊤ : α)) ≠ x) :
    ∃ x, Col x ∧ x ≤ (F x)^[k x] (⊤ : α) ∧ F ⊥ ((F x)^[k x] (⊤ : α)) = ⊥ := by
  obtain ⟨c, hc, hcs⟩ := selfExist_contra hn hne Col hCol1 k hlow hc₀ hCG hkb
  by_cases h0 : F ⊥ ((F c)^[k c] (⊤ : α)) = ⊥
  · exact ⟨c, hc, hcs, h0⟩
  set Lc := (F c)^[k c] (⊤ : α) with hLc
  set e := F ⊥ Lc with hedef
  have he : Col e := hexCol c hc h0
  have hec : e ≠ c := hNF c hc
  have heL : e ≤ Lc := by
    have h := iter_antitone_of_le (F c).monotone (le_top : F c ⊤ ≤ ⊤) (Nat.le_succ (k c))
    rw [Function.iterate_succ_apply'] at h
    exact ((F.mono bot_le) _).trans h
  have hL2 : height H Lc = 2 := (join_of_two_atoms hn (hCol1 e he) (hCol1 c hc) hec heL hcs (hlow c hc)).2
  obtain ⟨f, hf, hfL, hfe⟩ := hkb c e hc he heL
  have hself : e ≤ (F e)^[k e] (⊤ : α) := by
    by_cases hfeq : f = e
    · exact hfeq ▸ hfe
    · exact heL.trans (exitAbsorb hn (hlow c hc) (hCol1 e he) (hCol1 f hf) (Ne.symm hfeq) heL hfL le_rfl hfe)
  have hne' : (F e)^[k e] (⊤ : α) ≠ Lc := fun h => hNF e he (by rw [h])
  refine ⟨e, he, hself, ?_⟩
  by_contra hx
  exact hNF e he (witness_exit_fixed hn ha hne hL2 (hlow e he) (hCol1 e he) heL hself hne' hx)

/-- **WalkStep.** With NoFix, a node with a witness has a walk edge to a node. -/
theorem walkStep {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    (Col : α → Prop) (hCol1 : ∀ x, Col x → height H x = 1) (k : α → ℕ)
    (hlow : ∀ x, Col x → height H ((F x)^[k x] (⊤ : α)) ≤ 2)
    (hCG : ∀ x, Col x → ∃ d, Col d ∧ d ≠ x ∧ d ≤ (F x)^[k x] (⊤ : α))
    (hkb : ∀ x y, Col x → Col y → y ≤ (F x)^[k x] (⊤ : α) →
      ∃ e, Col e ∧ e ≤ (F x)^[k x] (⊤ : α) ∧ e ≤ (F y)^[k y] (⊤ : α))
    (hNF : ∀ x, Col x → F ⊥ ((F x)^[k x] (⊤ : α)) ≠ x)
    {c τ : α} (hc : Col c) (hτ : Col τ) (hm2 : height H ((F c)^[k c] (⊤ : α)) = 2)
    (S : Set α) (hcS : c ∈ S) (hSm : ∀ q ∈ S, height H q = 1 ∧ q ≤ (F c)^[k c] (⊤ : α))
    (hSdef : ∀ q, Col q → q ≤ (F c)^[k c] (⊤ : α) → (F q)^[k q] (⊤ : α) = (F c)^[k c] (⊤ : α) → q ∈ S)
    (hτm : τ ≤ (F c)^[k c] (⊤ : α)) (hwit : ∀ q ∈ S, ¬ q ≤ (F τ)^[k τ] (⊤ : α)) :
    ∃ e, Col e ∧ e ≤ (F c)^[k c] (⊤ : α) ∧ e ≤ (F e)^[k e] (⊤ : α) ∧ F ⊥ ((F e)^[k e] (⊤ : α)) = ⊥ ∧
      (F e)^[k e] (⊤ : α) ≠ (F c)^[k c] (⊤ : α) ∧ (∀ q ∈ S, ¬ q ≤ (F e)^[k e] (⊤ : α)) ∧
      ∃ w, 2 < height H w ∧ F ⊥ w = e := by
  obtain ⟨e, he, hem, hself, hLe, hS, w, hw, hφw⟩ :=
    selfWit hn hne Col hCol1 k hlow hCG hkb hc hτ hm2 S hcS hSm hSdef hτm hwit
  refine ⟨e, he, hem, hself, ?_, hLe, hS, w, hw, hφw⟩
  by_contra hx
  exact hNF e he (witness_exit_fixed hn ha hne hm2 (hlow e he) (hCol1 e he) hem hself hLe hx)

/-- **SelfStarLand ⟸ well-founded walk.**  Nodes: colours `c ≤ L c` with `φ(L c) = ⊥`.  Walk edge `c ⇒ e`: both
nodes, `e ≤ L c`, `L e ≠ L c`, no member of `S(L c)` below `L e`, `e` high-column.  If the reversed walk relation is
well-founded and some node exists, some node `c` has a **star** landing: every high-column colour `τ ≤ L c` outside
`S(L c)` has a member of `S(L c)` below `L τ`.  (ColourGain at every colour, no K-edge bad pair, NoFix; no Tb, no
hint failure.) -/
theorem selfStarLand_of_wf {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    (Col : α → Prop) (hCol1 : ∀ x, Col x → height H x = 1) (k : α → ℕ)
    (hlow : ∀ x, Col x → height H ((F x)^[k x] (⊤ : α)) ≤ 2)
    (hCG : ∀ x, Col x → ∃ d, Col d ∧ d ≠ x ∧ d ≤ (F x)^[k x] (⊤ : α))
    (hkb : ∀ x y, Col x → Col y → y ≤ (F x)^[k x] (⊤ : α) →
      ∃ e, Col e ∧ e ≤ (F x)^[k x] (⊤ : α) ∧ e ≤ (F y)^[k y] (⊤ : α))
    (hNF : ∀ x, Col x → F ⊥ ((F x)^[k x] (⊤ : α)) ≠ x)
    (Sm : α → Set α) (hSm : ∀ m, ∀ q ∈ Sm m, height H q = 1 ∧ q ≤ m)
    (hSdef : ∀ q m, Col q → q ≤ m → (F q)^[k q] (⊤ : α) = m → q ∈ Sm m)
    (hwf : WellFounded (fun e c : α =>
      (Col c ∧ c ≤ (F c)^[k c] (⊤ : α) ∧ F ⊥ ((F c)^[k c] (⊤ : α)) = ⊥) ∧
      (Col e ∧ e ≤ (F e)^[k e] (⊤ : α) ∧ F ⊥ ((F e)^[k e] (⊤ : α)) = ⊥) ∧
      e ≤ (F c)^[k c] (⊤ : α) ∧ (F e)^[k e] (⊤ : α) ≠ (F c)^[k c] (⊤ : α) ∧
      (∀ q ∈ Sm ((F c)^[k c] (⊤ : α)), ¬ q ≤ (F e)^[k e] (⊤ : α)) ∧ ∃ w, 2 < height H w ∧ F ⊥ w = e))
    (hnode : ∃ x, Col x ∧ x ≤ (F x)^[k x] (⊤ : α) ∧ F ⊥ ((F x)^[k x] (⊤ : α)) = ⊥) :
    ∃ c, (Col c ∧ c ≤ (F c)^[k c] (⊤ : α) ∧ F ⊥ ((F c)^[k c] (⊤ : α)) = ⊥) ∧
      ∀ τ, Col τ → τ ≤ (F c)^[k c] (⊤ : α) → (∃ X, 2 < height H X ∧ F ⊥ X = τ) →
        τ ∉ Sm ((F c)^[k c] (⊤ : α)) → ∃ q ∈ Sm ((F c)^[k c] (⊤ : α)), q ≤ (F τ)^[k τ] (⊤ : α) := by
  obtain ⟨c, hcN, hmin⟩ := hwf.has_min {x | Col x ∧ x ≤ (F x)^[k x] (⊤ : α) ∧ F ⊥ ((F x)^[k x] (⊤ : α)) = ⊥} hnode
  refine ⟨c, hcN, ?_⟩
  intro τ hτ hτm _ _
  by_contra hno
  push_neg at hno
  obtain ⟨hc, hcs, hc0⟩ := hcN
  obtain ⟨d, hd, hdc, hdL⟩ := hCG c hc
  have hm2 : height H ((F c)^[k c] (⊤ : α)) = 2 :=
    (join_of_two_atoms hn (hCol1 d hd) (hCol1 c hc) hdc hdL hcs (hlow c hc)).2
  obtain ⟨e, he, hem, hself, he0, hLe, hS, w, hw, hφw⟩ :=
    walkStep hn ha hne Col hCol1 k hlow hCG hkb hNF hc hτ hm2 (Sm ((F c)^[k c] (⊤ : α)))
      (hSdef c _ hc hcs rfl) (hSm _) (fun q hq hqm hqL => hSdef q _ hq hqm hqL) hτm hno
  exact hmin e ⟨he, hself, he0⟩ ⟨⟨hc, hcs, hc0⟩, ⟨he, hself, he0⟩, hem, hLe, hS, w, hw, hφw⟩

end Mordor.OrbitHeight


#print axioms Mordor.OrbitHeight.exitPierce
#print axioms Mordor.OrbitHeight.witness_exit_fixed
#print axioms Mordor.OrbitHeight.selfExit_shift
#print axioms Mordor.OrbitHeight.walk_no_three


#print axioms Mordor.OrbitHeight.selfWit
#print axioms Mordor.OrbitHeight.exitAbsorb
#print axioms Mordor.OrbitHeight.selfZExist
#print axioms Mordor.OrbitHeight.walkStep
#print axioms Mordor.OrbitHeight.selfStarLand_of_wf
