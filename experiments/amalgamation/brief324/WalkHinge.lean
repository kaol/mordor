import Mordor.WalkAcyclic
import Mordor.SelfStar

/-!
# WalkHinge: no cycle of closed lines; WalkAcyclic and SelfStarLand proved (brief run 30)

Setting as in `NoTriangle.lean`: `NoChain α (H+1)`, `F` monotone in both arguments, `φ = F ⊥`.  An element `L` is
**closed** when `A ≤ φ(A) ⊔ L ⟹ A ≤ L` for every `A`; every landing (indeed every descent element of every row) is
closed by `land_capture`.

* `hinge` (the new step): two distinct closed elements `L₀` (height 2) and `L₁` (height ≤ 2, `L₁ ≰ L₀`) sharing the
  atom `b`, with ZT above `L₀`: `b ≤ φ(T)` for EVERY prefixed `T ≥ L₀ ⊔ L₁`.  Proof: `U` := least prefixed point above
  `L₀ ⊔ L₁`; a high `w ∈ [L₀, U]` of least height with `φ(w) ⊔ L₀ ≤ w` has `φ(w) ≤ L₀`, `φ(w) ≠ ⊥` (ZT); if
  `φ(w) ≠ b` then `φ(U) ⊔ L₁ ≥ φ(w) ⊔ b ⊔ L₁ ≥ L₀ ⊔ L₁`, so `U ≤ φ(U) ⊔ L₁` and closedness puts `U` (hence `L₀`) below
  `L₁`: absurd.  So `φ(w) = b ≤ φ(U) ≤ φ(T)`.  (This is `sharedAtom` with `w ≤ U` exported.)
* `noClosedCycle`: a nonempty set `S` of atoms, each `c ∈ S` below its own closed low element `L c`, each with a
  successor `e ∈ S` (`e ≤ L c`, `L e ≠ L c`) and a predecessor `p ∈ S` (`c ≤ L p`, `L c ≠ L p`), is impossible under
  ZT.  Proof: `T` := least prefixed point above every `L c`; `hinge` at each `c` (lines `L p`, `L c`) gives
  `c ≤ φ(T)`; so every `L c = c ⊔ e ≤ φ(T)`, `φ(T)` is prefixed above all of them, `T ≤ φ(T) ⊔ L c`, and closedness
  gives `T ≤ L c`, so `L e = L c`: absurd.  No `a(⊥) = ⊥`, no `Z`, no colours, no NoFix, no ColourGain, no Tb,
  no chordlessness, any cycle length.  `walk_no_three` and `noTriangle`-for-cycles are special cases.
* `exists_pendant`: in any family of closed lines with two distinct members, some member has at most one atom lying
  on another member (the atom–line incidence graph of closed lines is a forest; a pendant line always exists).
* `walk_acyclic`: the self-colour walk (`walkRel`) has no directed cycle (only ZT, `NoChain`, low landings, atoms).
* `selfStarLand` ([Finite α]): ZT, ColourGain at every colour, no K-edge bad pair, NoFix and a node give a node whose
  landing is a star (SelfStarLand, now unconditional).
* `selfStarLand_exists` ([Finite α]): with `selfZExist` the node is not needed: **KEdge** in repository terms — under
  `a(⊥) = ⊥`, ZT, ColourGain at every colour, exit colours being colours and NoFix, if no bad pair is a K-edge then some
  self-colour landing in `Z` is a star.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **Hinge.** Two distinct closed low elements `L₀` (height 2) and `L₁` sharing the atom `b`, ZT above `L₀`:
`b ≤ φ(T)` for every prefixed `T` above both. -/
theorem hinge {H : ℕ} (hn : NoChain α (H + 1)) {L₀ L₁ b : α}
    (hne : ∀ B, 2 < height H B → L₀ ≤ B → F ⊥ B ≠ ⊥)
    (hc₀ : ∀ A, A ≤ F ⊥ A ⊔ L₀ → A ≤ L₀) (hc₁ : ∀ A, A ≤ F ⊥ A ⊔ L₁ → A ≤ L₁)
    (h₀ : height H L₀ = 2) (h₁ : height H L₁ ≤ 2) (hb : height H b = 1)
    (hb₀ : b ≤ L₀) (hb₁ : b ≤ L₁) (h10 : ¬ L₁ ≤ L₀)
    {T : α} (hT₀ : L₀ ≤ T) (hT₁ : L₁ ≤ T) (hTp : F ⊥ T ≤ T) : b ≤ F ⊥ T := by
  classical
  have h01 : ¬ L₀ ≤ L₁ := fun h => h10 (le_of_eq (eq_of_le_of_height_ge hn h (by omega)).symm)
  let S : Set α := {T | L₀ ≤ T ∧ L₁ ≤ T ∧ F ⊥ T ≤ T}
  have hTS : ∀ E ∈ S, sInf S ≤ E := fun E hE => sInf_le hE
  have hL₀U : L₀ ≤ sInf S := le_sInf fun E hE => hE.1
  have hL₁U : L₁ ≤ sInf S := le_sInf fun E hE => hE.2.1
  have hφU : F ⊥ (sInf S) ≤ sInf S := le_sInf fun E hE => ((F ⊥).mono (hTS E hE)).trans hE.2.2
  set U := sInf S with hUdef
  have hUT : U ≤ T := hTS T ⟨hT₀, hT₁, hTp⟩
  -- step 1: `φ(U) ⊔ L₁` never reaches `L₀`
  have step1 : L₀ ≤ F ⊥ U ⊔ L₁ → False := by
    intro h
    have hle : F ⊥ U ⊔ L₁ ≤ U := sup_le hφU hL₁U
    have hE : F ⊥ U ⊔ L₁ ∈ S := ⟨h, le_sup_right, ((F ⊥).mono hle).trans le_sup_left⟩
    exact h01 (hL₀U.trans (hc₁ U (hTS _ hE)))
  have hL₀lt : L₀ < U := lt_of_le_of_ne hL₀U (fun e => h10 (e ▸ hL₁U))
  have hUh : 2 < height H U := by have := height_strictMono hn hL₀lt; omega
  -- step 2: a high `w ∈ [L₀, U]` with `φ(w) ⊔ L₀ ≤ w`, of least height
  have hex : ∃ n, ∃ w, L₀ ≤ w ∧ w ≤ U ∧ F ⊥ w ⊔ L₀ ≤ w ∧ 2 < height H w ∧ height H w = n :=
    ⟨_, U, hL₀U, le_rfl, sup_le hφU hL₀U, hUh, rfl⟩
  obtain ⟨w, hw1, hwU, hwp, hwh, hwn⟩ := Nat.find_spec hex
  have hvlow : height H (F ⊥ w ⊔ L₀) ≤ 2 := by
    by_contra hvh
    push_neg at hvh
    by_cases heq : F ⊥ w ⊔ L₀ = w
    · have := hc₀ w (le_of_eq heq.symm)
      have := (height_strictMono hn).monotone this; omega
    · have hlt := height_strictMono hn (lt_of_le_of_ne hwp heq)
      have hvp : F ⊥ (F ⊥ w ⊔ L₀) ⊔ L₀ ≤ F ⊥ w ⊔ L₀ :=
        sup_le (((F ⊥).mono hwp).trans le_sup_left) le_sup_right
      have := Nat.find_min' hex ⟨F ⊥ w ⊔ L₀, le_sup_right, hwp.trans hwU, hvp, hvh, rfl⟩
      omega
  have hvL : L₀ = F ⊥ w ⊔ L₀ := eq_of_le_of_height_ge hn le_sup_right (by rw [h₀]; exact hvlow)
  have hφw : F ⊥ w ≤ L₀ := hvL ▸ le_sup_left
  have hφw0 : F ⊥ w ≠ ⊥ := hne w hwh hw1
  have hφwU : F ⊥ w ≤ F ⊥ U := (F ⊥).mono hwU
  have h0 : 1 ≤ height H (F ⊥ w) := by
    have := height_strictMono hn (bot_lt_iff_ne_bot.2 hφw0); rw [height_bot_eq_zero] at this; omega
  have h2 : height H (F ⊥ w) ≤ 2 := by have := (height_strictMono hn).monotone hφw; omega
  have hbw : F ⊥ w = b := by
    rcases (show height H (F ⊥ w) = 1 ∨ height H (F ⊥ w) = 2 by omega) with h | h
    · by_contra hwb
      obtain ⟨e, -⟩ := join_of_two_atoms hn h hb hwb hφw hb₀ (by omega)
      exact (step1 (e ▸ sup_le (hφwU.trans le_sup_left) (hb₁.trans le_sup_right))).elim
    · exfalso
      have e : F ⊥ w = L₀ := eq_of_le_of_height_ge hn hφw (by omega)
      exact step1 ((e ▸ hφwU).trans le_sup_left)
  exact hbw ▸ hφwU.trans ((F ⊥).mono hUT)

/-- **No closed cycle.** A nonempty set of atoms, each below its own closed low element, each with a successor and a
predecessor in the set (on distinct elements), is impossible under ZT. -/
theorem noClosedCycle {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    (L : α → α) (S : Set α) (hSne : S.Nonempty)
    (hcl : ∀ c ∈ S, ∀ A, A ≤ F ⊥ A ⊔ L c → A ≤ L c) (hlow : ∀ c ∈ S, height H (L c) ≤ 2)
    (h1 : ∀ c ∈ S, height H c = 1) (hself : ∀ c ∈ S, c ≤ L c)
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ L c ∧ L e ≠ L c)
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ L p ∧ L c ≠ L p) : False := by
  classical
  -- every `L c` has height 2 and is `c ⊔ e` for a successor `e`
  have hline : ∀ c ∈ S, ∃ e ∈ S, e ≤ L c ∧ L e ≠ L c ∧ L c = c ⊔ e ∧ height H (L c) = 2 := by
    intro c hc
    obtain ⟨e, he, heL, hne'⟩ := hsucc c hc
    have hec : c ≠ e := fun h => hne' (h ▸ rfl)
    obtain ⟨hJ, h2⟩ := join_of_two_atoms hn (h1 c hc) (h1 e he) hec (hself c hc) heL (hlow c hc)
    exact ⟨e, he, heL, hne', hJ, h2⟩
  let P : Set α := {T | (∀ c ∈ S, L c ≤ T) ∧ F ⊥ T ≤ T}
  have hTP : ∀ E ∈ P, sInf P ≤ E := fun E hE => sInf_le hE
  have hLT : ∀ c ∈ S, L c ≤ sInf P := fun c hc => le_sInf fun E hE => hE.1 c hc
  have hφT : F ⊥ (sInf P) ≤ sInf P := le_sInf fun E hE => ((F ⊥).mono (hTP E hE)).trans hE.2
  set T := sInf P with hTdef
  -- each member lies below `φ(T)` (hinge at the lines `L p`, `L c`)
  have hcφ : ∀ c ∈ S, c ≤ F ⊥ T := by
    intro c hc
    obtain ⟨p, hp, hcp, hcpne⟩ := hpred c hc
    obtain ⟨-, -, -, -, -, hp2⟩ := hline p hp
    obtain ⟨-, -, -, -, -, hc2⟩ := hline c hc
    have hnle : ¬ L c ≤ L p := fun h => hcpne (eq_of_le_of_height_ge hn h (by omega))
    exact hinge hn (fun B hB _ => hne B hB) (hcl p hp) (hcl c hc) hp2 (hlow c hc) (h1 c hc) hcp (hself c hc)
      hnle (hLT p hp) (hLT c hc) hφT
  have hLφ : ∀ c ∈ S, L c ≤ F ⊥ T := by
    intro c hc
    obtain ⟨e, he, -, -, hJ, -⟩ := hline c hc
    rw [hJ]; exact sup_le (hcφ c hc) (hcφ e he)
  have hφP : F ⊥ T ∈ P := ⟨hLφ, (F ⊥).mono hφT⟩
  have hTφ : T ≤ F ⊥ T := hTP _ hφP
  obtain ⟨c, hc⟩ := hSne
  obtain ⟨e, he, -, hne', -, hc2⟩ := hline c hc
  have hTc : T ≤ L c := hcl c hc T (hTφ.trans le_sup_left)
  have heT : L e ≤ L c := (hLT e he).trans hTc
  obtain ⟨-, -, -, -, -, he2⟩ := hline e he
  exact hne' (eq_of_le_of_height_ge hn heT (by omega))

/-- **Pendant line.** In any family `𝓕` of closed elements of height 2 with two distinct members, under ZT, some
member `ℓ` has at most one HINGE atom (an atom of `ℓ` lying on another member of `𝓕`): two distinct atoms of `ℓ`
cannot both be hinges.  (The atom–line incidence graph of closed lines is a forest; `noClosedCycle` is a corollary in
spirit.)  Proof: `T` := least prefixed point above `⋃ 𝓕`; `hinge` puts every hinge atom below `φ(T)`; if every member
had two hinge atoms, every member would lie below `φ(T)`, so `T ≤ φ(T)`, `T ≤ ℓ₁` by closedness, and `ℓ₂ ≤ ℓ₁`. -/
theorem exists_pendant {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    (𝓕 : Set α) (hcl : ∀ ℓ ∈ 𝓕, ∀ A, A ≤ F ⊥ A ⊔ ℓ → A ≤ ℓ) (h2 : ∀ ℓ ∈ 𝓕, height H ℓ = 2)
    {ℓ₁ ℓ₂ : α} (h₁ : ℓ₁ ∈ 𝓕) (h₂ : ℓ₂ ∈ 𝓕) (h12 : ℓ₁ ≠ ℓ₂) :
    ∃ ℓ ∈ 𝓕, ∀ a b, height H a = 1 → height H b = 1 → a ≠ b → a ≤ ℓ → b ≤ ℓ →
      (∃ ℓ' ∈ 𝓕, ℓ' ≠ ℓ ∧ a ≤ ℓ') → (∃ ℓ' ∈ 𝓕, ℓ' ≠ ℓ ∧ b ≤ ℓ') → False := by
  classical
  by_contra hno
  push_neg at hno
  let P : Set α := {T | (∀ ℓ ∈ 𝓕, ℓ ≤ T) ∧ F ⊥ T ≤ T}
  have hTP : ∀ E ∈ P, sInf P ≤ E := fun E hE => sInf_le hE
  have hLT : ∀ ℓ ∈ 𝓕, ℓ ≤ sInf P := fun ℓ hℓ => le_sInf fun E hE => hE.1 ℓ hℓ
  have hφT : F ⊥ (sInf P) ≤ sInf P := le_sInf fun E hE => ((F ⊥).mono (hTP E hE)).trans hE.2
  set T := sInf P with hTdef
  have hinge' : ∀ ℓ ∈ 𝓕, ∀ a, height H a = 1 → a ≤ ℓ → (∃ ℓ' ∈ 𝓕, ℓ' ≠ ℓ ∧ a ≤ ℓ') → a ≤ F ⊥ T := by
    intro ℓ hℓ a ha haℓ ⟨ℓ', hℓ', hne', haℓ'⟩
    have hnle : ¬ ℓ ≤ ℓ' := fun h => hne' (eq_of_le_of_height_ge hn h (by rw [h2 ℓ hℓ, h2 ℓ' hℓ'])).symm
    exact hinge hn (fun B hB _ => hne B hB) (hcl ℓ' hℓ') (hcl ℓ hℓ) (h2 ℓ' hℓ') (le_of_eq (h2 ℓ hℓ)) ha
      haℓ' haℓ hnle (hLT ℓ' hℓ') (hLT ℓ hℓ) hφT
  have hLφ : ∀ ℓ ∈ 𝓕, ℓ ≤ F ⊥ T := by
    intro ℓ hℓ
    obtain ⟨a, b, ha, hb, hab, haℓ, hbℓ, hA, hB, -⟩ := hno ℓ hℓ
    obtain ⟨hJ, -⟩ := join_of_two_atoms hn ha hb hab haℓ hbℓ (le_of_eq (h2 ℓ hℓ))
    rw [hJ]; exact sup_le (hinge' ℓ hℓ a ha haℓ hA) (hinge' ℓ hℓ b hb hbℓ hB)
  have hTφ : T ≤ F ⊥ T := hTP _ ⟨hLφ, (F ⊥).mono hφT⟩
  have hT1 : T ≤ ℓ₁ := hcl ℓ₁ h₁ T (hTφ.trans le_sup_left)
  exact h12 (eq_of_le_of_height_ge hn ((hLT ℓ₂ h₂).trans hT1) (by rw [h2 ℓ₁ h₁, h2 ℓ₂ h₂])).symm

/-- **WalkAcyclic.** The self-colour walk has no directed cycle (ZT, `NoChain`, atoms with low landings). -/
theorem walk_acyclic {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    (Col : α → Prop) (hCol1 : ∀ x, Col x → height H x = 1) (k : α → ℕ)
    (hlow : ∀ x, Col x → height H ((F x)^[k x] (⊤ : α)) ≤ 2) (Sm : α → Set α) :
    ∀ x, ¬ Relation.TransGen (walkRel F H Col k Sm) x x := by
  intro x hx
  set r := walkRel F H Col k Sm with hr
  let S : Set α := {y | Relation.TransGen r y x ∧ Relation.TransGen r x y}
  -- successor and predecessor inside `S`
  have hsuccS : ∀ y ∈ S, ∃ z ∈ S, r z y := by
    rintro y ⟨hyx, hxy⟩
    obtain ⟨z, hxz, hzy⟩ := Relation.TransGen.tail'_iff.1 hxy
    exact ⟨z, ⟨Relation.TransGen.head hzy hyx, Relation.TransGen.trans_left hx hxz⟩, hzy⟩
  have hpredS : ∀ y ∈ S, ∃ z ∈ S, r y z := by
    rintro y ⟨hyx, hxy⟩
    obtain ⟨z, hyz, hzx⟩ := Relation.TransGen.head'_iff.1 hyx
    exact ⟨z, ⟨Relation.TransGen.trans_right hzx hx, Relation.TransGen.tail hxy hyz⟩, hyz⟩
  have hnode : ∀ y ∈ S, Col y ∧ y ≤ (F y)^[k y] (⊤ : α) := by
    intro y hy
    obtain ⟨z, -, hz⟩ := hsuccS y hy
    exact ⟨hz.1.1, hz.1.2.1⟩
  refine noClosedCycle hn hne (fun c => (F c)^[k c] (⊤ : α)) S ⟨x, hx, hx⟩
    (fun c _ A hA => land_capture le_rfl hA) (fun c hc => hlow c (hnode c hc).1)
    (fun c hc => hCol1 c (hnode c hc).1) (fun c hc => (hnode c hc).2) ?_ ?_
  · intro c hc
    obtain ⟨z, hz, hzc⟩ := hsuccS c hc
    exact ⟨z, hz, hzc.2.2.1, hzc.2.2.2.1⟩
  · intro c hc
    obtain ⟨z, hz, hcz⟩ := hpredS c hc
    exact ⟨z, hz, hcz.2.2.1, hcz.2.2.2.1⟩

/-- **SelfStarLand** (finite lattices), now unconditional: some node's landing is a star. -/
theorem selfStarLand [Finite α] {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    (Col : α → Prop) (hCol1 : ∀ x, Col x → height H x = 1) (k : α → ℕ)
    (hlow : ∀ x, Col x → height H ((F x)^[k x] (⊤ : α)) ≤ 2)
    (hCG : ∀ x, Col x → ∃ d, Col d ∧ d ≠ x ∧ d ≤ (F x)^[k x] (⊤ : α))
    (hkb : ∀ x y, Col x → Col y → y ≤ (F x)^[k x] (⊤ : α) →
      ∃ e, Col e ∧ e ≤ (F x)^[k x] (⊤ : α) ∧ e ≤ (F y)^[k y] (⊤ : α))
    (hNF : ∀ x, Col x → F ⊥ ((F x)^[k x] (⊤ : α)) ≠ x)
    (Sm : α → Set α) (hSm : ∀ m, ∀ q ∈ Sm m, height H q = 1 ∧ q ≤ m)
    (hSdef : ∀ q m, Col q → q ≤ m → (F q)^[k q] (⊤ : α) = m → q ∈ Sm m)
    (hnode : ∃ x, Col x ∧ x ≤ (F x)^[k x] (⊤ : α) ∧ F ⊥ ((F x)^[k x] (⊤ : α)) = ⊥) :
    ∃ c, (Col c ∧ c ≤ (F c)^[k c] (⊤ : α) ∧ F ⊥ ((F c)^[k c] (⊤ : α)) = ⊥) ∧
      ∀ τ, Col τ → τ ≤ (F c)^[k c] (⊤ : α) → (∃ X, 2 < height H X ∧ F ⊥ X = τ) →
        τ ∉ Sm ((F c)^[k c] (⊤ : α)) → ∃ q ∈ Sm ((F c)^[k c] (⊤ : α)), q ≤ (F τ)^[k τ] (⊤ : α) :=
  selfStarLand_of_acyclic hn ha hne Col hCol1 k hlow hCG hkb hNF Sm hSm hSdef
    (walk_acyclic hn hne Col hCol1 k hlow Sm) hnode

/-- **KEdge** (finite lattices, repository terms): `a(⊥) = ⊥`, ZT, ColourGain at every colour, exit colours are
colours, NoFix, and NO K-edge bad pair (`hkb`) give a self-colour landing in `Z` that is a star.  Contrapositive:
NoFix ∧ no star (at a self-colour landing in `Z`) ⟹ some bad pair is a K-edge. -/
theorem selfStarLand_exists [Finite α] {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    (Col : α → Prop) (hCol1 : ∀ x, Col x → height H x = 1) (k : α → ℕ)
    (hlow : ∀ x, Col x → height H ((F x)^[k x] (⊤ : α)) ≤ 2)
    (hCG : ∀ x, Col x → ∃ d, Col d ∧ d ≠ x ∧ d ≤ (F x)^[k x] (⊤ : α))
    (hkb : ∀ x y, Col x → Col y → y ≤ (F x)^[k x] (⊤ : α) →
      ∃ e, Col e ∧ e ≤ (F x)^[k x] (⊤ : α) ∧ e ≤ (F y)^[k y] (⊤ : α))
    (hexCol : ∀ x, Col x → F ⊥ ((F x)^[k x] (⊤ : α)) ≠ ⊥ → Col (F ⊥ ((F x)^[k x] (⊤ : α))))
    (hNF : ∀ x, Col x → F ⊥ ((F x)^[k x] (⊤ : α)) ≠ x)
    (Sm : α → Set α) (hSm : ∀ m, ∀ q ∈ Sm m, height H q = 1 ∧ q ≤ m)
    (hSdef : ∀ q m, Col q → q ≤ m → (F q)^[k q] (⊤ : α) = m → q ∈ Sm m)
    {c₀ : α} (hc₀ : Col c₀) :
    ∃ c, (Col c ∧ c ≤ (F c)^[k c] (⊤ : α) ∧ F ⊥ ((F c)^[k c] (⊤ : α)) = ⊥) ∧
      ∀ τ, Col τ → τ ≤ (F c)^[k c] (⊤ : α) → (∃ X, 2 < height H X ∧ F ⊥ X = τ) →
        τ ∉ Sm ((F c)^[k c] (⊤ : α)) → ∃ q ∈ Sm ((F c)^[k c] (⊤ : α)), q ≤ (F τ)^[k τ] (⊤ : α) :=
  selfStarLand hn ha hne Col hCol1 k hlow hCG hkb hNF Sm hSm hSdef
    (selfZExist hn ha hne Col hCol1 k hlow hc₀ (hCG c₀ hc₀) hkb hexCol hNF)

/-- **CertAtom ⟸ KHint** (W0, finite lattices): if every K-EDGE pair of colours shares a colour (`c′ ≤ λ(c)` ⟹ some
colour lies below `λ(c)` and `λ(c′)`), some atom of `R_1` is μ-fixed.  Strictly weaker hypothesis than `hint` (which asks
it of every pair): `selfStarLand_exists` turns NoFix + KHint into a star at a self-colour landing in `Z`, and `star_W0`
forbids stars in W0. -/
theorem certAtom_of_kHint [Finite α] {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    (hkh : ∀ c c' : α, height H c = 1 → F ⊥ c = ⊥ → (∃ w, F ⊥ w = c) →
      height H c' = 1 → F ⊥ c' = ⊥ → (∃ w, F ⊥ w = c') → ∀ k k',
      height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      height H ((F c')^[k'] (⊤ : α)) ≤ 2 → (∀ j < k', 2 < height H ((F c')^[j] (⊤ : α))) →
      c' ≤ (F c)^[k] (⊤ : α) →
      ∃ u, height H u = 1 ∧ F ⊥ u = ⊥ ∧ (∃ w, F ⊥ w = u) ∧ u ≤ (F c)^[k] (⊤ : α) ∧ u ≤ (F c')^[k'] (⊤ : α)) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 ∧
      (∀ j < k, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[k] (⊤ : α)) = q := by
  classical
  by_contra hno
  have hR12 : Rk F 1 ⊆ Rk F 2 := Rk_mono (F := F) (by norm_num)
  have hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2 := fun z hz => hk2 z (hR12 ((mem_one_iff ha).2 hz))
  have hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥ := fun B hB h => by have := hZT B h; omega
  have hTa : ∀ x ∈ Rk F 1, ∀ y, 2 < height H y → ¬ y ≤ F x y := fun x hx y hy hc => by
    have := hk2 y (mem_succ_of_cell (k := 1) hx le_rfl (Or.inr hc)); omega
  have hland : ∀ z, F ⊥ z = ⊥ → ∃ i, height H ((F z)^[i] (⊤ : α)) ≤ 2 ∧
      ∀ j < i, 2 < height H ((F z)^[j] (⊤ : α)) := fun z hz =>
    exists_first_low ((ta_iff_lands hn _).1 (hTa _ ((mem_one_iff ha).2 hz)))
  let kk : α → ℕ := fun x => if h : F ⊥ x = ⊥ then Classical.choose (hland x h) else 0
  have hkk : ∀ x, F ⊥ x = ⊥ → height H ((F x)^[kk x] (⊤ : α)) ≤ 2 ∧
      ∀ j < kk x, 2 < height H ((F x)^[j] (⊤ : α)) := by
    intro x hx
    have e : kk x = Classical.choose (hland x hx) := dif_pos hx
    rw [e]; exact Classical.choose_spec (hland x hx)
  let Col : α → Prop := fun u => height H u = 1 ∧ F ⊥ u = ⊥ ∧ ∃ w, F ⊥ w = u
  have hCG : ∀ x, Col x → ∃ d, Col d ∧ d ≠ x ∧ d ≤ (F x)^[kk x] (⊤ : α) := by
    intro x hx
    obtain ⟨w, hw1, hw0, hwL, hwx⟩ := colourGain hn ha hk2 htop hno (hkk x hx.2.1).1 (hkk x hx.2.1).2
    exact ⟨F ⊥ w, ⟨hw1, hw0, w, rfl⟩, fun e => hwx (e ▸ le_rfl), hwL⟩
  have hkb : ∀ x y, Col x → Col y → y ≤ (F x)^[kk x] (⊤ : α) →
      ∃ e, Col e ∧ e ≤ (F x)^[kk x] (⊤ : α) ∧ e ≤ (F y)^[kk y] (⊤ : α) := by
    intro x y hx hy hyx
    obtain ⟨u, hu1, hu0, huw, hux, huy⟩ := hkh x y hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2 (kk x) (kk y)
      (hkk x hx.2.1).1 (hkk x hx.2.1).2 (hkk y hy.2.1).1 (hkk y hy.2.1).2 hyx
    exact ⟨u, ⟨hu1, hu0, huw⟩, hux, huy⟩
  have hexCol : ∀ x, Col x → F ⊥ ((F x)^[kk x] (⊤ : α)) ≠ ⊥ → Col (F ⊥ ((F x)^[kk x] (⊤ : α))) := by
    intro x hx hex
    obtain ⟨-, h1, h0⟩ := exit_atom hn hk2 ha ((mem_one_iff ha).2 hx.2.1) htop (hkk x hx.2.1).1
      (hkk x hx.2.1).2 hex
    exact ⟨h1, h0, _, rfl⟩
  have hNF : ∀ x, Col x → F ⊥ ((F x)^[kk x] (⊤ : α)) ≠ x := fun x hx e =>
    hno ⟨x, (mem_one_iff ha).2 hx.2.1, hx.1, kk x, (hkk x hx.2.1).1, (hkk x hx.2.1).2, e⟩
  let Sm : α → Set α := fun m => {q | height H q = 1 ∧ q ≤ m ∧ Col q ∧ (F q)^[kk q] (⊤ : α) = m}
  -- a colour exists (ColourGain at row `⊥`)
  have hb0 : F ⊥ (⊥ : α) = ⊥ := bot_bot_of_a ha
  obtain ⟨w₀, hw₀1, hw₀0, -, -⟩ := colourGain hn ha hk2 htop hno (hkk ⊥ hb0).1 (hkk ⊥ hb0).2
  obtain ⟨c, ⟨hcC, hcs, hc0⟩, hstar⟩ := selfStarLand_exists hn ha hne Col (fun x hx => hx.1) kk
    (fun x hx => (hkk x hx.2.1).1) hCG hkb hexCol hNF Sm (fun m q hq => ⟨hq.1, hq.2.1⟩)
    (fun q m hq hqm hL => ⟨hq.1, hqm, hq, hL⟩) (c₀ := F ⊥ w₀) ⟨hw₀1, hw₀0, w₀, rfl⟩
  set m := (F c)^[kk c] (⊤ : α) with hmdef
  obtain ⟨d, hd, hdc, hdm⟩ := hCG c hcC
  have hm2 : height H m = 2 := (join_of_two_atoms hn hd.1 hcC.1 hdc hdm hcs (hkk c hcC.2.1).1).2
  refine star_W0 hn ha hk2 htop hc0 hm2 (Sm m) (fun q hq => hq.1) (fun q hq => hq.2.1)
    (fun q hq => ⟨kk q, hq.2.2.2⟩) ⟨c, hcC.1, hcs, hcC, rfl⟩ ?_
  intro X hX h1 hle hnS
  have hτ0 : F ⊥ (F ⊥ X) = ⊥ := le_bot_iff.1 (((F ⊥).mono hle).trans (le_of_eq hc0))
  obtain ⟨q, hq, hqL⟩ := hstar (F ⊥ X) ⟨h1, hτ0, X, rfl⟩ hle ⟨X, hX, rfl⟩ hnS
  exact ⟨q, hq, kk (F ⊥ X), (hkk _ hτ0).1, hqL⟩

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.hinge
#print axioms Mordor.OrbitHeight.noClosedCycle
#print axioms Mordor.OrbitHeight.exists_pendant
#print axioms Mordor.OrbitHeight.walk_acyclic
#print axioms Mordor.OrbitHeight.selfStarLand
#print axioms Mordor.OrbitHeight.selfStarLand_exists
#print axioms Mordor.OrbitHeight.certAtom_of_kHint
