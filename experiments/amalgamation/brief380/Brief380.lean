import Mordor

/-!
# Brief run 50 (brief380): payoff and normal-form lemmas

* `exists_nonbare_of_isolation`, `bridge_of_bareIsolation`, `top_mem_two_of_bareIsolation`: **BareIsolation ⟹
  EdgeJoinBridge ⟹ ⊤ ∈ R_2**. On a cycle `z : ZMod m → α` with lines `L`, if no two consecutive edges are bare (no
  bridge below `L i ⊔ L (i+1)`), then some edge join carries a bridge, so `⊤ ∈ R_2`. (Conditional lemmas: their
  hypothesis BareIsolation(2) is refuted, cex/b380_bareisolation_k2_c718_14.json.)
* `edgeJoinBridge_or_rigid`: **TallJoinBridge reduction.** If every edge whose join has height `≥ k + 3` carries a
  bridge below its join, then a cycle either has a bridged edge join or is *rigid*: every edge join has height exactly
  `k + 2` and is bare. (Conditional lemma: TallJoinBridge(2) is refuted, cex/b380_talljoin_k2_c718_14.json.)
* `join_height_ge`: two distinct lines of height `k + 1` join at height `≥ k + 2` (every edge join is high).
* `tightJoin_hinge`, `tightJoin_le_edge`: **the tight-join normal form.** At an edge whose join `J = L₀ ⊔ L₁` has height
  exactly `k + 2` and is `F s`-prefixed, the hinge column is `J` itself: `F s J ≤ L₀`, `s < F s J ⊔ s ≤ b`; so
  `F s J ≤ b` (at `k = 2`, `s = ⊥`: `F(⊥, J)` is a nonzero point below the edge target).
* `atomPin_contra`: **payoff of AtomPin(2) (contradiction mode).** Under `HU_1` (`HU F H k 1`) no point `a` of height
  `≤ 1` below an edge join `J = L₀ ⊔ L₁` (distinct lines of height `k + 1`) has `F a J ≤ a`; so an all-bare cycle that
  forces such a pinned point in the relaxation `HU_0` is impossible under `HU_1`.
* `joinFull_of_highFull`: HighFull (every `x` of height `≥ k + 2` is full) makes every edge join full. (Conditional:
  HighFull(2) is refuted, cex/b380_highfull_k2_c7_18.json.)
* `edgeJoinFull_top_iff`: **audit.** EdgeJoinFull with the edge element `J ≡ ⊤` is exactly TopBandA's contrapositive
  (given that every cycle has an edge): the placement `topBandA_of_edgeJoinFull` uses nothing of `J`.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- Abstract payoff: on a cyclic sequence, if no two consecutive edges are bare, some edge is not bare. -/
theorem exists_nonbare_of_isolation {β : Type*} {m : ℕ} [NeZero m] (z : ZMod m → β) (Bare : β → β → Prop)
    (hiso : ∀ i : ZMod m, ¬ (Bare (z i) (z (i + 1)) ∧ Bare (z (i + 1)) (z (i + 1 + 1)))) :
    ∃ i : ZMod m, ¬ Bare (z i) (z (i + 1)) := by
  by_contra h
  push_neg at h
  exact hiso 0 ⟨h 0, h (0 + 1)⟩

/-- **BareIsolation(2) ⟹ EdgeJoinBridge(2)** on a cycle with lines `L` (`L i` the line of row `i`): if no two
consecutive edges have bridge-free joins, some edge join lies above a bridge. -/
theorem bridge_of_bareIsolation {m : ℕ} [NeZero m] (L : ZMod m → α)
    (hiso : ∀ i : ZMod m, ¬ ((∀ r, F ⊥ r = ⊥ → F r (⊤ : α) = ⊤ → ¬ r ≤ L i ⊔ L (i + 1)) ∧
      (∀ r, F ⊥ r = ⊥ → F r (⊤ : α) = ⊤ → ¬ r ≤ L (i + 1) ⊔ L (i + 1 + 1)))) :
    ∃ i : ZMod m, ∃ r, F ⊥ r = ⊥ ∧ F r (⊤ : α) = ⊤ ∧ r ≤ L i ⊔ L (i + 1) := by
  obtain ⟨i, hi⟩ := exists_nonbare_of_isolation (β := ZMod m) id
    (fun i j => ∀ r, F ⊥ r = ⊥ → F r (⊤ : α) = ⊤ → ¬ r ≤ L i ⊔ L j) hiso
  push_neg at hi
  exact ⟨i, hi⟩

/-- **BareIsolation(2) ⟹ ⊤ ∈ R_2** (hence the cycle is excluded by TopBandK(2)'s hypothesis `⊤ ∉ R_2`). -/
theorem top_mem_two_of_bareIsolation {m : ℕ} [NeZero m] (L : ZMod m → α)
    (hiso : ∀ i : ZMod m, ¬ ((∀ r, F ⊥ r = ⊥ → F r (⊤ : α) = ⊤ → ¬ r ≤ L i ⊔ L (i + 1)) ∧
      (∀ r, F ⊥ r = ⊥ → F r (⊤ : α) = ⊤ → ¬ r ≤ L (i + 1) ⊔ L (i + 1 + 1)))) :
    (⊤ : α) ∈ Rk F 2 := by
  obtain ⟨-, r, hb, hf, -⟩ := bridge_of_bareIsolation (F := F) L hiso
  exact top_mem_two_of_bridge hb hf

/-- Two distinct elements of height `k + 1` join at height `≥ k + 2`. -/
theorem join_height_ge {H k : ℕ} (hn : NoChain α (H + 1)) {L₀ L₁ : α} (h₀ : height H L₀ = k + 1)
    (h₁ : height H L₁ = k + 1) (hne : L₀ ≠ L₁) : k + 2 ≤ height H (L₀ ⊔ L₁) := by
  have hlt : L₀ < L₀ ⊔ L₁ := lt_of_le_of_ne le_sup_left (fun e => hne
    (eq_of_le_of_height_ge hn (e ▸ le_sup_right : L₁ ≤ L₀) (by omega)).symm)
  have := height_strictMono hn hlt
  omega

/-- **Tight-join normal form (hinge at `T = J`).** If the join `J = L₀ ⊔ L₁` of an edge's two lines has height
exactly `k + 2` and is `F s`-prefixed, the hinge column of `hingeK_gen_w` is `J` itself. -/
theorem tightJoin_hinge {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ L₁ b : α}
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → ¬ F s B ≤ s)
    (hc₀ : ∀ A, A ≤ F s A ⊔ L₀ → A ≤ L₀) (hc₁ : ∀ A, A ≤ F s A ⊔ L₁ → A ≤ L₁)
    (h₀ : height H L₀ = k + 1) (h₁ : height H L₁ ≤ k + 1) (hb : height H b = k) (hsb : s ≤ b)
    (hb₀ : b ≤ L₀) (hb₁ : b ≤ L₁) (h10 : ¬ L₁ ≤ L₀)
    (hJ : height H (L₀ ⊔ L₁) ≤ k + 2) (hJp : F s (L₀ ⊔ L₁) ≤ L₀ ⊔ L₁) :
    F s (L₀ ⊔ L₁) ≤ L₀ ∧ s < F s (L₀ ⊔ L₁) ⊔ s ∧ F s (L₀ ⊔ L₁) ⊔ s ≤ b := by
  obtain ⟨w, hw0, hwT, hwh, hφw, hsψ, hψb⟩ :=
    hingeK_gen_w hn hne hc₀ hc₁ h₀ h₁ hb hsb hb₀ hb₁ h10 le_sup_left le_sup_right hJp
  have e : w = L₀ ⊔ L₁ := eq_of_le_of_height_ge hn hwT (by omega)
  subst e
  exact ⟨hφw, hsψ, hψb⟩

/-- **At a tight join, row `s` sends the join below the edge target `b`** (at `k = 2`, `s = ⊥`, `b = e`:
`⊥ < F(⊥, J) ≤ e`). -/
theorem tightJoin_le_edge {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ L₁ b : α}
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → ¬ F s B ≤ s)
    (hc₀ : ∀ A, A ≤ F s A ⊔ L₀ → A ≤ L₀) (hc₁ : ∀ A, A ≤ F s A ⊔ L₁ → A ≤ L₁)
    (h₀ : height H L₀ = k + 1) (h₁ : height H L₁ ≤ k + 1) (hb : height H b = k) (hsb : s ≤ b)
    (hb₀ : b ≤ L₀) (hb₁ : b ≤ L₁) (h10 : ¬ L₁ ≤ L₀)
    (hJ : height H (L₀ ⊔ L₁) ≤ k + 2) (hJp : F s (L₀ ⊔ L₁) ≤ L₀ ⊔ L₁) :
    F s (L₀ ⊔ L₁) ≤ b ∧ ¬ F s (L₀ ⊔ L₁) ≤ s := by
  obtain ⟨-, hsψ, hψb⟩ := tightJoin_hinge hn hne hc₀ hc₁ h₀ h₁ hb hsb hb₀ hb₁ h10 hJ hJp
  refine ⟨le_sup_left.trans hψb, fun h => ?_⟩
  exact (lt_irrefl s) (lt_of_lt_of_le hsψ (sup_le h le_rfl))

/-- **Two consecutive tight joins pin the middle line.** For a path `c → e → f` with lines `Lc, Le, Lf` (all of height
`k + 1`, `e = ` the point shared by `Lc, Le`, `f` the point shared by `Le, Lf`), if both joins `Lc ⊔ Le` and
`Le ⊔ Lf` have height `≤ k + 2` and are `F s`-prefixed, then `F s Le ≤ e ⊓ f`. At `k = 2`, `s = ⊥`: in a run of two
tight edges the middle line is flat over `⊥` as soon as the two edge targets meet in `⊥`. (The hinge is applied with
`L₀ = Le` at both edges.) -/
theorem middle_le_edgeMeet {H k : ℕ} (hn : NoChain α (H + 1)) {s Lc Le Lf e f : α}
    (hne : ∀ B, k + 1 < height H B → Le ≤ B → ¬ F s B ≤ s)
    (hcc : ∀ A, A ≤ F s A ⊔ Lc → A ≤ Lc) (hce : ∀ A, A ≤ F s A ⊔ Le → A ≤ Le)
    (hcf : ∀ A, A ≤ F s A ⊔ Lf → A ≤ Lf)
    (hc : height H Lc = k + 1) (he' : height H Le = k + 1) (hf' : height H Lf = k + 1)
    (he : height H e = k) (hf : height H f = k) (hse : s ≤ e) (hsf : s ≤ f)
    (heLc : e ≤ Lc) (heLe : e ≤ Le) (hfLe : f ≤ Le) (hfLf : f ≤ Lf) (hcLe : ¬ Lc ≤ Le) (hfLe' : ¬ Lf ≤ Le)
    (hJ1 : height H (Le ⊔ Lc) ≤ k + 2) (hJ1p : F s (Le ⊔ Lc) ≤ Le ⊔ Lc)
    (hJ2 : height H (Le ⊔ Lf) ≤ k + 2) (hJ2p : F s (Le ⊔ Lf) ≤ Le ⊔ Lf) :
    F s Le ≤ e ⊓ f := by
  have h1 := (tightJoin_le_edge hn hne hce hcc he' hc.le he hse heLe heLc hcLe hJ1 hJ1p).1
  have h2 := (tightJoin_le_edge hn hne hce hcf he' hf'.le hf hsf hfLe hfLf hfLe' hJ2 hJ2p).1
  exact le_inf (((F s).mono le_sup_left).trans h1) (((F s).mono le_sup_left).trans h2)

/-- **TallJoinBridge reduction.** On a cycle with lines `L : ZMod m → α` of height `k + 1`, consecutive lines distinct,
if every tall edge join (height `≥ k + 3`) lies above a bridge, then either some edge join lies above a bridge
(EdgeJoinBridge holds on this cycle) or the cycle is rigid: every edge join has height exactly `k + 2` and none lies
above a bridge. -/
theorem edgeJoinBridge_or_rigid {H k m : ℕ} (hn : NoChain α (H + 1)) (L : ZMod m → α)
    (hL : ∀ i, height H (L i) = k + 1) (hne : ∀ i, L i ≠ L (i + 1))
    (hTJ : ∀ i, k + 3 ≤ height H (L i ⊔ L (i + 1)) →
      ∃ r, F ⊥ r = ⊥ ∧ F r (⊤ : α) = ⊤ ∧ r ≤ L i ⊔ L (i + 1)) :
    (∃ i, ∃ r, F ⊥ r = ⊥ ∧ F r (⊤ : α) = ⊤ ∧ r ≤ L i ⊔ L (i + 1)) ∨
      ∀ i, height H (L i ⊔ L (i + 1)) = k + 2 ∧
        ∀ r, F ⊥ r = ⊥ → F r (⊤ : α) = ⊤ → ¬ r ≤ L i ⊔ L (i + 1) := by
  by_cases hb : ∃ i, ∃ r, F ⊥ r = ⊥ ∧ F r (⊤ : α) = ⊤ ∧ r ≤ L i ⊔ L (i + 1)
  · exact Or.inl hb
  · right
    intro i
    have hbi : ∀ r, F ⊥ r = ⊥ → F r (⊤ : α) = ⊤ → ¬ r ≤ L i ⊔ L (i + 1) :=
      fun r h1 h2 h3 => hb ⟨i, r, h1, h2, h3⟩
    have hge := join_height_ge hn (hL i) (hL (i + 1)) (hne i)
    refine ⟨?_, hbi⟩
    by_contra hneq
    obtain ⟨r, h1, h2, h3⟩ := hTJ i (by omega)
    exact hbi r h1 h2 h3

/-- **AtomPin payoff.** Under `HU_1`, a point of height `≤ 1` below an edge join is never pinned by its own row at
that join: HT at `a` with the column `J` (height `≥ k + 2` by `join_height_ge`). -/
theorem atomPin_contra {H k : ℕ} (hn : NoChain α (H + 1)) (hu : HU F H k 1) {L₀ L₁ a : α}
    (h₀ : height H L₀ = k + 1) (h₁ : height H L₁ = k + 1) (hne : L₀ ≠ L₁) (ha : height H a ≤ 1)
    (haJ : a ≤ L₀ ⊔ L₁) (hfix : F a (L₀ ⊔ L₁) ≤ a) : False :=
  hu a ha _ haJ (by have := join_height_ge hn h₀ h₁ hne; omega) hfix

/-- **HighFull ⟹ every edge join is full.** -/
theorem joinFull_of_highFull {H k : ℕ} (hn : NoChain α (H + 1))
    (hHF : ∀ x : α, k + 2 ≤ height H x → F x (⊤ : α) = ⊤) {L₀ L₁ : α} (h₀ : height H L₀ = k + 1)
    (h₁ : height H L₁ = k + 1) (hne : L₀ ≠ L₁) : F (L₀ ⊔ L₁) (⊤ : α) = ⊤ :=
  hHF _ (join_height_ge hn h₀ h₁ hne)

/-- **Audit: EdgeJoinFull at `J ≡ ⊤` is TopBandA's contrapositive.** Given that every cycle has an edge, "every cycle
has an edge with a full row of `R_{k−1}` below `⊤`" says exactly "a cycle forces a full row in `R_{k−1}`". So the
placement `topBandA_of_edgeJoinFull` uses nothing of the edge element `J`; a localisation `r ≤ J c e` can only be
used by a proof, never by the placement. -/
theorem edgeJoinFull_top_iff {k : ℕ} (P : Prop) (IsCyc : Set α → Prop) (Edge : α → α → Prop)
    (hedge : ∀ S, IsCyc S → ∃ c ∈ S, ∃ e ∈ S, Edge c e) :
    (P → ∀ S, IsCyc S → ∃ c ∈ S, ∃ e ∈ S, Edge c e ∧ ∃ r ∈ Rk F (k - 1), F r (⊤ : α) = ⊤ ∧ r ≤ ⊤) ↔
      (P → (∃ S, IsCyc S) → ∃ r ∈ Rk F (k - 1), F r (⊤ : α) = ⊤) := by
  constructor
  · rintro h hP ⟨S, hS⟩
    obtain ⟨-, -, -, -, -, r, hr, hf, -⟩ := h hP S hS
    exact ⟨r, hr, hf⟩
  · intro h hP S hS
    obtain ⟨c, hc, e, he, hce⟩ := hedge S hS
    obtain ⟨r, hr, hf⟩ := h hP ⟨S, hS⟩
    exact ⟨c, hc, e, he, hce, r, hr, hf, le_top⟩

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.exists_nonbare_of_isolation
#print axioms Mordor.OrbitHeight.bridge_of_bareIsolation
#print axioms Mordor.OrbitHeight.top_mem_two_of_bareIsolation
#print axioms Mordor.OrbitHeight.join_height_ge
#print axioms Mordor.OrbitHeight.tightJoin_hinge
#print axioms Mordor.OrbitHeight.tightJoin_le_edge
#print axioms Mordor.OrbitHeight.joinFull_of_highFull
#print axioms Mordor.OrbitHeight.edgeJoinFull_top_iff
#print axioms Mordor.OrbitHeight.middle_le_edgeMeet
#print axioms Mordor.OrbitHeight.edgeJoinBridge_or_rigid
#print axioms Mordor.OrbitHeight.atomPin_contra
