import Mordor

/-!
# Hinge410: ladder-audit lemmas of brief run 62 (brief410)

Uses `hingeTop_spec`, `hingeTop_le` (QDom.lean): `hingeTop F s L₀ L₁` is the least `F s`-prefixed bound of `L₀, L₁`.
* `hingeOut_iff_top` (**HingeTop normal form**): the hinge outputs of HingeOut-BJ(2) at *every* `F t`-prefixed
  `T ≥ λ_p ⊔ λ_c` are equivalent to the single output at `T = hingeTop F t λ_p λ_c`.
* `jout_of_low`: an output at the hinge top gives the output at any `J` above the hinge top ("JOut" at that item).
* `le_of_jout` (**propagation**): for `x` with `F x J ≤ x`, an item with `t ≤ x` and `c ≤ F t J ⊔ t` has `c ≤ x`.
* `prefixed_of_le_below`: if `F x J ≤ x ≤ J` and `t ≤ x` then `J` itself is `F t`-prefixed (so the HO output at `T = J`
  applies to every item whose atom lies below `x`).
* `noClosedCycle_of_hingeOut`: `noClosedCycleK_region` (HingeRegion.lean) with HT replaced by the hinge outputs at the
  hinge tops: a nonempty set of height-`k` points over one `s`, each with a successor and a predecessor inside it,
  lines closed for `F s`, all hinge outputs present: impossible. So HingeOut excludes one-atom closed sub-cycles (OAF).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **HingeTop normal form.** Outputs at every `F s`-prefixed bound of the two lines iff the output at the hinge top. -/
theorem hingeOut_iff_top {s L₀ L₁ c : α} :
    (∀ T, L₀ ≤ T → L₁ ≤ T → F s T ≤ T → c ≤ F s T ⊔ s) ↔ c ≤ F s (hingeTop F s L₀ L₁) ⊔ s := by
  constructor
  · intro h
    obtain ⟨a, b, d⟩ := hingeTop_spec (F := F) s L₀ L₁
    exact h _ a b d
  · intro h T h₀ h₁ hT
    exact h.trans (sup_le_sup_right ((F s).mono (hingeTop_le h₀ h₁ hT)) s)

/-- An output at the hinge top gives the output at every `J` above the hinge top. -/
theorem jout_of_low {s L₀ L₁ c J : α} (hout : c ≤ F s (hingeTop F s L₀ L₁) ⊔ s)
    (hlow : hingeTop F s L₀ L₁ ≤ J) : c ≤ F s J ⊔ s :=
  hout.trans (sup_le_sup_right ((F s).mono hlow) s)

/-- **Propagation.** At a column-`J` prefixed `x`, an item whose atom lies below `x` and whose output holds at `J`
has its target below `x`. -/
theorem le_of_jout {x J t c : α} (hx : F x J ≤ x) (htx : t ≤ x) (hout : c ≤ F t J ⊔ t) : c ≤ x :=
  hout.trans (sup_le (((F.mono htx) J).trans hx) htx)

/-- Below `J`, the column `J` is `F t`-prefixed at every `t ≤ x`. -/
theorem prefixed_of_le_below {x J t : α} (hx : F x J ≤ x) (hxJ : x ≤ J) (htx : t ≤ x) : F t J ≤ J :=
  ((F.mono htx) J).trans (hx.trans hxJ)

/-- **HingeOut excludes one-atom closed sub-cycles.** `noClosedCycleK_region` with the HT hypothesis replaced by the
hinge outputs at the hinge tops of the edges of the set. -/
theorem noClosedCycle_of_hingeOut {H k : ℕ} (hn : NoChain α (H + 1)) {s : α}
    (L : α → α) (S : Set α) (hSne : S.Nonempty)
    (hout : ∀ p ∈ S, ∀ c ∈ S, c ≤ L p → L c ≠ L p → c ≤ F s (hingeTop F s (L p) (L c)) ⊔ s)
    (hcl : ∀ c ∈ S, ∀ A, A ≤ F s A ⊔ L c → A ≤ L c) (hlow : ∀ c ∈ S, height H (L c) ≤ k + 1)
    (hk : ∀ c ∈ S, height H c = k) (hsc : ∀ c ∈ S, s ≤ c) (hself : ∀ c ∈ S, c ≤ L c)
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ L c ∧ L e ≠ L c)
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ L p ∧ L c ≠ L p) : False := by
  classical
  have hline : ∀ c ∈ S, ∃ e ∈ S, L e ≠ L c ∧ L c = c ⊔ e ∧ height H (L c) = k + 1 := by
    intro c hc
    obtain ⟨e, he, heL, hne'⟩ := hsucc c hc
    have hec : c ≠ e := fun h => hne' (h ▸ rfl)
    have hlt : c < c ⊔ e := by
      refine lt_of_le_of_ne le_sup_left (fun h => hec ?_)
      exact (eq_of_le_of_height_ge hn (le_sup_right.trans h.symm.le) (by rw [hk c hc, hk e he])).symm
    have h1 := height_strictMono hn hlt
    have hle : c ⊔ e ≤ L c := sup_le (hself c hc) heL
    have hlc := hlow c hc
    have hkc := hk c hc
    have e2 := eq_of_le_of_height_ge hn hle (by omega)
    have h2 : height H (L c) = k + 1 := by rw [← e2]; have := (height_strictMono hn).monotone hle; omega
    exact ⟨e, he, hne', e2.symm, h2⟩
  let P : Set α := {T | (∀ c ∈ S, L c ≤ T) ∧ F s T ≤ T}
  have hTP : ∀ E ∈ P, sInf P ≤ E := fun E hE => sInf_le hE
  have hLT : ∀ c ∈ S, L c ≤ sInf P := fun c hc => le_sInf fun E hE => hE.1 c hc
  have hφT : F s (sInf P) ≤ sInf P := le_sInf fun E hE => ((F s).mono (hTP E hE)).trans hE.2
  set T := sInf P with hTdef
  have hcφ : ∀ c ∈ S, c ≤ F s T ⊔ s := by
    intro c hc
    obtain ⟨p, hp, hcp, hcpne⟩ := hpred c hc
    exact hingeOut_iff_top.mpr (hout p hp c hc hcp hcpne) T (hLT p hp) (hLT c hc) hφT
  have hLφ : ∀ c ∈ S, L c ≤ F s T ⊔ s := by
    intro c hc
    obtain ⟨e, he, -, hJ, -⟩ := hline c hc
    rw [hJ]; exact sup_le (hcφ c hc) (hcφ e he)
  obtain ⟨c₀, hc₀⟩ := hSne
  have hsT : s ≤ T := (hsc c₀ hc₀).trans ((hself c₀ hc₀).trans (hLT c₀ hc₀))
  have hφP : F s T ⊔ s ∈ P := ⟨hLφ, ((F s).mono (sup_le hφT hsT)).trans le_sup_left⟩
  have hTφ : T ≤ F s T ⊔ s := hTP _ hφP
  obtain ⟨e, he, hne', -, -⟩ := hline c₀ hc₀
  have hsL : s ≤ L c₀ := (hsc c₀ hc₀).trans (hself c₀ hc₀)
  have hTc : T ≤ L c₀ := hcl c₀ hc₀ T (hTφ.trans (sup_le le_sup_left (hsL.trans le_sup_right)))
  have heT : L e ≤ L c₀ := (hLT e he).trans hTc
  obtain ⟨-, -, -, -, he2⟩ := hline e he
  obtain ⟨-, -, -, -, hc2⟩ := hline c₀ hc₀
  exact hne' (eq_of_le_of_height_ge hn heT (by omega))

/-- Every column-`J` prefixed point lies above `p = F ⊥ J`. -/
theorem p_le_of_prefixed {x J : α} (hx : F x J ≤ x) : F ⊥ J ≤ x :=
  ((F.mono (bot_le : (⊥ : α) ≤ x)) J).trans hx

/-- **Dark-cycle collapse** (brief run 62). A finite set `S` of rows, every row with a predecessor in `S` (closed),
every edge `d → c` inside `S` with a meet atom (no change edge), the outputs at `T = J` at every edge-meet atom (JOut),
every row with an atom below `x` (the hub: from PJ by `edge_meets_p_of_prefixed` and `p_le_of_prefixed`), at most two
atoms below each row (true in a distributive lattice), and no closed sub-cycle over one atom (OAF; implied by the hinge
outputs, `noClosedCycle_of_hingeOut`). Then every row of `S` lies below every column-`J` prefixed `x`.
Proof: the rows not below `x` are closed under predecessors (an edge into such a row has its meet atom outside `x`
by `le_of_jout`); each such row has exactly one atom outside `x`, carried unchanged along every edge between them; a
closed sub-cycle of them (`exists_closed_subcycle`) therefore lies over that one atom. -/
theorem rows_le_of_jout_closed {J x : α} (S : Set α) (hS : S.Finite) (E : α → α → Prop) (atom : α → Prop)
    (hx : F x J ≤ x)
    (hpred : ∀ c ∈ S, ∃ d ∈ S, E d c)
    (hmeet : ∀ d ∈ S, ∀ c ∈ S, E d c → ∃ t, atom t ∧ t ≤ d ∧ t ≤ c)
    (hjout : ∀ d ∈ S, ∀ c ∈ S, E d c → ∀ t, atom t → t ≤ d → t ≤ c → c ≤ F t J ⊔ t)
    (hhub : ∀ c ∈ S, ∃ a, atom a ∧ a ≤ c ∧ a ≤ x)
    (htwo : ∀ c ∈ S, ∀ a₁ a₂ a₃, atom a₁ → atom a₂ → atom a₃ → a₁ ≤ c → a₂ ≤ c → a₃ ≤ c →
      a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃)
    (hoaf : ∀ s, atom s → ∀ C ⊆ S, C.Nonempty → (∀ c ∈ C, s ≤ c) → (∀ c ∈ C, ∃ e ∈ C, E c e) →
      (∀ c ∈ C, ∃ d ∈ C, E d c) → False) :
    ∀ c ∈ S, c ≤ x := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨c₁, hc₁S, hc₁x⟩ := hcon
  let N : Set α := {c | c ∈ S ∧ ¬ c ≤ x}
  have hNS : N ⊆ S := fun c hc => hc.1
  -- an edge into a row outside `x` has its meet atoms outside `x`
  have key : ∀ d ∈ S, ∀ c ∈ N, E d c → ∀ t, atom t → t ≤ d → t ≤ c → ¬ t ≤ x :=
    fun d hd c hc hdc t ht htd htc htx => hc.2 (le_of_jout hx htx (hjout d hd c hc.1 hdc t ht htd htc))
  have hNpred : ∀ c ∈ N, ∃ d ∈ N, E d c := by
    intro c hc
    obtain ⟨d, hd, hdc⟩ := hpred c hc.1
    obtain ⟨t, ht, htd, htc⟩ := hmeet d hd c hc.1 hdc
    exact ⟨d, ⟨hd, fun hdx => key d hd c hc hdc t ht htd htc (htd.trans hdx)⟩, hdc⟩
  -- each row outside `x` has at most one atom outside `x`
  have huniq : ∀ c ∈ N, ∀ t t', atom t → atom t' → t ≤ c → t' ≤ c → ¬ t ≤ x → ¬ t' ≤ x → t = t' := by
    intro c hc t t' ht ht' htc ht'c htx ht'x
    obtain ⟨a, ha, hac, hax⟩ := hhub c hc.1
    rcases htwo c hc.1 a t t' ha ht ht' hac htc ht'c with h | h | h
    · exact absurd (h ▸ hax) htx
    · exact absurd (h ▸ hax) ht'x
    · exact h
  obtain ⟨C, hCN, hCne, hCsucc, hCpred⟩ :=
    exists_closed_subcycle N (hS.subset hNS) (fun c d => E d c) ⟨c₁, hc₁S, hc₁x⟩ hNpred
  -- in `C`: `hCsucc c` gives a predecessor, `hCpred c` a successor (the relation is reversed)
  obtain ⟨c₀, hc₀⟩ := hCne
  obtain ⟨d₀, hd₀, hd₀c₀⟩ := hCsucc c₀ hc₀
  obtain ⟨s, hs, hsd₀, hsc₀⟩ := hmeet d₀ (hNS (hCN hd₀)) c₀ (hNS (hCN hc₀)) hd₀c₀
  have hsx : ¬ s ≤ x := key d₀ (hNS (hCN hd₀)) c₀ (hCN hc₀) hd₀c₀ s hs hsd₀ hsc₀
  let C' : Set α := {c | c ∈ C ∧ s ≤ c}
  refine hoaf s hs C' (fun c hc => hNS (hCN hc.1)) ⟨c₀, hc₀, hsc₀⟩ (fun c hc => hc.2) ?_ ?_
  · -- successors stay over `s`
    intro c hc
    obtain ⟨e, he, hce⟩ := hCpred c hc.1
    obtain ⟨t, ht, htc, hte⟩ := hmeet c (hNS (hCN hc.1)) e (hNS (hCN he)) hce
    have htx := key c (hNS (hCN hc.1)) e (hCN he) hce t ht htc hte
    have hts : t = s := huniq c (hCN hc.1) t s ht hs htc hc.2 htx hsx
    exact ⟨e, ⟨he, hts ▸ hte⟩, hce⟩
  · -- predecessors stay over `s`
    intro c hc
    obtain ⟨d, hd, hdc⟩ := hCsucc c hc.1
    obtain ⟨t, ht, htd, htc⟩ := hmeet d (hNS (hCN hd)) c (hNS (hCN hc.1)) hdc
    have htx := key d (hNS (hCN hd)) c (hCN hc.1) hdc t ht htd htc
    have hts : t = s := huniq c (hCN hc.1) t s ht hs htc hc.2 htx hsx
    exact ⟨d, ⟨hd, hts ▸ htd⟩, hdc⟩

/-- **Payoff.** Under the hypotheses of `rows_le_of_jout_closed`, with lines `L c = c ⊔ e` for an `S`-successor `e`,
every line of `S` (hence their join `J`) lies below every column-`J` prefixed `x`. -/
theorem lines_le_of_jout_closed {J x : α} (S : Set α) (hS : S.Finite) (E : α → α → Prop) (atom : α → Prop)
    (L : α → α) (hline : ∀ c ∈ S, ∃ e ∈ S, L c = c ⊔ e)
    (hx : F x J ≤ x)
    (hpred : ∀ c ∈ S, ∃ d ∈ S, E d c)
    (hmeet : ∀ d ∈ S, ∀ c ∈ S, E d c → ∃ t, atom t ∧ t ≤ d ∧ t ≤ c)
    (hjout : ∀ d ∈ S, ∀ c ∈ S, E d c → ∀ t, atom t → t ≤ d → t ≤ c → c ≤ F t J ⊔ t)
    (hhub : ∀ c ∈ S, ∃ a, atom a ∧ a ≤ c ∧ a ≤ x)
    (htwo : ∀ c ∈ S, ∀ a₁ a₂ a₃, atom a₁ → atom a₂ → atom a₃ → a₁ ≤ c → a₂ ≤ c → a₃ ≤ c →
      a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃)
    (hoaf : ∀ s, atom s → ∀ C ⊆ S, C.Nonempty → (∀ c ∈ C, s ≤ c) → (∀ c ∈ C, ∃ e ∈ C, E c e) →
      (∀ c ∈ C, ∃ d ∈ C, E d c) → False) :
    ∀ c ∈ S, L c ≤ x := by
  have h := rows_le_of_jout_closed S hS E atom hx hpred hmeet hjout hhub htwo hoaf
  intro c hc
  obtain ⟨e, he, hL⟩ := hline c hc
  rw [hL]; exact sup_le (h c hc) (h e he)

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.hingeOut_iff_top
#print axioms Mordor.OrbitHeight.jout_of_low
#print axioms Mordor.OrbitHeight.le_of_jout
#print axioms Mordor.OrbitHeight.prefixed_of_le_below
#print axioms Mordor.OrbitHeight.noClosedCycle_of_hingeOut
#print axioms Mordor.OrbitHeight.p_le_of_prefixed
#print axioms Mordor.OrbitHeight.rows_le_of_jout_closed
#print axioms Mordor.OrbitHeight.lines_le_of_jout_closed
