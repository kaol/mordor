import Mordor

/-!
# Hub382: the bottom row's image top `u = F(⊥, ⊤)` is a hub of every cycle (brief run 51)

* `hub_meet` (any `k`): at an edge whose two lines `L₀, L₁` (height `k + 1`) share the height-`k` point `e`, with `HT`
  at `⊥` above `L₀` and both lines closed for `F ⊥`, the edge target meets `u = F ⊥ ⊤` above `⊥`:
  `e ⊓ F ⊥ ⊤ ≠ ⊥`. (`hingeK_gen_w` with `s = ⊥`, `T = ⊤`; the hinge value `F ⊥ w` lies below both `e` and `F ⊥ ⊤`.)
* `pin_eq_botImage`, `pin_le_hub`: under `HT` at `⊥` (`HU_0`), a pin (`h a ≤ 1`, `F a B ≤ a`, `B` high) has
  `F ⊥ B = a`, so `a ≤ F ⊥ ⊤`: every `HU_1`-failure sits at an atom below the hub.
* `hub_line` (k = 2 pigeonhole): if every row of a cycle meets `u`, `h u = 2`, and no sub-cycle lies above an atom,
  then some cycle line lies above `u`. It uses every edge at once: the traces `c ⊓ u` are atoms, two consecutive
  different traces span `u` inside the line, and constant traces would put the whole cycle above one atom.
* `hub_line_hu` (assembly, `k = 2`, `HU_1`): every cycle with `h (F ⊥ ⊤) = 2` has a row whose landing lies above
  `F ⊥ ⊤`. `ejb_of_hubBridge2`: if moreover `F ⊥ ⊤` is a bridge, the cycle has an edge with a bridge below its join:
  EdgeJoinBridge(2) in the case "`F(⊥,⊤)` is a bridge of height 2".
* `ejb_of_ujoin_hubBridge`: UJoin (some edge join above `u`) and HubBridge (a bridge below `u`) give an edge with a
  bridge below its join. HubBridge(2) was refuted by brief382 R1 (`cex/b382_hubbridge_hu1_k2_c7_18.json`), so this
  payoff is moot.
* `traceHull_line`: `hub_line` for any height-2 `v` above every trace `c ⊓ u` (VLine when the trace hull has height 2).
* `prefixed_of_hub_le`, `hub_edge_hinge`: a join above `u` is `F ⊥`-prefixed, so the hinge column of `hingeK_gen_w` can
  be taken in `[L₀, J]` (TargetPin's interval with `L₀ = λ_e`), with `⊥ ≠ F ⊥ w ≤ e`.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **Hub meet.** Every edge target meets the bottom row's image top `F ⊥ ⊤` above `⊥`. -/
theorem hub_meet {H k : ℕ} (hn : NoChain α (H + 1)) {L₀ L₁ e : α}
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → ¬ F ⊥ B ≤ ⊥)
    (hc₀ : ∀ A, A ≤ F ⊥ A ⊔ L₀ → A ≤ L₀) (hc₁ : ∀ A, A ≤ F ⊥ A ⊔ L₁ → A ≤ L₁)
    (h₀ : height H L₀ = k + 1) (h₁ : height H L₁ ≤ k + 1) (he : height H e = k)
    (he₀ : e ≤ L₀) (he₁ : e ≤ L₁) (h10 : ¬ L₁ ≤ L₀) :
    e ⊓ F ⊥ (⊤ : α) ≠ ⊥ := by
  obtain ⟨w, -, -, -, -, hlt, hle⟩ :=
    hingeK_gen_w hn hne hc₀ hc₁ h₀ h₁ he bot_le he₀ he₁ h10 le_top le_top le_top
  rw [sup_bot_eq] at hlt hle
  intro h0
  have : F ⊥ w ≤ e ⊓ F ⊥ (⊤ : α) := le_inf hle ((F ⊥).mono le_top)
  rw [h0] at this
  exact (lt_irrefl _) (lt_of_lt_of_le hlt this)

/-- **Pins sit at the bottom row's image** (normal form of `HU_1` over `HU_0`). -/
theorem pin_eq_botImage {H : ℕ} (hn : NoChain α (H + 1)) {a B : α}
    (hne : ¬ F ⊥ B ≤ ⊥) (ha : height H a ≤ 1) (hfix : F a B ≤ a) : F ⊥ B = a := by
  have h1 : F ⊥ B ≤ a := ((F.mono bot_le) B).trans hfix
  have h2 : F ⊥ B ≠ ⊥ := fun h => hne h.le
  have h3 : 1 ≤ height H (F ⊥ B) := by
    by_contra hc
    exact h2 (eq_bot_of_height_zero hn (by omega))
  exact eq_of_le_of_height_ge hn h1 (by omega)

theorem pin_le_hub {H : ℕ} (hn : NoChain α (H + 1)) {a B : α}
    (hne : ¬ F ⊥ B ≤ ⊥) (ha : height H a ≤ 1) (hfix : F a B ≤ a) : a ≤ F ⊥ (⊤ : α) := by
  rw [← pin_eq_botImage hn hne ha hfix]
  exact (F ⊥).mono le_top

/-- **Hub line (pigeonhole over the cycle, `k = 2`).** `S` is a cycle of height-2 rows with landing map `L`
(`c ≤ L c`, every edge `c → e` has `e ≤ L c`, successors and predecessors inside `S`). If every row meets `u`
above `⊥`, `h u = 2`, and no nonempty successor- and predecessor-closed subset of `S` lies above an atom, then some
row `c ∈ S` with a successor has `u ≤ L c`. -/
theorem hub_line {H : ℕ} (hn : NoChain α (H + 1)) {u : α} (L : α → α) (Edge : α → α → Prop) (S : Set α)
    (hSne : S.Nonempty) (hk : ∀ c ∈ S, height H c = 2) (hself : ∀ c ∈ S, c ≤ L c)
    (hedge : ∀ c e, Edge c e → e ≤ L c)
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, Edge c e) (hpred : ∀ c ∈ S, ∃ p ∈ S, Edge p c)
    (hmeet : ∀ c ∈ S, c ⊓ u ≠ ⊥) (hu : height H u = 2)
    (hNA : ∀ t : α, height H t = 1 → ∀ S' ⊆ S, S'.Nonempty → (∀ c ∈ S', ∃ e ∈ S', Edge c e) →
      (∀ c ∈ S', ∃ p ∈ S', Edge p c) → ∃ c ∈ S', ¬ t ≤ c) :
    ∃ c ∈ S, u ≤ L c := by
  classical
  by_contra hno
  push_neg at hno
  -- every trace `c ⊓ u` is an atom
  have hnotle : ∀ c ∈ S, ¬ u ≤ c := fun c hc h =>
    hno c hc ((eq_of_le_of_height_ge hn h (by rw [hk c hc, hu])) ▸ hself c hc)
  have hatom : ∀ c ∈ S, height H (c ⊓ u) = 1 := by
    intro c hc
    have hlt : c ⊓ u < u := lt_of_le_of_ne inf_le_right (fun h => hnotle c hc (h ▸ inf_le_left))
    have h1 := height_strictMono hn hlt
    have h2 : height H (c ⊓ u) ≠ 0 := fun h0 => hmeet c hc (eq_bot_of_height_zero hn h0)
    omega
  -- traces are constant along edges
  have hconst : ∀ c ∈ S, ∀ e ∈ S, Edge c e → c ⊓ u = e ⊓ u := by
    intro c hc e he hce
    by_contra hne
    have hj := join_height_ge (k := 0) hn (hatom c hc) (hatom e he) hne
    have hjle : c ⊓ u ⊔ e ⊓ u ≤ u := sup_le inf_le_right inf_le_right
    have hju : c ⊓ u ⊔ e ⊓ u = u := eq_of_le_of_height_ge hn hjle (by omega)
    have hL : c ⊓ u ⊔ e ⊓ u ≤ L c :=
      sup_le (inf_le_left.trans (hself c hc)) (inf_le_left.trans (hedge c e hce))
    exact hno c hc (hju ▸ hL)
  obtain ⟨c₀, hc₀⟩ := hSne
  set t := c₀ ⊓ u with ht
  let S' : Set α := {c | c ∈ S ∧ c ⊓ u = t}
  obtain ⟨c, ⟨hcS, hct⟩, hnt⟩ := hNA t (hatom c₀ hc₀) S' (fun c hc => hc.1) ⟨c₀, hc₀, rfl⟩
    (fun c hc => by
      obtain ⟨e, he, hce⟩ := hsucc c hc.1
      exact ⟨e, ⟨he, (hconst c hc.1 e he hce).symm.trans hc.2⟩, hce⟩)
    (fun c hc => by
      obtain ⟨p, hp, hpc⟩ := hpred c hc.1
      exact ⟨p, ⟨hp, (hconst p hp c hc.1 hpc).trans hc.2⟩, hpc⟩)
  exact hnt (hct ▸ inf_le_left)

/-- **Hub line under `HU_1` (`k = 2`), landing form.** For a cycle `S` of height-2 rows with landings
`L c = (F c)^[idx c] ⊤` (the hypotheses of `noCycleK_cover_hu`), if `h (F ⊥ ⊤) = 2` then some row's landing lies
above `F ⊥ ⊤`. -/
theorem hub_line_hu {H : ℕ} (hn : NoChain α (H + 1)) (hu : HU F H 2 1)
    (idx : α → ℕ) (S : Set α) (hSne : S.Nonempty)
    (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ 3)
    (hk : ∀ c ∈ S, height H c = 2) (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α))
    (hu2 : height H (F ⊥ (⊤ : α)) = 2) :
    ∃ c ∈ S, F ⊥ (⊤ : α) ≤ (F c)^[idx c] (⊤ : α) := by
  classical
  let L : α → α := fun c => (F c)^[idx c] (⊤ : α)
  -- landings of rows in `S` have height exactly 3
  have hL3 : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) = 3 := by
    intro c hc
    obtain ⟨e, heS, heL, hne⟩ := hsucc c hc
    have hcL : c < (F c)^[idx c] (⊤ : α) := lt_of_le_of_ne (hself c hc) (fun h => hne (by
      have : e = c := eq_of_le_of_height_ge hn (h ▸ heL) (by rw [hk e heS, hk c hc])
      rw [this]))
    have h1 := height_strictMono hn hcL
    have h2 := hlow c hc
    have h3 := hk c hc
    omega
  have hclosed : ∀ c ∈ S, ∀ A, A ≤ F ⊥ A ⊔ L c → A ≤ L c :=
    fun c hc A hA => land_capture_row (x := c) (s := ⊥) bot_le le_rfl hA
  have hHT : ∀ c ∈ S, ∀ B, 2 + 1 < height H B → L c ≤ B → ¬ F ⊥ B ≤ ⊥ :=
    fun c hc B hB _ => hu ⊥ (by rw [height_bot_eq_zero]; omega) B bot_le hB
  -- every row meets the hub (`hub_meet` at its incoming edge, oriented with `L₀ = L c`)
  have hmeet : ∀ c ∈ S, c ⊓ F ⊥ (⊤ : α) ≠ ⊥ := by
    intro c hc
    obtain ⟨p, hp, hcp, hne⟩ := hpred c hc
    have h10 : ¬ L p ≤ L c := fun h =>
      hne (eq_of_le_of_height_ge hn h (by rw [hL3 c hc, hL3 p hp])).symm
    exact hub_meet (k := 2) hn (hHT c hc) (hclosed c hc) (hclosed p hp) (hL3 c hc) (hL3 p hp).le (hk c hc)
      (hself c hc) hcp h10
  -- no sub-cycle above an atom (`noCycleK_cover_hu`)
  have hNA : ∀ t : α, height H t = 1 → ∀ S' ⊆ S, S'.Nonempty →
      (∀ c ∈ S', ∃ e ∈ S', e ≤ L c ∧ L e ≠ L c) → (∀ c ∈ S', ∃ p ∈ S', c ≤ L p ∧ L c ≠ L p) →
      ∃ c ∈ S', ¬ t ≤ c := by
    intro t ht S' hS' hne' hs' hp'
    by_contra hall
    push_neg at hall
    exact noCycleK_cover_hu (k := 2) hn hu (s := t) (by omega) idx S' hne'
      (fun c hc => hlow c (hS' hc)) (fun c hc => hk c (hS' hc)) hall (fun c hc => hself c (hS' hc)) hs' hp'
  exact hub_line hn L (fun c e => e ≤ L c ∧ L e ≠ L c) S hSne hk hself (fun c e h => h.1) hsucc
    (fun c hc => by obtain ⟨p, hp, h1, h2⟩ := hpred c hc; exact ⟨p, hp, h1, h2⟩) hmeet hu2
    (fun t ht S' hS' hne' hs' hp' => hNA t ht S' hS' hne' hs'
      (fun c hc => by obtain ⟨p, hp, h1, h2⟩ := hp' c hc; exact ⟨p, hp, h1, h2⟩))

/-- **EdgeJoinBridge(2) when `F(⊥,⊤)` is a bridge of height 2.** -/
theorem ejb_of_hubBridge2 {H : ℕ} (hn : NoChain α (H + 1)) (hu : HU F H 2 1)
    (idx : α → ℕ) (S : Set α) (hSne : S.Nonempty)
    (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ 3)
    (hk : ∀ c ∈ S, height H c = 2) (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α))
    (hu2 : height H (F ⊥ (⊤ : α)) = 2) (hflat : F ⊥ (F ⊥ (⊤ : α)) = ⊥) (hfull : F (F ⊥ (⊤ : α)) ⊤ = ⊤) :
    ∃ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α) ∧
      ∃ r, F ⊥ r = ⊥ ∧ F r ⊤ = ⊤ ∧ r ≤ (F c)^[idx c] (⊤ : α) ⊔ (F e)^[idx e] (⊤ : α) := by
  obtain ⟨c, hc, hle⟩ := hub_line_hu hn hu idx S hSne hlow hk hself hsucc hpred hu2
  obtain ⟨e, he, hel, hne⟩ := hsucc c hc
  exact ⟨c, hc, e, he, hel, hne, F ⊥ ⊤, hflat, hfull, hle.trans le_sup_left⟩

/-- **Payoff of the hub programme.** UJoin (an edge join above `u = F ⊥ ⊤`) and HubBridge (a bridge below `u`) give
an edge with a bridge below its join. -/
theorem ejb_of_ujoin_hubBridge {u J r : α} (hJ : u ≤ J) (hr : r ≤ u) (hflat : F ⊥ r = ⊥) (hfull : F r ⊤ = ⊤) :
    ∃ r', F ⊥ r' = ⊥ ∧ F r' ⊤ = ⊤ ∧ r' ≤ J :=
  ⟨r, hflat, hfull, hr.trans hJ⟩

/-- **Trace-hull line (`k = 2`).** `hub_line` with the hub replaced by any height-2 element `v` that lies above every
trace `c ⊓ u`. In particular, if the traces of a cycle's rows span an element `v = ⋁ (c ⊓ u)` of height 2, some line
of the cycle lies above `v` (VLine), whatever the height of `u`. The R4 model of brief382 (UJoin refuted, h u = 3,
traces spanning height 2) is of this kind. -/
theorem traceHull_line {H : ℕ} (hn : NoChain α (H + 1)) {u v : α} (L : α → α) (Edge : α → α → Prop) (S : Set α)
    (hSne : S.Nonempty) (hk : ∀ c ∈ S, height H c = 2) (hself : ∀ c ∈ S, c ≤ L c)
    (hedge : ∀ c e, Edge c e → e ≤ L c)
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, Edge c e) (hpred : ∀ c ∈ S, ∃ p ∈ S, Edge p c)
    (hmeet : ∀ c ∈ S, c ⊓ u ≠ ⊥) (htr : ∀ c ∈ S, c ⊓ u ≤ v) (hv : height H v = 2)
    (hNA : ∀ t : α, height H t = 1 → ∀ S' ⊆ S, S'.Nonempty → (∀ c ∈ S', ∃ e ∈ S', Edge c e) →
      (∀ c ∈ S', ∃ p ∈ S', Edge p c) → ∃ c ∈ S', ¬ t ≤ c) :
    ∃ c ∈ S, v ≤ L c := by
  refine hub_line hn L Edge S hSne hk hself hedge hsucc hpred (fun c hc h0 => hmeet c hc ?_) hv hNA
  exact le_bot_iff.1 (h0 ▸ le_inf inf_le_left (htr c hc))

/-- **A hub edge is prefixed.** If `u = F ⊥ ⊤ ≤ J` then `F ⊥ J ≤ J`. -/
theorem prefixed_of_hub_le {J : α} (hJ : F ⊥ (⊤ : α) ≤ J) : F ⊥ J ≤ J :=
  ((F ⊥).mono le_top).trans hJ

/-- **Hinge at a hub edge (target interval).** At an edge whose join `L₀ ⊔ L₁` lies above `u = F ⊥ ⊤`, the hinge of
`hingeK_gen_w` can be taken with `T = L₀ ⊔ L₁`: there is a high column `w` with `L₀ ≤ w ≤ L₀ ⊔ L₁` whose bottom-row
value `F ⊥ w` is a nonzero point below the edge target `e` (and below `L₀`). With `L₀ = λ_e` this is TargetPin's
interval `[λ_e, J]`, with `L₀ = λ_c` IntervalPin's; at a hub edge both orientations are available (`hinge_both`).
A pin at this column is exactly `F (F ⊥ w) w ≤ F ⊥ w` (`pin_eq_botImage`). -/
theorem hub_edge_hinge {H k : ℕ} (hn : NoChain α (H + 1)) {L₀ L₁ e : α}
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → ¬ F ⊥ B ≤ ⊥)
    (hc₀ : ∀ A, A ≤ F ⊥ A ⊔ L₀ → A ≤ L₀) (hc₁ : ∀ A, A ≤ F ⊥ A ⊔ L₁ → A ≤ L₁)
    (h₀ : height H L₀ = k + 1) (h₁ : height H L₁ ≤ k + 1) (he : height H e = k)
    (he₀ : e ≤ L₀) (he₁ : e ≤ L₁) (h10 : ¬ L₁ ≤ L₀) (hu : F ⊥ (⊤ : α) ≤ L₀ ⊔ L₁) :
    ∃ w, L₀ ≤ w ∧ w ≤ L₀ ⊔ L₁ ∧ k + 1 < height H w ∧ F ⊥ w ≤ L₀ ∧ F ⊥ w ≠ ⊥ ∧ F ⊥ w ≤ e := by
  obtain ⟨w, hw0, hwT, hwh, hφw, hlt, hle⟩ :=
    hingeK_gen_w hn hne hc₀ hc₁ h₀ h₁ he bot_le he₀ he₁ h10 le_sup_left le_sup_right (prefixed_of_hub_le hu)
  rw [sup_bot_eq] at hlt hle
  exact ⟨w, hw0, hwT, hwh, hφw, ne_of_gt hlt, hle⟩

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.hub_meet
#print axioms Mordor.OrbitHeight.pin_le_hub
#print axioms Mordor.OrbitHeight.hub_line
#print axioms Mordor.OrbitHeight.hub_line_hu
#print axioms Mordor.OrbitHeight.ejb_of_hubBridge2
#print axioms Mordor.OrbitHeight.ejb_of_ujoin_hubBridge
#print axioms Mordor.OrbitHeight.prefixed_of_hub_le
#print axioms Mordor.OrbitHeight.hub_edge_hinge
#print axioms Mordor.OrbitHeight.traceHull_line
