import Mordor.WalkHinge
import Mordor.LocalCG

/-!
# SinkKHint: KHint localizes to any forward-closed set of colours (brief run 31)

Setting as in `WalkHinge.lean` (W0: `a(⊥) = ⊥`, `R_2` tight, `2 < h(⊤)`; finite lattice).  A *colour* is an atom of
`Z` that is a `φ`-value.  A set `S` of colours is **forward-closed** when every colour below the landing of a member
is a member (`S` is closed under the colour digraph `K`).

* `fixed_in_of_closedKHint`: if `S` is nonempty, forward-closed, and every K-edge pair INSIDE `S` (`c, c' ∈ S`,
  `c' ≤ λ(c)`) shares a colour, then some member of `S` is μ-fixed.  No NoFix: it is replaced by "no μ-fixed member
  of `S`" exactly where `certAtom_of_kHint` used it (ColourGain via `localColourGain`, the exit colours, the walk).
* `certAtom_of_closedKHint`: the same conclusion as CertAtom.  `ClosedKHint` (some nonempty forward-closed `S`
  whose K-edge pairs share colours) is strictly weaker than both `KHint` (`S` = all colours) and `ClosedHint`.
* `fixFree_closed_kbad` (**LocalKHint**): every nonempty forward-closed set of colours with no μ-fixed member
  contains a K-EDGE bad pair (both members in `S`).  Sharpens `fixFree_closed_bad` (LocalSink.lean) from "a bad pair"
  to "a K-edge bad pair".  In W0 ∧ NoFix: EVERY sink of `K` contains a K-edge bad pair.

* `desc_meet_closed`, `desc_meet_prefixed`: every staircase element `u_j ⊓ v_k` of two rows is closed and
  prefixed, so the frontier of a pair is a path of closed prefixed low elements linked by atoms (`frontier_link`),
  to which `hinge`, `noClosedCycle` and `exists_pendant` apply.
* `staircase_exit_atom`, `staircase_above_twoCycle`: for a 2-cycle of atom landings (`λ(c) = d`, `λ(d) = c`), a low
  staircase corner above `d` that leaves `Z` exits with exit colour `d`; a low corner above both lies in `Z`.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **ClosedKHint ⟹ a μ-fixed member.**  `S` nonempty, forward-closed set of colours whose K-edge pairs share a
colour: some member of `S` is μ-fixed. -/
theorem fixed_in_of_closedKHint [Finite α] {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    (S : Set α) (hS : ∀ c ∈ S, height H c = 1 ∧ F ⊥ c = ⊥ ∧ ∃ w, F ⊥ w = c) (hSne : S.Nonempty)
    (hcl : ∀ c ∈ S, ∀ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      ∀ e, height H e = 1 → F ⊥ e = ⊥ → (∃ w, F ⊥ w = e) → e ≤ (F c)^[k] (⊤ : α) → e ∈ S)
    (hkh : ∀ c ∈ S, ∀ c' ∈ S, ∀ k k',
      height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      height H ((F c')^[k'] (⊤ : α)) ≤ 2 → (∀ j < k', 2 < height H ((F c')^[j] (⊤ : α))) →
      c' ≤ (F c)^[k] (⊤ : α) →
      ∃ u, height H u = 1 ∧ F ⊥ u = ⊥ ∧ (∃ w, F ⊥ w = u) ∧ u ≤ (F c)^[k] (⊤ : α) ∧ u ≤ (F c')^[k'] (⊤ : α)) :
    ∃ q ∈ S, ∃ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 ∧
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
  let Col : α → Prop := fun u => u ∈ S
  have hC0 : ∀ x, Col x → F ⊥ x = ⊥ := fun x hx => (hS x hx).2.1
  -- ColourGain inside `S` (localColourGain: a failure would put a μ-fixed atom of `S` below `λ(x)`)
  have hCG : ∀ x, Col x → ∃ d, Col d ∧ d ≠ x ∧ d ≤ (F x)^[kk x] (⊤ : α) := by
    intro x hx
    by_contra hcg
    have hA : ∀ w, height H (F ⊥ w) = 1 → F ⊥ (F ⊥ w) = ⊥ → F ⊥ w ≤ (F x)^[kk x] (⊤ : α) → F ⊥ w ≤ x := by
      intro w hw1 hw0 hwL
      by_contra hwx
      exact hcg ⟨F ⊥ w, hcl x hx (kk x) (hkk x (hC0 x hx)).1 (hkk x (hC0 x hx)).2 _ hw1 hw0 ⟨w, rfl⟩ hwL,
        fun e => hwx (e ▸ le_rfl), hwL⟩
    obtain ⟨q, hqR, hq1, hqL, -, k, hk, hmink, hfix⟩ :=
      localColourGain hn ha hk2 htop (hkk x (hC0 x hx)).1 (hkk x (hC0 x hx)).2 hA
    have hq0 : F ⊥ q = ⊥ := (mem_one_iff ha).1 hqR
    exact hno ⟨q, hcl x hx (kk x) (hkk x (hC0 x hx)).1 (hkk x (hC0 x hx)).2 q hq1 hq0
      ⟨_, hfix⟩ hqL, k, hk, hmink, hfix⟩
  have hkb : ∀ x y, Col x → Col y → y ≤ (F x)^[kk x] (⊤ : α) →
      ∃ e, Col e ∧ e ≤ (F x)^[kk x] (⊤ : α) ∧ e ≤ (F y)^[kk y] (⊤ : α) := by
    intro x y hx hy hyx
    obtain ⟨u, hu1, hu0, huw, hux, huy⟩ := hkh x hx y hy (kk x) (kk y)
      (hkk x (hC0 x hx)).1 (hkk x (hC0 x hx)).2 (hkk y (hC0 y hy)).1 (hkk y (hC0 y hy)).2 hyx
    exact ⟨u, hcl x hx (kk x) (hkk x (hC0 x hx)).1 (hkk x (hC0 x hx)).2 u hu1 hu0 huw hux, hux, huy⟩
  have hexCol : ∀ x, Col x → F ⊥ ((F x)^[kk x] (⊤ : α)) ≠ ⊥ → Col (F ⊥ ((F x)^[kk x] (⊤ : α))) := by
    intro x hx hex
    obtain ⟨-, h1, h0⟩ := exit_atom hn hk2 ha ((mem_one_iff ha).2 (hC0 x hx)) htop (hkk x (hC0 x hx)).1
      (hkk x (hC0 x hx)).2 hex
    have heL : F ⊥ ((F x)^[kk x] (⊤ : α)) ≤ (F x)^[kk x] (⊤ : α) := by
      have h := iter_antitone_of_le (F x).monotone (le_top : F x ⊤ ≤ ⊤) (Nat.le_succ (kk x))
      rw [Function.iterate_succ_apply'] at h
      exact ((F.mono bot_le) _).trans h
    exact hcl x hx (kk x) (hkk x (hC0 x hx)).1 (hkk x (hC0 x hx)).2 _ h1 h0 ⟨_, rfl⟩ heL
  have hNF : ∀ x, Col x → F ⊥ ((F x)^[kk x] (⊤ : α)) ≠ x := fun x hx e =>
    hno ⟨x, hx, kk x, (hkk x (hC0 x hx)).1, (hkk x (hC0 x hx)).2, e⟩
  let Sm : α → Set α := fun m => {q | height H q = 1 ∧ q ≤ m ∧ Col q ∧ (F q)^[kk q] (⊤ : α) = m}
  obtain ⟨c₀, hc₀⟩ := hSne
  obtain ⟨c, ⟨hcC, hcs, hc0⟩, hstar⟩ := selfStarLand_exists hn ha hne Col (fun x hx => (hS x hx).1) kk
    (fun x hx => (hkk x (hC0 x hx)).1) hCG hkb hexCol hNF Sm (fun m q hq => ⟨hq.1, hq.2.1⟩)
    (fun q m hq hqm hL => ⟨(hS q hq).1, hqm, hq, hL⟩) (c₀ := c₀) hc₀
  set m := (F c)^[kk c] (⊤ : α) with hmdef
  obtain ⟨d, hd, hdc, hdm⟩ := hCG c hcC
  have hm2 : height H m = 2 :=
    (join_of_two_atoms hn (hS d hd).1 (hS c hcC).1 hdc hdm hcs (hkk c (hC0 c hcC)).1).2
  refine star_W0 hn ha hk2 htop hc0 hm2 (Sm m) (fun q hq => hq.1) (fun q hq => hq.2.1)
    (fun q hq => ⟨kk q, hq.2.2.2⟩) ⟨c, (hS c hcC).1, hcs, hcC, rfl⟩ ?_
  intro X hX h1 hle hnS
  have hτ0 : F ⊥ (F ⊥ X) = ⊥ := le_bot_iff.1 (((F ⊥).mono hle).trans (le_of_eq hc0))
  have hτS : Col (F ⊥ X) :=
    hcl c hcC (kk c) (hkk c (hC0 c hcC)).1 (hkk c (hC0 c hcC)).2 _ h1 hτ0 ⟨X, rfl⟩ hle
  obtain ⟨q, hq, hqL⟩ := hstar (F ⊥ X) hτS hle ⟨X, hX, rfl⟩ hnS
  exact ⟨q, hq, kk (F ⊥ X), (hkk _ hτ0).1, hqL⟩

/-- **CertAtom ⟸ ClosedKHint** (W0, finite lattices). -/
theorem certAtom_of_closedKHint [Finite α] {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    (S : Set α) (hS : ∀ c ∈ S, height H c = 1 ∧ F ⊥ c = ⊥ ∧ ∃ w, F ⊥ w = c) (hSne : S.Nonempty)
    (hcl : ∀ c ∈ S, ∀ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      ∀ e, height H e = 1 → F ⊥ e = ⊥ → (∃ w, F ⊥ w = e) → e ≤ (F c)^[k] (⊤ : α) → e ∈ S)
    (hkh : ∀ c ∈ S, ∀ c' ∈ S, ∀ k k',
      height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      height H ((F c')^[k'] (⊤ : α)) ≤ 2 → (∀ j < k', 2 < height H ((F c')^[j] (⊤ : α))) →
      c' ≤ (F c)^[k] (⊤ : α) →
      ∃ u, height H u = 1 ∧ F ⊥ u = ⊥ ∧ (∃ w, F ⊥ w = u) ∧ u ≤ (F c)^[k] (⊤ : α) ∧ u ≤ (F c')^[k'] (⊤ : α)) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 ∧
      (∀ j < k, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[k] (⊤ : α)) = q := by
  obtain ⟨q, hq, k, hk, hmin, hfix⟩ := fixed_in_of_closedKHint hn ha hk2 htop S hS hSne hcl hkh
  exact ⟨q, (mem_one_iff ha).2 (hS q hq).2.1, (hS q hq).1, k, hk, hmin, hfix⟩

/-- **LocalKHint.**  In W0, a nonempty forward-closed set of colours with no μ-fixed member contains a K-edge bad
pair: members `c, c'` with `c' ≤ λ(c)` and no colour below both landings. -/
theorem fixFree_closed_kbad [Finite α] {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    (S : Set α) (hS : ∀ c ∈ S, height H c = 1 ∧ F ⊥ c = ⊥ ∧ ∃ w, F ⊥ w = c) (hSne : S.Nonempty)
    (hcl : ∀ c ∈ S, ∀ k, height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      ∀ e, height H e = 1 → F ⊥ e = ⊥ → (∃ w, F ⊥ w = e) → e ≤ (F c)^[k] (⊤ : α) → e ∈ S)
    (hfree : ∀ q ∈ S, ∀ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F q)^[j] (⊤ : α))) →
      F ⊥ ((F q)^[k] (⊤ : α)) ≠ q) :
    ∃ c ∈ S, ∃ c' ∈ S, ∃ k k', height H ((F c)^[k] (⊤ : α)) ≤ 2 ∧ (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) ∧
      height H ((F c')^[k'] (⊤ : α)) ≤ 2 ∧ (∀ j < k', 2 < height H ((F c')^[j] (⊤ : α))) ∧
      c' ≤ (F c)^[k] (⊤ : α) ∧
      ∀ u, height H u = 1 → F ⊥ u = ⊥ → (∃ w, F ⊥ w = u) → u ≤ (F c)^[k] (⊤ : α) → ¬ u ≤ (F c')^[k'] (⊤ : α) := by
  by_contra hno
  push_neg at hno
  obtain ⟨q, hq, k, hk, hmin, hfix⟩ := fixed_in_of_closedKHint hn ha hk2 htop S hS hSne hcl
    (fun c hc c' hc' k k' h1 h2 h3 h4 h5 => by
      obtain ⟨u, hu1, hu0, huw, hux, huy⟩ := hno c hc c' hc' k k' h1 h2 h3 h4 h5
      exact ⟨u, hu1, hu0, huw, hux, huy⟩)
  exact hfree q hq k hk hmin hfix

/-- Staircase elements of two rows are closed (meets of closed descent elements). -/
theorem desc_meet_closed {x y A : α} {j k : ℕ}
    (hA : A ≤ F ⊥ A ⊔ ((F x)^[j] (⊤ : α) ⊓ (F y)^[k] (⊤ : α))) :
    A ≤ (F x)^[j] (⊤ : α) ⊓ (F y)^[k] (⊤ : α) :=
  le_inf (land_capture inf_le_left hA) (land_capture inf_le_right hA)

/-- Staircase elements of two rows are prefixed: `φ(u_j ⊓ v_k) ≤ u_{j+1} ⊓ v_{k+1} ≤ u_j ⊓ v_k`. -/
theorem desc_meet_prefixed {x y : α} {j k : ℕ} :
    F ⊥ ((F x)^[j] (⊤ : α) ⊓ (F y)^[k] (⊤ : α)) ≤ (F x)^[j] (⊤ : α) ⊓ (F y)^[k] (⊤ : α) := by
  have hx : F ⊥ ((F x)^[j] (⊤ : α) ⊓ (F y)^[k] (⊤ : α)) ≤ (F x)^[j + 1] (⊤ : α) := by
    rw [Function.iterate_succ_apply']
    exact ((F.mono bot_le) _).trans ((F x).mono inf_le_left)
  have hy : F ⊥ ((F x)^[j] (⊤ : α) ⊓ (F y)^[k] (⊤ : α)) ≤ (F y)^[k + 1] (⊤ : α) := by
    rw [Function.iterate_succ_apply']
    exact ((F.mono bot_le) _).trans ((F y).mono inf_le_right)
  exact le_inf (hx.trans (iter_antitone_of_le (F x).monotone (le_top : F x ⊤ ≤ ⊤) (Nat.le_succ j)))
    (hy.trans (iter_antitone_of_le (F y).monotone (le_top : F y ⊤ ≤ ⊤) (Nat.le_succ k)))

/-- **Exit of a staircase corner through an atom landing.**  If an atom `d` is a descent element of some row (e.g. the
landing of one colour of a 2-cycle of atom landings) and lies below a low staircase element `z = u_j ⊓ v_k` that
leaves `Z`, then the exit colour of `z` is `d`.  (`desc_meet_prefixed` + `exitLine_atomLanding`.) -/
theorem staircase_exit_atom {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) {x y r d : α} {i j k : ℕ}
    (hd : height H d = 1) (hrd : (F r)^[i] (⊤ : α) = d)
    (hdz : d ≤ (F x)^[j] (⊤ : α) ⊓ (F y)^[k] (⊤ : α)) (hz : height H ((F x)^[j] (⊤ : α) ⊓ (F y)^[k] (⊤ : α)) ≤ 2)
    (h0 : F ⊥ ((F x)^[j] (⊤ : α) ⊓ (F y)^[k] (⊤ : α)) ≠ ⊥) :
    F ⊥ ((F x)^[j] (⊤ : α) ⊓ (F y)^[k] (⊤ : α)) = d :=
  exitLine_atomLanding hn ha hd hrd hdz hz desc_meet_prefixed h0

/-- **A staircase corner above both atoms of a 2-cycle lies in `Z`.**  (`prefixed_above_atomLandings`.) -/
theorem staircase_above_twoCycle {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) {x y c d : α} {i i' j k : ℕ}
    (hc : height H c = 1) (hd : height H d = 1) (hcd : c ≠ d)
    (hcl : (F c)^[i] (⊤ : α) = d) (hdl : (F d)^[i'] (⊤ : α) = c)
    (hcz : c ≤ (F x)^[j] (⊤ : α) ⊓ (F y)^[k] (⊤ : α)) (hdz : d ≤ (F x)^[j] (⊤ : α) ⊓ (F y)^[k] (⊤ : α))
    (hz : height H ((F x)^[j] (⊤ : α) ⊓ (F y)^[k] (⊤ : α)) ≤ 2) :
    F ⊥ ((F x)^[j] (⊤ : α) ⊓ (F y)^[k] (⊤ : α)) = ⊥ :=
  prefixed_above_atomLandings hn ha hc hd hcd hdl hcl hcz hdz hz desc_meet_prefixed

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.fixed_in_of_closedKHint
#print axioms Mordor.OrbitHeight.certAtom_of_closedKHint
#print axioms Mordor.OrbitHeight.fixFree_closed_kbad
#print axioms Mordor.OrbitHeight.desc_meet_closed
#print axioms Mordor.OrbitHeight.desc_meet_prefixed
#print axioms Mordor.OrbitHeight.staircase_exit_atom
#print axioms Mordor.OrbitHeight.staircase_above_twoCycle
