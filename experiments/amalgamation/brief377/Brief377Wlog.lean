import Mordor

/-!
# Brief run 49 (brief377): `b ⊤ = ⊤` is free in the residue

`ohAt_of_nbTop` (StageNB.lean) shows that the OHAt target needs only lattices with `b ⊤ = ⊤`. This file proves the
same for the programme's CutMaps chain `cutMaps_all_of_diagFree`.

* `mem_of_cut_diagPre`: a closed down-set contains every diagonal pre-fixed `c` whose interval map on `[⊥, c]`
  satisfies Cut.
* `cutMaps_of_bTop_restr`: Cut on `[⊥, b ⊤]` gives Cut for `F`. Since `b ⊤ ≠ ⊤` lowers the height, this is the case
  `b ⊤ ≠ ⊤` of a height induction.
* `restr_post_bTop`: the upper-interval maps used by the residue chain inherit `b ⊤ = ⊤`.
* `backGood1At_all_of_diagFree_bTop`: `backGood1At_all_of_diagFree` with the residue hypothesis needed only for
  maps with `b ⊤ = ⊤`.
* `cutMaps_all_of_diagFree_bTop`: **Cut at every edge-height from the residue restricted to `b ⊤ = ⊤`.** So ResGood
  (the hypothesis `hres`) may assume `b ⊤ = ⊤`; the lead DualAB of brief377 is then a free world hypothesis.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

section
variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- A closed down-set contains every diagonal pre-fixed `c` whose interval map on `[⊥, c]` satisfies Cut. -/
theorem mem_of_cut_diagPre {c : α} (hc : F c c ≤ c)
    (hcut : haveI : Fact ((⊥ : α) ≤ c) := ⟨bot_le⟩; CutMaps (restr (diagPreInv hc)))
    (D : Set α) (hD : IsDown D) (hne : D.Nonempty) (ha : ∀ x ∈ D, a F x ∈ D)
    (hb : ∀ y, b F y ∈ D → y ∈ D) : c ∈ D := by
  haveI : Fact ((⊥ : α) ≤ c) := ⟨bot_le⟩
  obtain ⟨d, hd⟩ := hne
  have h0 : (⊥ : α) ∈ D := hD bot_le hd
  have := hcut {x | x.1 ∈ D} (fun x y hxy hy => hD hxy hy) ⟨⊥, h0⟩
    (fun x hx => hD (restr_a_le (diagPreInv hc) x) (ha x.1 hx))
    (fun y hy => hb y.1 (hD (b_le_restr (diagPreInv hc) y) hy)) ⊤
  exact this

theorem bTop_diagPre : F (b F (⊤ : α)) (b F (⊤ : α)) ≤ b F (⊤ : α) :=
  ((F (b F ⊤)).mono le_top).trans (col_b ⊤).le

/-- **Cut on `[⊥, b ⊤]` gives Cut for `F`.** -/
theorem cutMaps_of_bTop_restr
    (hcut : haveI : Fact ((⊥ : α) ≤ b F ⊤) := ⟨bot_le⟩; CutMaps (restr (diagPreInv (bTop_diagPre (F := F))))) :
    CutMaps F := by
  intro D hD hne ha hb u
  exact hD le_top (hb ⊤ (mem_of_cut_diagPre bTop_diagPre hcut D hD hne ha hb))

/-- The upper-interval maps of the residue chain inherit `b ⊤ = ⊤`. -/
theorem restr_post_bTop {r : α} (hd : r ≤ F r r) (hbT : b F (⊤ : α) = ⊤) :
    haveI : Fact (r ≤ (⊤ : α)) := ⟨le_top⟩; b (restr (diagPostInv hd)) ⊤ = ⊤ := by
  haveI : Fact (r ≤ (⊤ : α)) := ⟨le_top⟩
  have h := b_le_restr (diagPostInv hd) ⊤
  apply le_antisymm le_top
  show (⊤ : α) ≤ (b (restr (diagPostInv hd)) ⊤).1
  have e : ((⊤ : Set.Icc r (⊤ : α)) : α) = ⊤ := rfl
  rw [e, hbT] at h
  exact h

end

/-- **`backGood1At_all_of_diagFree`, needing the residue only for maps with `b ⊤ = ⊤`.** -/
theorem backGood1At_all_of_diagFree_bTop {H : ℕ}
    (hres : ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ (G : β →o β →o β) (k : ℕ),
      2 ≤ k → b G ⊤ = ⊤ → DiagFree G H k → ¬ (∀ z ∈ Rk G k, height H z ≤ k) → BackGood1At G H k) :
    ∀ (k : ℕ) (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ G : β →o β →o β, b G ⊤ = ⊤ →
      BackGood1At G H k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro β _ hn G hbT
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
            topGood_of_backGood1_below hn k (fun j hj => IH j hj β hn G hbT) htop htk
          exact ⟨p, hpR, hp.ge, fun e => htop (Rk_mono (Nat.le_succ k) (e ▸ hpR)), hg⟩
        · exact hres β hn G k hk hbT hfree htk
      · simp only [DiagFree, not_forall, not_not] at hfree
        obtain ⟨i, r, hi1, hik, hrR, hri, hd⟩ := hfree
        haveI : Fact (r ≤ (⊤ : β)) := ⟨le_top⟩
        have := backGood1At_of_diag (k := k - i) hn hd hrR hri
          (IH (k - i) (by omega) _ (noChain_mono (noChain_Icc_top hn r) (by omega)) _ (restr_post_bTop hd hbT))
        rwa [show i + (k - i) = k by omega] at this

/-- **Cut at every edge-height from the residue restricted to `b ⊤ = ⊤`.** The case `b ⊤ ≠ ⊤` is Cut on the lower
lattice `[⊥, b ⊤]` (`cutMaps_of_bTop_restr`), by induction on the edge-height. -/
theorem cutMaps_all_of_diagFree_bTop
    (hres : ∀ (H : ℕ) (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ (G : β →o β →o β) (k : ℕ),
      2 ≤ k → b G ⊤ = ⊤ → DiagFree G H k → ¬ (∀ z ∈ Rk G k, height H z ≤ k) → BackGood1At G H k) :
    ∀ (H : ℕ) (β : Type u) [CompleteLattice β] [WellFoundedLT β], NoChain β (H + 1) →
      ∀ G : β →o β →o β, CutMaps G := by
  intro H
  induction H using Nat.strong_induction_on with
  | _ H IH =>
    intro β _ _ hn G
    by_cases hbT : b G ⊤ = ⊤
    · exact cutMaps_of_restartGood hn
        (restartGood_of_backGood1 hn (fun k => backGood1At_all_of_diagFree_bTop (hres H) k β hn G hbT))
    · haveI : Fact ((⊥ : β) ≤ b G ⊤) := ⟨bot_le⟩
      apply cutMaps_of_bTop_restr
      exact IH (height H (b G ⊤)) (height_lt_of_ne_top hn hbT) _ (noChain_Icc_bot hn _) _

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.mem_of_cut_diagPre
#print axioms Mordor.OrbitHeight.cutMaps_of_bTop_restr
#print axioms Mordor.OrbitHeight.restr_post_bTop
#print axioms Mordor.OrbitHeight.backGood1At_all_of_diagFree_bTop
#print axioms Mordor.OrbitHeight.cutMaps_all_of_diagFree_bTop
