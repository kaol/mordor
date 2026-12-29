import Mordor.DarkCycle
import Mordor.BiFixed
import Mordor.TightPoly
import Mordor.LateParent

/-!
# DarkGlue: HingeOut-BJ_closed (k = 2) assembled from the dark-cycle collapse (§34.3z⁴¹¹)

The glue brief run 62 checked by hand: an atom below every nonzero element (`exists_atom_le_of_ne_bot`), lines of
height exactly 3 that are joins `c ⊔ e`, the hub from `edge_meets_p_of_prefixed`, and OAF from
`noClosedCycle_of_hingeOut`. The two distributive facts (a meet atom on every edge, at most two atoms below a row) stay
hypotheses. Consequences: HingeOut-BJ_closed from HingeAllLow and HingePJ (`le_bJ_of_hingeOut_closed`), and its J = ⊤
branch outright (`top_le_bTop_of_hingeOut_closed`).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- An element of positive height has an atom (height-1 element) below it. -/
theorem exists_atom_le_of_ne_bot {H : ℕ} (hn : NoChain α (H + 1)) {y : α} (hy : y ≠ ⊥) :
    ∃ a ≤ y, height H a = 1 := by
  have hpos : 0 < height H y := by
    rcases Nat.eq_zero_or_pos (height H y) with h | h
    · exact absurd (eq_bot_of_height_zero hn h) hy
    · exact h
  exact exists_le_height_eq hn (height H y - 1) y 1 (by omega)

/-- **HingeOut-BJ_closed (k = 2), assembled.** A finite closed cycle set of height-2 rows with landing lines
`(F c)^[ix c] ⊤`, HU_0, the hinge outputs at the hinge tops, a meet atom on every edge, at most two atoms below each row
(both hold in a distributive lattice), every line below `J`, every hinge top below `J` (HingeAllLow) and
`F ⊥ J ≤ J` (HingePJ): every line lies below every column-`J` prefixed `x`. -/
theorem lines_le_of_hingeOut_closed {H : ℕ} (hn : NoChain α (H + 1)) (S : Set α) (hS : S.Finite)
    (ix : α → ℕ) {J : α}
    (hk : ∀ c ∈ S, height H c = 2)
    (hself : ∀ c ∈ S, c ≤ (F c)^[ix c] (⊤ : α))
    (hlow : ∀ c ∈ S, height H ((F c)^[ix c] (⊤ : α)) ≤ 3)
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[ix c] (⊤ : α) ∧ (F e)^[ix e] (⊤ : α) ≠ (F c)^[ix c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[ix p] (⊤ : α) ∧ (F c)^[ix c] (⊤ : α) ≠ (F p)^[ix p] (⊤ : α))
    (hu0 : ∀ B, 3 < height H B → ¬ F ⊥ B ≤ ⊥)
    (hout : ∀ p ∈ S, ∀ c ∈ S, c ≤ (F p)^[ix p] (⊤ : α) → (F c)^[ix c] (⊤ : α) ≠ (F p)^[ix p] (⊤ : α) →
      ∀ t, height H t = 1 → t ≤ p → t ≤ c →
        c ≤ F t (hingeTop F t ((F p)^[ix p] (⊤ : α)) ((F c)^[ix c] (⊤ : α))) ⊔ t)
    (hmeet : ∀ p ∈ S, ∀ c ∈ S, c ≤ (F p)^[ix p] (⊤ : α) → (F c)^[ix c] (⊤ : α) ≠ (F p)^[ix p] (⊤ : α) →
      ∃ t, height H t = 1 ∧ t ≤ p ∧ t ≤ c)
    (htwo : ∀ c ∈ S, ∀ a₁ a₂ a₃, height H a₁ = 1 → height H a₂ = 1 → height H a₃ = 1 →
      a₁ ≤ c → a₂ ≤ c → a₃ ≤ c → a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃)
    (hJ : ∀ c ∈ S, (F c)^[ix c] (⊤ : α) ≤ J)
    (hallow : ∀ p ∈ S, ∀ c ∈ S, c ≤ (F p)^[ix p] (⊤ : α) → (F c)^[ix c] (⊤ : α) ≠ (F p)^[ix p] (⊤ : α) →
      ∀ t, height H t = 1 → t ≤ p → t ≤ c → hingeTop F t ((F p)^[ix p] (⊤ : α)) ((F c)^[ix c] (⊤ : α)) ≤ J)
    (hpj : F ⊥ J ≤ J) {x : α} (hx : F x J ≤ x) :
    ∀ c ∈ S, (F c)^[ix c] (⊤ : α) ≤ x := by
  classical
  have hline : ∀ c ∈ S, ∃ e ∈ S, (F c)^[ix c] (⊤ : α) = c ⊔ e ∧ height H ((F c)^[ix c] (⊤ : α)) = 3 := by
    intro c hc
    obtain ⟨e, he, heL, hne'⟩ := hsucc c hc
    have hec : c ≠ e := fun h => hne' (h ▸ rfl)
    have hlt : c < c ⊔ e := by
      refine lt_of_le_of_ne le_sup_left (fun h => hec ?_)
      exact (eq_of_le_of_height_ge hn (le_sup_right.trans h.symm.le) (by rw [hk c hc, hk e he])).symm
    have h1 := height_strictMono hn hlt
    have hle : c ⊔ e ≤ (F c)^[ix c] (⊤ : α) := sup_le (hself c hc) heL
    have hlc := hlow c hc
    have hkc := hk c hc
    have e2 := eq_of_le_of_height_ge hn hle (by omega)
    refine ⟨e, he, e2.symm, ?_⟩
    rw [e2] at h1; omega
  refine lines_le_of_jout_closed (F := F) S hS (fun d c => c ≤ (F d)^[ix d] (⊤ : α) ∧
      (F c)^[ix c] (⊤ : α) ≠ (F d)^[ix d] (⊤ : α)) (fun t => height H t = 1) (fun c => (F c)^[ix c] (⊤ : α))
    (fun c hc => by obtain ⟨e, he, h, -⟩ := hline c hc; exact ⟨e, he, h⟩) hx hpred
    (fun d hd c hc h => hmeet d hd c hc h.1 h.2)
    (fun d hd c hc h t ht htd htc => jout_of_low (hout d hd c hc h.1 h.2 t ht htd htc)
      (hallow d hd c hc h.1 h.2 t ht htd htc)) ?_ htwo ?_
  · -- the hub: every row meets `p = F ⊥ J`, which lies below `x`
    intro c hc
    obtain ⟨p, hp, hcp, hne⟩ := hpred c hc
    obtain ⟨-, -, -, hp3⟩ := hline p hp
    obtain ⟨-, -, -, hc3⟩ := hline c hc
    have h10 : ¬ (F c)^[ix c] (⊤ : α) ≤ (F p)^[ix p] (⊤ : α) :=
      fun h => hne (eq_of_le_of_height_ge hn h (by omega))
    have hm := edge_meets_p_of_prefixed (k := 2) hn (p := p) (c := c) (J := J) (ip := ix p) (ic := ix c)
      (fun B hB _ => hu0 B (by omega)) hp3 (hlow c hc) (hk c hc) hcp (hself c hc) h10 (hJ p hp) (hJ c hc) hpj
    obtain ⟨a, ha, ha1⟩ := exists_atom_le_of_ne_bot hn hm
    exact ⟨a, ha1, ha.trans inf_le_left, ha.trans (inf_le_right.trans (p_le_of_prefixed hx))⟩
  · -- OAF from the hinge outputs
    intro s hs C hCS hCne hsC hCs hCp
    exact noClosedCycle_of_hingeOut (k := 2) hn (fun c => (F c)^[ix c] (⊤ : α)) C hCne
      (fun p hp c hc h1 h2 => hout p (hCS hp) c (hCS hc) h1 h2 s hs (hsC p hp) (hsC c hc))
      (fun c hc A hA => land_capture_row (hsC c hc) le_rfl hA) (fun c hc => hlow c (hCS hc))
      (fun c hc => hk c (hCS hc)) hsC (fun c hc => hself c (hCS hc)) hCs hCp

/-- **The J = ⊤ branch.** With `J = ⊤` (the lines join to `⊤`), HingeAllLow and HingePJ are trivial, so a closed
cycle set with the hinge outputs, meet atoms and two-atom rows has `b ⊤ = ⊤`. -/
theorem top_le_bTop_of_hingeOut_closed {H : ℕ} (hn : NoChain α (H + 1)) (S : Set α) (hS : S.Finite)
    (ix : α → ℕ)
    (hk : ∀ c ∈ S, height H c = 2)
    (hself : ∀ c ∈ S, c ≤ (F c)^[ix c] (⊤ : α))
    (hlow : ∀ c ∈ S, height H ((F c)^[ix c] (⊤ : α)) ≤ 3)
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[ix c] (⊤ : α) ∧ (F e)^[ix e] (⊤ : α) ≠ (F c)^[ix c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[ix p] (⊤ : α) ∧ (F c)^[ix c] (⊤ : α) ≠ (F p)^[ix p] (⊤ : α))
    (hu0 : ∀ B, 3 < height H B → ¬ F ⊥ B ≤ ⊥)
    (hout : ∀ p ∈ S, ∀ c ∈ S, c ≤ (F p)^[ix p] (⊤ : α) → (F c)^[ix c] (⊤ : α) ≠ (F p)^[ix p] (⊤ : α) →
      ∀ t, height H t = 1 → t ≤ p → t ≤ c →
        c ≤ F t (hingeTop F t ((F p)^[ix p] (⊤ : α)) ((F c)^[ix c] (⊤ : α))) ⊔ t)
    (hmeet : ∀ p ∈ S, ∀ c ∈ S, c ≤ (F p)^[ix p] (⊤ : α) → (F c)^[ix c] (⊤ : α) ≠ (F p)^[ix p] (⊤ : α) →
      ∃ t, height H t = 1 ∧ t ≤ p ∧ t ≤ c)
    (htwo : ∀ c ∈ S, ∀ a₁ a₂ a₃, height H a₁ = 1 → height H a₂ = 1 → height H a₃ = 1 →
      a₁ ≤ c → a₂ ≤ c → a₃ ≤ c → a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃)
    (hsup : ∀ y, (∀ c ∈ S, (F c)^[ix c] (⊤ : α) ≤ y) → (⊤ : α) ≤ y) :
    (⊤ : α) ≤ b F ⊤ :=
  le_bJ_iff.mpr fun x hx => hsup x (lines_le_of_hingeOut_closed hn S hS ix hk hself hlow hsucc hpred hu0 hout
    hmeet htwo (fun _ _ => le_top) (fun _ _ _ _ _ _ _ _ _ _ => le_top) le_top hx)

/-- **HingeOut-BJ_closed from HingeAllLow and HingePJ** (J the join of the lines). -/
theorem le_bJ_of_hingeOut_closed {H : ℕ} (hn : NoChain α (H + 1)) (S : Set α) (hS : S.Finite)
    (ix : α → ℕ) {J : α}
    (hk : ∀ c ∈ S, height H c = 2)
    (hself : ∀ c ∈ S, c ≤ (F c)^[ix c] (⊤ : α))
    (hlow : ∀ c ∈ S, height H ((F c)^[ix c] (⊤ : α)) ≤ 3)
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[ix c] (⊤ : α) ∧ (F e)^[ix e] (⊤ : α) ≠ (F c)^[ix c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[ix p] (⊤ : α) ∧ (F c)^[ix c] (⊤ : α) ≠ (F p)^[ix p] (⊤ : α))
    (hu0 : ∀ B, 3 < height H B → ¬ F ⊥ B ≤ ⊥)
    (hout : ∀ p ∈ S, ∀ c ∈ S, c ≤ (F p)^[ix p] (⊤ : α) → (F c)^[ix c] (⊤ : α) ≠ (F p)^[ix p] (⊤ : α) →
      ∀ t, height H t = 1 → t ≤ p → t ≤ c →
        c ≤ F t (hingeTop F t ((F p)^[ix p] (⊤ : α)) ((F c)^[ix c] (⊤ : α))) ⊔ t)
    (hmeet : ∀ p ∈ S, ∀ c ∈ S, c ≤ (F p)^[ix p] (⊤ : α) → (F c)^[ix c] (⊤ : α) ≠ (F p)^[ix p] (⊤ : α) →
      ∃ t, height H t = 1 ∧ t ≤ p ∧ t ≤ c)
    (htwo : ∀ c ∈ S, ∀ a₁ a₂ a₃, height H a₁ = 1 → height H a₂ = 1 → height H a₃ = 1 →
      a₁ ≤ c → a₂ ≤ c → a₃ ≤ c → a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃)
    (hJ : ∀ c ∈ S, (F c)^[ix c] (⊤ : α) ≤ J)
    (hsup : ∀ y, (∀ c ∈ S, (F c)^[ix c] (⊤ : α) ≤ y) → J ≤ y)
    (hallow : ∀ p ∈ S, ∀ c ∈ S, c ≤ (F p)^[ix p] (⊤ : α) → (F c)^[ix c] (⊤ : α) ≠ (F p)^[ix p] (⊤ : α) →
      ∀ t, height H t = 1 → t ≤ p → t ≤ c → hingeTop F t ((F p)^[ix p] (⊤ : α)) ((F c)^[ix c] (⊤ : α)) ≤ J)
    (hpj : F ⊥ J ≤ J) : J ≤ b F J :=
  le_bJ_iff.mpr fun x hx => hsup x (lines_le_of_hingeOut_closed hn S hS ix hk hself hlow hsucc hpred hu0 hout
    hmeet htwo hJ hallow hpj hx)

end Mordor.OrbitHeight
