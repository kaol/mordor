import Mordor.MeetCycle
import Mathlib.Data.Set.Card

/-!
# MeetCycleMin: chordless MeetCycle in set form, and its payoff (§34.3z³⁵⁸)

In a finite digraph, a nonempty vertex set that is minimal among nonempty successor-closed sets (every member has an
out-edge into the set) is exactly the vertex set of a chordless simple cycle: it contains a cycle, which is itself
successor-closed, and a chord would give a shorter one. So brief run 42's lead MCc ("no chordless simple cycle of
height-`k` rows has HT at its own meet") is the set statement `MCcK` below.

* `MCcK` (def, CONJECTURAL; two exact encodings at `k = 2`, §357): no nonempty minimal successor-closed set `C` of
  height-`k` rows (with their descent points of height `≤ k + 1` above them) has HT at `⨅ C`.
* `meetCycle_of_mcc`: on a finite lattice `MCcK` implies brief run 42's hereditary `MeetCycle` (take a successor-closed
  nonempty subset of least cardinality; HT at its meet by heredity).
* `noCycleK_world_of_mcc`: so on a finite lattice `MCcK` excludes every successor- and predecessor-closed family of
  rows of `R_k` in the level-`k` world (C1), via `noCycleK_world_of_meetCycle`.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- Successor-closed: every member has an out-edge (`e ≤ L c`, `L e ≠ L c`) into the set. -/
def SuccClosedK (F : α →o α →o α) (idx : α → ℕ) (C : Set α) : Prop :=
  ∀ c ∈ C, ∃ e ∈ C, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α)

/-- **Chordless MeetCycle, set form** (conjectural). -/
def MCcK (H k : ℕ) (F : α →o α →o α) : Prop :=
  ∀ (idx : α → ℕ) (C : Set α), C.Nonempty →
    (∀ c ∈ C, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1) →
    (∀ c ∈ C, height H c = k) → (∀ c ∈ C, c ≤ (F c)^[idx c] (⊤ : α)) →
    SuccClosedK F idx C →
    (∀ C' ⊆ C, C'.Nonempty → SuccClosedK F idx C' → C' = C) →
    (∀ B, k + 1 < height H B → ¬ F (sInf C) B ≤ sInf C) → False

/-- **MCc ⟹ MeetCycle** on a finite lattice. -/
theorem meetCycle_of_mcc [Finite α] {H k : ℕ} (hM : MCcK H k F) : MeetCycle H k F := by
  classical
  intro idx S hSne hlow hk hself hsucc _hpred hHT
  have hex : ∃ n, ∃ C ⊆ S, C.Nonempty ∧ SuccClosedK F idx C ∧ C.ncard = n := ⟨_, S, le_rfl, hSne, hsucc, rfl⟩
  obtain ⟨C, hCS, hCne, hCsc, hCn⟩ := Nat.find_spec hex
  refine hM idx C hCne (fun c hc => hlow c (hCS hc)) (fun c hc => hk c (hCS hc)) (fun c hc => hself c (hCS hc))
    hCsc ?_ (hHT C hCS hCne)
  intro C' hC' hC'ne hC'sc
  have hmin := Nat.find_min' hex ⟨C', hC'.trans hCS, hC'ne, hC'sc, rfl⟩
  exact Set.eq_of_subset_of_ncard_le hC' (by omega) (Set.toFinite C)

/-- **C1 in the world from MCc** (finite lattice). -/
theorem noCycleK_world_of_mcc [Finite α] {H k : ℕ} (hM : MCcK H k F)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    (idx : α → ℕ) (S : Set α) (hSR : S ⊆ Rk F k) (hSne : S.Nonempty)
    (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1)
    (hk : ∀ c ∈ S, height H c = k) (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α)) :
    False :=
  noCycleK_world_of_meetCycle (meetCycle_of_mcc hM) hk1 idx S hSR hSne hlow hk hself hsucc hpred

/-- **Local chordless MeetCycle** (§34.3z³⁵⁹, conjectural): `MCcK` with HT at the meet replaced by HT at every element
below some row of the set. This is what the world supplies through `tbK` (`R_k` is a down-set), and it is strictly
weaker than `MCcK`, which is refuted at k = 2 (`s359_mcc_*`). `LMCcK` itself is refuted at k = 3 (depth 3,
`s360_lmcc_k3_h6`, §34.3z³⁶⁰); at k = 2 it follows from `EdgeMCcK` (EdgeCycle.lean). -/
def LMCcK (H k : ℕ) (F : α →o α →o α) : Prop :=
  ∀ (idx : α → ℕ) (C : Set α), C.Nonempty →
    (∀ c ∈ C, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1) →
    (∀ c ∈ C, height H c = k) → (∀ c ∈ C, c ≤ (F c)^[idx c] (⊤ : α)) →
    SuccClosedK F idx C →
    (∀ C' ⊆ C, C'.Nonempty → SuccClosedK F idx C' → C' = C) →
    (∀ t, (∃ c ∈ C, t ≤ c) → ∀ B, k + 1 < height H B → ¬ F t B ≤ t) → False

/-- `MCcK` implies its local form. -/
theorem lmcc_of_mcc {H k : ℕ} (hM : MCcK H k F) : LMCcK H k F :=
  fun idx C hne hlow hk hself hsc hmin hHT =>
    hM idx C hne hlow hk hself hsc hmin (hHT _ (hne.elim fun c hc => ⟨c, hc, sInf_le hc⟩))

/-- **C1 in the world from local MCc** (finite lattice): least-cardinality succ-closed subset, HT below its rows
from `tbK`. -/
theorem noCycleK_world_of_lmcc [Finite α] {H k : ℕ} (hM : LMCcK H k F)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    (idx : α → ℕ) (S : Set α) (hSR : S ⊆ Rk F k) (hSne : S.Nonempty)
    (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1)
    (hk : ∀ c ∈ S, height H c = k) (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : SuccClosedK F idx S) : False := by
  classical
  have hex : ∃ n, ∃ C ⊆ S, C.Nonempty ∧ SuccClosedK F idx C ∧ C.ncard = n := ⟨_, S, le_rfl, hSne, hsucc, rfl⟩
  obtain ⟨C, hCS, hCne, hCsc, hCn⟩ := Nat.find_spec hex
  refine hM idx C hCne (fun c hc => hlow c (hCS hc)) (fun c hc => hk c (hCS hc)) (fun c hc => hself c (hCS hc))
    hCsc ?_ ?_
  · intro C' hC' hC'ne hC'sc
    have hmin := Nat.find_min' hex ⟨C', hC'.trans hCS, hC'ne, hC'sc, rfl⟩
    exact Set.eq_of_subset_of_ncard_le hC' (by omega) (Set.toFinite C)
  · rintro t ⟨c, hc, htc⟩ B hB
    exact tbK hk1 (Rk_down k htc (hSR (hCS hc))) hB

end Mordor.OrbitHeight
