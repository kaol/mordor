import Mordor.RaiseLift

/-!
# EnvLand: envelopes lie above landings (§34.3z³⁴⁰)

* `iter_le_envE`: at a high column `y`, the descent envelope `envE F H x y` lies above every low element `u_i(x)` of
  row `x`'s descent (the members `u_{j+1}` of `succSet` have `y ≤ u_j`, so `j < i`).
* `land_not_le_row`: with Tb at `x`, the landing `λ(x) = u_i(x)` (first low index `i`) is not below `x`.
* `envNv_noViol_lineFree`, `envNv_noViol_oneLine`: at a cut `w` above the landing of the row that defines the envelope
  hull at an atom `c` of `Z` (`c` itself when no line of `Z` lies above `c`, else the unique such line), `c` is not a
  Tb_w violator of `envN`. So every envN violator at `w` is either a line-free atom whose landing is not below `w` or an
  atom with a line of `Z` above it.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

theorem iter_le_envE {H : ℕ} (hn : NoChain α (H + 1)) {x y : α} (hy : 2 < height H y) {i : ℕ}
    (hi : height H ((F x)^[i] (⊤ : α)) ≤ 2) : (F x)^[i] (⊤ : α) ≤ envE F H x y := by
  unfold envE; rw [if_pos hy]
  refine le_sInf ?_
  rintro w ⟨j, hj, rfl⟩
  have hji : j < i := by
    by_contra hc; push_neg at hc
    have h1 := hj.trans (iter_antitone_of_le (F x).monotone (le_top : F x ⊤ ≤ ⊤) hc)
    have := (height_strictMono hn).monotone h1; omega
  exact iter_antitone_of_le (F x).monotone (le_top : F x ⊤ ≤ ⊤) hji

theorem land_not_le_row {H : ℕ} {x : α} {i : ℕ}
    (hmin : ∀ j < i, 2 < height H ((F x)^[j] (⊤ : α))) (htop : 2 < height H (⊤ : α))
    (hTb : ∀ y, 2 < height H y → ¬ F x y ≤ x) : ¬ (F x)^[i] (⊤ : α) ≤ x := by
  intro hle
  cases i with
  | zero => exact hTb ⊤ htop (le_top.trans (by simpa using hle))
  | succ k =>
    rw [Function.iterate_succ_apply'] at hle
    exact hTb _ (hmin k (Nat.lt_succ_self k)) hle

theorem envNv_noViol_lineFree {H : ℕ} (hn : NoChain α (H + 1)) {c w y : α} {i : ℕ}
    (hc0 : F ⊥ c = ⊥) (hc2 : height H c ≤ 2) (hcb : c ≠ ⊥) (hfree : ¬ (upLines F H c).Nonempty)
    (hi : height H ((F c)^[i] (⊤ : α)) ≤ 2) (hmin : ∀ j < i, 2 < height H ((F c)^[j] (⊤ : α)))
    (htop : 2 < height H (⊤ : α)) (hTb : ∀ y, 2 < height H y → ¬ F c y ≤ c)
    (hiw : (F c)^[i] (⊤ : α) ≤ w) (hy : 2 < height H y) : ¬ envNv F H c y ⊓ w ≤ c := by
  intro hle
  have hv : envNv F H c y = envE F H c y := by
    unfold envNv; rw [if_pos ⟨hc0, hc2⟩, if_neg hcb, if_neg hfree]
  rw [hv] at hle
  exact land_not_le_row hmin htop hTb ((le_inf (iter_le_envE hn hy hi) hiw).trans hle)

theorem envNv_noViol_oneLine {H : ℕ} (hn : NoChain α (H + 1)) {c m w y : α} {i : ℕ}
    (hc0 : F ⊥ c = ⊥) (hc2 : height H c ≤ 2) (hcb : c ≠ ⊥) (hm : m ∈ upLines F H c)
    (huniq : ∀ m' ∈ upLines F H c, m' = m)
    (hi : height H ((F m)^[i] (⊤ : α)) ≤ 2) (hmin : ∀ j < i, 2 < height H ((F m)^[j] (⊤ : α)))
    (htop : 2 < height H (⊤ : α)) (hTb : ∀ y, 2 < height H y → ¬ F m y ≤ m)
    (hiw : (F m)^[i] (⊤ : α) ≤ w) (hy : 2 < height H y) : ¬ envNv F H c y ⊓ w ≤ c := by
  intro hle
  have hv : envE F H m y ≤ envNv F H c y := by
    unfold envNv; rw [if_pos ⟨hc0, hc2⟩, if_neg hcb, if_pos ⟨m, hm⟩]
    exact le_iInf₂ fun m' hm' => by rw [huniq m' hm']
  exact land_not_le_row hmin htop hTb
    (((le_inf ((iter_le_envE hn hy hi).trans hv) hiw).trans hle).trans hm.2.2)

/-- §34.3z³⁴¹: an atom under lines of `Z` is not an envN violator at `w` once some `b ≤ w`, `b ≰ c`, lies below a low
element of every such line's descent (e.g. below all their landings). -/
theorem envNv_noViol_common {H : ℕ} (hn : NoChain α (H + 1)) {c w y b : α}
    (hc0 : F ⊥ c = ⊥) (hc2 : height H c ≤ 2) (hcb : c ≠ ⊥) (hne : (upLines F H c).Nonempty)
    (hb : ∀ m ∈ upLines F H c, ∃ i, height H ((F m)^[i] (⊤ : α)) ≤ 2 ∧ b ≤ (F m)^[i] (⊤ : α))
    (hbw : b ≤ w) (hbc : ¬ b ≤ c) (hy : 2 < height H y) : ¬ envNv F H c y ⊓ w ≤ c := by
  intro hle
  have hv : b ≤ envNv F H c y := by
    unfold envNv; rw [if_pos ⟨hc0, hc2⟩, if_neg hcb, if_pos hne]
    exact le_iInf₂ fun m hm => by
      obtain ⟨i, hi, hbi⟩ := hb m hm; exact hbi.trans (iter_le_envE hn hy hi)
  exact hbc ((le_inf hv hbw).trans hle)

/-- §34.3z³⁴¹: the envelope hull lies above `φ(y)` at every column. So an
envN violator `(c, y)` at `w` (with `φ(y) ≠ ⊥`) has `envN(c, y) ⊓ w = c` exactly. -/
theorem phi_le_envNv {H : ℕ} (c y : α) : F ⊥ y ≤ envNv F H c y :=
  ((F.mono bot_le) y).trans (le_envNv (F := F) (H := H) c y)

end Mordor.OrbitHeight
