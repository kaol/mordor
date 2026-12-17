import Mordor.EdgePolygon

/-!
# §34.3z³⁷¹: the cell at a triple

In a run of equal edge meets, a triple `x = a ⊓ b = b ⊓ c` (consecutive cycle rows `a → b → c`) makes the middle
row `b` and the end row `c` closed for `F x`: each lies on two distinct cycle lines whose owners (`a`, `b` for `b`;
`b`, `c` for `c`) are above `x` (`land_capture_row`), so `closed_point` applies. The middle line `λ_b` (through `b`
and `c`) is then mapped below `b ⊓ c = x` (`line_image_le_edge`): a lower cell of `F x` at a column of height
`k + 1`. This is the structure a triple has and a non-triple edge meet lacks (there the earlier row's second line
is owned by a row not above `x`). The cell is one column height below the HT band (`h y ≥ k + 2`).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **TripleCell.** Rows `a, b, c` of height `k` with descent points `La` (of `a`), `Lb` (of `b`), `Lc` (of `c`),
all of height `k + 1`; `a, b ≤ La`, `b, c ≤ Lb`, `c ≤ Lc`, `La ≠ Lb ≠ Lc`; `x ≤ a, b, c`. Then
`F x Lb ≤ b ⊓ c`. -/
theorem tripleCell {H k : ℕ} (hn : NoChain α (H + 1)) {a b c x : α} {i j l : ℕ}
    (hb : height H b = k) (hc : height H c = k)
    (hLa : height H ((F a)^[i] (⊤ : α)) = k + 1) (hLb : height H ((F b)^[j] (⊤ : α)) = k + 1)
    (hLc : height H ((F c)^[l] (⊤ : α)) = k + 1)
    (hbLa : b ≤ (F a)^[i] (⊤ : α)) (hbLb : b ≤ (F b)^[j] (⊤ : α)) (hcLb : c ≤ (F b)^[j] (⊤ : α))
    (hcLc : c ≤ (F c)^[l] (⊤ : α))
    (hab : (F a)^[i] (⊤ : α) ≠ (F b)^[j] (⊤ : α)) (hbc : (F b)^[j] (⊤ : α) ≠ (F c)^[l] (⊤ : α))
    (hxa : x ≤ a) (hxb : x ≤ b) (hxc : x ≤ c) :
    F x ((F b)^[j] (⊤ : α)) ≤ b ⊓ c := by
  have clA : ∀ A, A ≤ F x A ⊔ (F a)^[i] (⊤ : α) → A ≤ (F a)^[i] (⊤ : α) :=
    fun A hA => land_capture_row hxa le_rfl hA
  have clB : ∀ A, A ≤ F x A ⊔ (F b)^[j] (⊤ : α) → A ≤ (F b)^[j] (⊤ : α) :=
    fun A hA => land_capture_row hxb le_rfl hA
  have clC : ∀ A, A ≤ F x A ⊔ (F c)^[l] (⊤ : α) → A ≤ (F c)^[l] (⊤ : α) :=
    fun A hA => land_capture_row hxc le_rfl hA
  have cb : ∀ A, A ≤ F x A ⊔ b → A ≤ b := closed_point hn hb hLa hLb hab hbLa hbLb clA clB
  have cc : ∀ A, A ≤ F x A ⊔ c → A ≤ c := closed_point hn hc hLb hLc hbc hcLb hcLc clB clC
  have hpre : F x ((F b)^[j] (⊤ : α)) ≤ (F b)^[j] (⊤ : α) := by
    have h1 : F x ((F b)^[j] (⊤ : α)) ≤ F b ((F b)^[j] (⊤ : α)) := (F.mono hxb) _
    have h2 : F b ((F b)^[j] (⊤ : α)) = (F b)^[j + 1] (⊤ : α) := (Function.iterate_succ_apply' _ _ _).symm
    have h3 := rowIter_succ_le (F := F) (x := b) (s := ⊤) le_top j
    exact h1.trans (h2 ▸ h3)
  exact line_image_le_edge (φ := F x) hn hb hc hLb hbLb hcLb hpre cb cc

end Mordor.OrbitHeight
