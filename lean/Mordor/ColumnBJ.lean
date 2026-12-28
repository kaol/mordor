import Mordor.JoinBridge
import Mordor.HingeRegion
import Mordor.TightPoly

/-!
# ColumnBJ: the column-`J` prefixed points (brief run 61, §34.3z⁴⁰⁷)

Setting `k = 2` of `JoinBridge.lean`: `J` the line join of a cycle set, `p = F ⊥ J`, `b J` the least prefixed point of
`F (·) J` (the limit of the column-`J` chain, `colChain_eq_b`).

* `le_bJ_iff`: BJ (`J ≤ b J`) says every prefixed point of `F (·) J` lies above `J`.
* `bJ_ne_of_not_prefixed`: HT at `x` on the column `J` excludes `b J = x`. So under HU_0 (J high) `b J ≠ ⊥`, and under
  HT at a trace atom `t ≤ J`, `b J ≠ t`: the low cases of BJ.
* `le_bJ_of_joinPost`, `flatCross_of_joinPost_flat`, `joinBridge_of_bJ_flatCross`: JoinPost0 ∧ JFlat ⟹ BJ ∧ FlatCross
  ⟹ JBridge (FlatCross: every column-`J` chain point not above `J` is flat).
* `joinWitness_le_line`: a JBridge witness below a row `c` forces `J ≤ λ_c`; so no row and no trace atom is a witness
  when the lines of the cycle set are not all one line.
* `edge_meets_p_of_prefixed`: PJ (`F ⊥ J ≤ J`) makes every edge target meet `p` (HU_0 hinge at `T = J`).
* `closed_of_periodic`, `exists_closed_subcycle`: a finite cycle set contains a closed one (every member has a successor
  and a predecessor inside it).

From brief407/Prefix407.lean (brief run 61), less its six lemmas whose hypothesis `F t J ≤ J` at trace atoms
(JointPrefix) is refuted; `le_bJ_iff` and `bJ_ne_of_not_prefixed` added in the verdict.
-/

namespace Mordor.OrbitHeight

open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **BJ normal form**: `J ≤ b J` iff every prefixed point of `F (·) J` lies above `J`. -/
theorem le_bJ_iff {J : α} : J ≤ b F J ↔ ∀ x, F x J ≤ x → J ≤ x :=
  ⟨fun h _ hx => h.trans (b_le hx), fun h => h _ (col_b (F := F) J).le⟩

/-- **Low cases of BJ**: if `x` is not prefixed in column `J` (for instance HT at `x` with `x ≤ J` and `J` high), then
`b J ≠ x`. -/
theorem bJ_ne_of_not_prefixed {J x : α} (hx : ¬ F x J ≤ x) : b F J ≠ x := by
  intro h; apply hx; rw [← h]; exact (col_b (F := F) J).le

/-- **A JBridge witness below a row is captured by the row's line.** If `y ≤ c` and `J ≤ F y J` then `J` lies below
every point `(F c)^[i] ⊤` of row `c`'s descent from `⊤`, in particular below its landing `λ_c`. So when `J` is not
below `λ_c` (any cycle set whose lines are not all equal), no JBridge witness lies below `c`. -/
theorem joinWitness_le_line {J y c : α} {i : ℕ} (hyc : y ≤ c) (hJ : J ≤ F y J) : J ≤ (F c)^[i] (⊤ : α) :=
  land_capture_row (x := c) (s := y) (c := (F c)^[i] (⊤ : α)) hyc le_rfl (hJ.trans le_sup_left)

/-- **JoinPost0 ⟹ BJ**: `J ≤ F (F ⊥ J) J` gives `J ≤ b J`. -/
theorem le_bJ_of_joinPost {J : α} (hpost : J ≤ F (F ⊥ J) J) : J ≤ b F J := by
  have h1 : F ⊥ J ≤ b F J := ((F.mono bot_le) J).trans (col_b (F := F) J).le
  exact hpost.trans (((F.mono h1) J).trans (col_b (F := F) J).le)

/-- `y ≤ p = F ⊥ J` gives `y ≤ F y J`. -/
theorem self_le_image_of_le_p {J y : α} (hy : y ≤ F ⊥ J) : y ≤ F y J :=
  hy.trans ((F.mono bot_le) J)

/-- **HU_0 hinge at `T = J`.** For an edge `p → c` (rows of height `k`, `c` below both landings, the landings different),
if `J` lies above both landings, `F ⊥ J ≤ J`, and `HT` at `⊥` holds at the high columns above the source landing, then the
target meets `F ⊥ J` above `⊥`. -/
theorem edge_meets_p_of_prefixed {H k : ℕ} (hn : NoChain α (H + 1)) {p c J : α} {ip ic : ℕ}
    (hne : ∀ B, k + 1 < height H B → (F p)^[ip] (⊤ : α) ≤ B → ¬ F ⊥ B ≤ ⊥)
    (hp : height H ((F p)^[ip] (⊤ : α)) = k + 1) (hcL : height H ((F c)^[ic] (⊤ : α)) ≤ k + 1)
    (hc : height H c = k) (hcp : c ≤ (F p)^[ip] (⊤ : α)) (hcc : c ≤ (F c)^[ic] (⊤ : α))
    (h10 : ¬ (F c)^[ic] (⊤ : α) ≤ (F p)^[ip] (⊤ : α))
    (hJp : (F p)^[ip] (⊤ : α) ≤ J) (hJc : (F c)^[ic] (⊤ : α) ≤ J) (hpre : F ⊥ J ≤ J) :
    c ⊓ F ⊥ J ≠ ⊥ :=
  hubHinge_region hn (fun B hB hLB _ => hne B hB hLB)
    (fun _ hA => land_capture_row (x := p) (s := ⊥) bot_le le_rfl hA)
    (fun _ hA => land_capture_row (x := c) (s := ⊥) bot_le le_rfl hA) hp hcL hc hcp hcc h10 hJp hJc hpre

/-- **Closed sub-cycles exist (ladder audit A1).** In a finite nonempty set `S` in which every element has an
`R`-successor in `S`, some nonempty `C ⊆ S` has, at every element, both an `R`-successor and an `R`-predecessor in `C`
(an orbit of a periodic point of a successor choice). Applied to a finite cycle set with the edge relation, this gives a
closed cycle set inside it; its trace atoms are among those of `S`. -/
theorem closed_of_periodic {β : Type*} (S : Set β) (R : β → β → Prop) (f : S → S) (hf : ∀ c, R c.1 (f c).1)
    (y : S) (P : ℕ) (hP : 0 < P) (hy : f^[P] y = y) :
    ∃ C ⊆ S, C.Nonempty ∧ (∀ c ∈ C, ∃ e ∈ C, R c e) ∧ (∀ c ∈ C, ∃ d ∈ C, R d c) := by
  refine ⟨Set.range (fun k : ℕ => (f^[k] y).1), ?_, ⟨_, 0, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩; exact (f^[k] y).2
  · rintro _ ⟨k, rfl⟩
    refine ⟨_, ⟨k + 1, rfl⟩, ?_⟩
    show R (f^[k] y).1 (f^[k + 1] y).1
    rw [Function.iterate_succ_apply']
    exact hf _
  · rintro _ ⟨k, rfl⟩
    refine ⟨_, ⟨k + (P - 1), rfl⟩, ?_⟩
    have h : f (f^[k + (P - 1)] y) = f^[k] y := by
      rw [← Function.iterate_succ_apply' f, show (k + (P - 1)).succ = k + P by omega,
        Function.iterate_add_apply, hy]
    have := hf (f^[k + (P - 1)] y)
    rw [h] at this
    exact this

theorem exists_closed_subcycle {β : Type*} (S : Set β) (hS : S.Finite) (R : β → β → Prop)
    (hne : S.Nonempty) (hsucc : ∀ c ∈ S, ∃ e ∈ S, R c e) :
    ∃ C ⊆ S, C.Nonempty ∧ (∀ c ∈ C, ∃ e ∈ C, R c e) ∧ (∀ c ∈ C, ∃ d ∈ C, R d c) := by
  classical
  haveI : Finite S := hS.to_subtype
  choose g hgS hgR using hsucc
  let f : S → S := fun c => ⟨g c.1 c.2, hgS c.1 c.2⟩
  have hf : ∀ c : S, R c.1 (f c).1 := fun c => hgR c.1 c.2
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] ⟨x0, hx0⟩)
  have key : ∀ a b : ℕ, a < b → f^[a] ⟨x0, hx0⟩ = f^[b] ⟨x0, hx0⟩ →
      ∃ C ⊆ S, C.Nonempty ∧ (∀ c ∈ C, ∃ e ∈ C, R c e) ∧ (∀ c ∈ C, ∃ d ∈ C, R d c) := by
    intro a b hab he
    refine closed_of_periodic S R f hf (f^[a] ⟨x0, hx0⟩) (b - a) (by omega) ?_
    rw [← Function.iterate_add_apply, show b - a + a = b by omega, ← he]
  rcases lt_or_gt_of_ne hmn with h | h
  · exact key m n h heq
  · exact key n m h heq.symm

/-- **BJ ∧ FlatCross ⟹ JBridge (programme B).** If `J ≤ b J`, `J ≠ ⊥`, and every column-`J` chain point that is not above
`J` is flat, then the last chain point before the crossing is a flat witness: `F ⊥ y = ⊥ ∧ J ≤ F y J`. -/
theorem joinBridge_of_bJ_flatCross {H : ℕ} (hn : NoChain α (H + 1)) {J : α} (hbJ : J ≤ b F J) (hJ0 : ¬ J ≤ ⊥)
    (hflat : ∀ i, ¬ J ≤ (col F J)^[i] (⊥ : α) → F ⊥ ((col F J)^[i] (⊥ : α)) = ⊥) :
    ∃ y, F ⊥ y = ⊥ ∧ J ≤ F y J := by
  classical
  obtain ⟨i0, hi0⟩ := colChain_eq_b (F := F) hn J
  have hex : ∃ i, J ≤ (col F J)^[i] (⊥ : α) := ⟨i0, hi0 ▸ hbJ⟩
  set i := Nat.find hex with hidef
  have hi : J ≤ (col F J)^[i] (⊥ : α) := Nat.find_spec hex
  cases hcase : i with
  | zero => rw [hcase] at hi; exact absurd hi hJ0
  | succ j =>
    have hj : ¬ J ≤ (col F J)^[j] (⊥ : α) := Nat.find_min hex (by omega)
    refine ⟨(col F J)^[j] ⊥, hflat j hj, ?_⟩
    rw [hcase, Function.iterate_succ_apply'] at hi
    exact hi

/-- **JoinPost0 ∧ JFlat ⟹ FlatCross**: with `p = F ⊥ J` flat and `J ≤ F p J`, the only column-`J` chain points not above
`J` are `⊥` and `p`, and both are flat. So (BJ, FlatCross) is implied by (JoinPost0, JFlat) and implies JBridge. -/
theorem flatCross_of_joinPost_flat {J : α} (hflat : F ⊥ (F ⊥ J) = ⊥) (hpost : J ≤ F (F ⊥ J) J) :
    ∀ i, ¬ J ≤ (col F J)^[i] (⊥ : α) → F ⊥ ((col F J)^[i] (⊥ : α)) = ⊥ := by
  intro i hi
  match i with
  | 0 => exact le_bot_iff.1 (((F ⊥).monotone bot_le).trans hflat.le)
  | 1 => exact hflat
  | n + 2 =>
    exfalso; apply hi
    have h2 : (col F J)^[2] (⊥ : α) = F (F ⊥ J) J := rfl
    exact hpost.trans (h2 ▸ colChain_mono (F := F) J (by omega : 2 ≤ n + 2))

end Mordor.OrbitHeight
