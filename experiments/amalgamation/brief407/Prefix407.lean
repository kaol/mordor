import Mordor

/-!
# Prefix407 (brief run 61): the column-`J` chain, and the hinge at the line join `J`

Setting `k = 2` of `JoinBridge.lean`: rows `c` of height 2 with landings `λ_c = (F c)^[i] ⊤` of height 3, `J` an upper
bound of the lines of a cycle set, `p = F ⊥ J`.

Lead of brief run 61 (BJ ∧ FlatCross ⟹ JBridge, and its placement under JoinPost0 ∧ JFlat):
* `joinBridge_of_bJ_flatCross`: `J ≤ b J`, `J ≠ ⊥`, every column-`J` chain point not above `J` flat ⟹ JBridge.
* `flatCross_of_joinPost_flat`: JoinPost0 ∧ JFlat ⟹ FlatCross;  `le_bJ_of_joinPost`: JoinPost0 ⟹ BJ.
Ladder audit: `exists_closed_subcycle` / `closed_of_periodic` (a finite cycle set contains a closed one).

The prefix lemmas below (`edge_meets_p_of_prefixed`, `edge_le_traceImage_of_prefixed`, the cover assembly and
`le_bJ_iff_cover`) are conditional lemmas. Their hypothesis `F t J ≤ J` at trace atoms (JointPrefix, and its restriction
to atoms `t ≤ p`) is REFUTED on gl_U8_R4_s3 (brief407 cex/cex407_jointprefix_U8R4.json, cex407_jointprefixp_U8R4.json).
Only the `t = ⊥` case (PJ, `F ⊥ J ≤ J`) survives, which `edge_meets_p_of_prefixed` uses.

* `joinWitness_le_line`: a JBridge witness `y` (`J ≤ F y J`) that lies below a row `c` forces `J ≤ λ_c`. So no JBridge
  witness lies below a row of a cycle set whose line join is not a single line (capture, `land_capture_row`).
* `le_bJ_of_joinPost`: JoinPost0 (`J ≤ F p J`) gives `J ≤ b J` (BJ: every column-`J` prefixed point lies above `J`).
* `self_le_image_of_le_p`: `y ≤ p` gives `y ≤ F y J`.
* `edge_meets_p_of_prefixed` (HU_0 hinge at `T = J`): if `F ⊥ J ≤ J` and `HT` at `⊥` holds on high columns above the
  source line, every edge target meets `p` above `⊥` (`hubHinge_region` at `T = J`).
* `edge_le_traceImage_of_prefixed` (trace hinge at `T = J`): if `F t J ≤ J` for an atom `t` in the edge meet with HT at
  `t` above the source line, the target satisfies `c ≤ F t J ⊔ t` (`hingeK_U` at `T = J`).
* `joinPost_of_cover` (conditional payoff of the lead): if every row of a family below `J` (whose upper bounds are all
  above `J`) is covered as `c ≤ F t J ⊔ t` with `t ≤ y` and `y ≤ F y J`, then `J ≤ F y J`; with `y` flat this is
  JBridge (`joinBridge_of_cover`).
* `joinBridge_of_jointPrefix_cover`: the assembly in landing form.
-/

namespace Mordor.OrbitHeight

open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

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

/-- **Trace hinge at `T = J`.** For an edge `p → c` whose meet contains `t` of height `k − 1` with HT at `t` above the
source landing, if `J` lies above both landings and `F t J ≤ J`, then `c ≤ F t J ⊔ t`. -/
theorem edge_le_traceImage_of_prefixed {H k : ℕ} (hn : NoChain α (H + 1)) {t p c J : α} {ip ic : ℕ}
    (hht : ∀ B, k + 1 < height H B → (F p)^[ip] (⊤ : α) ≤ B → ¬ F t B ≤ t)
    (htp : t ≤ p) (htc : t ≤ c) (ht : height H t + 1 = k)
    (hp : height H ((F p)^[ip] (⊤ : α)) = k + 1) (hcL : height H ((F c)^[ic] (⊤ : α)) ≤ k + 1)
    (hc : height H c = k) (hcp : c ≤ (F p)^[ip] (⊤ : α)) (hcc : c ≤ (F c)^[ic] (⊤ : α))
    (h10 : ¬ (F c)^[ic] (⊤ : α) ≤ (F p)^[ip] (⊤ : α))
    (hJp : (F p)^[ip] (⊤ : α) ≤ J) (hJc : (F c)^[ic] (⊤ : α) ≤ J) (hpre : F t J ≤ J) :
    c ≤ F t J ⊔ t :=
  hingeK_U hn ht (fun B hB hLB _ => hht B hB hLB)
    (fun _ hA => land_capture_row htp le_rfl hA) (fun _ hA => land_capture_row htc le_rfl hA)
    hp hcL hc htc hcp hcc h10 hJp hJc hpre

/-- **Covering gives JoinPost at `y`.** If every member `c` of a family `C` is covered as `c ≤ F t J ⊔ t` by some `t ≤ y`,
every upper bound of `C` lies above `J`, and `y ≤ F y J`, then `J ≤ F y J`. -/
theorem joinPost_of_cover {J y : α} (C : Set α)
    (hJ : ∀ T, (∀ c ∈ C, c ≤ T) → J ≤ T)
    (hcov : ∀ c ∈ C, ∃ t, t ≤ y ∧ c ≤ F t J ⊔ t) (hy : y ≤ F y J) : J ≤ F y J :=
  hJ _ fun c hc => by
    obtain ⟨t, hty, hct⟩ := hcov c hc
    exact hct.trans (sup_le (((F.mono hty) J).trans le_rfl) (hty.trans hy))

/-- **JBridge from a flat cover.** -/
theorem joinBridge_of_cover {J y : α} (C : Set α)
    (hJ : ∀ T, (∀ c ∈ C, c ≤ T) → J ≤ T)
    (hcov : ∀ c ∈ C, ∃ t, t ≤ y ∧ c ≤ F t J ⊔ t) (hy : y ≤ F y J) (hflat : F ⊥ y = ⊥) :
    ∃ w, F ⊥ w = ⊥ ∧ J ≤ F w J :=
  ⟨y, hflat, joinPost_of_cover C hJ hcov hy⟩

/-- **Hinge output below `b J`.** `c ≤ F t J ⊔ t` and `t ≤ b J` give `c ≤ b J`. -/
theorem target_le_bJ {J t c : α} (hct : c ≤ F t J ⊔ t) (ht : t ≤ b F J) : c ≤ b F J :=
  hct.trans (sup_le (((F.mono ht) J).trans (col_b (F := F) J).le) ht)

/-- **BJ normal form under the hinge outputs.** If every member of `C` is covered as `c ≤ F t J ⊔ t` by a `t` in a set
`A`, and `J` is the least upper bound of `C` (every upper bound of `C` is above `J`), then `J ≤ b J` iff every `t ∈ A`
below `J` lies below `b J`, provided every `t ∈ A` lies below `J`. -/
theorem le_bJ_iff_cover {J : α} (C A : Set α)
    (hJ : ∀ T, (∀ c ∈ C, c ≤ T) → J ≤ T) (hAJ : ∀ t ∈ A, t ≤ J)
    (hcov : ∀ c ∈ C, ∃ t ∈ A, c ≤ F t J ⊔ t) : J ≤ b F J ↔ ∀ t ∈ A, t ≤ b F J := by
  constructor
  · exact fun h t ht => (hAJ t ht).trans h
  · intro h
    exact hJ _ fun c hc => by
      obtain ⟨t, ht, hct⟩ := hcov c hc
      exact target_le_bJ hct (h t ht)

/-- **Assembly (landing form).** `C` is a set of rows (height `k`, landings `λ_c = (F c)^[idx c] ⊤` of height ≤ `k+1`,
all below `J`), every upper bound of `C` lies above `J`, and every `c ∈ C` is the target of an edge `q → c` with `q ∈ C`
whose meet contains an element `t` of height `k − 1` with: `t ≤ y`, HT at `t` above `λ_q`, and `F t J ≤ J` (JointPrefix at
`t`). If `y ≤ F y J` then `J ≤ F y J`; if `y` is also flat, JBridge holds with witness `y`. -/
theorem joinBridge_of_jointPrefix_cover {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (C : Set α) {J y : α}
    (hk : ∀ c ∈ C, height H c = k) (hlow : ∀ c ∈ C, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1)
    (hself : ∀ c ∈ C, c ≤ (F c)^[idx c] (⊤ : α)) (hJl : ∀ c ∈ C, (F c)^[idx c] (⊤ : α) ≤ J)
    (hJ : ∀ T, (∀ c ∈ C, c ≤ T) → J ≤ T)
    (hin : ∀ c ∈ C, ∃ q ∈ C, ∃ t : α, c ≤ (F q)^[idx q] (⊤ : α) ∧
      ¬ (F c)^[idx c] (⊤ : α) ≤ (F q)^[idx q] (⊤ : α) ∧ height H ((F q)^[idx q] (⊤ : α)) = k + 1 ∧
      t ≤ q ∧ t ≤ c ∧ height H t + 1 = k ∧ t ≤ y ∧ F t J ≤ J ∧
      ∀ B, k + 1 < height H B → (F q)^[idx q] (⊤ : α) ≤ B → ¬ F t B ≤ t)
    (hy : y ≤ F y J) (hflat : F ⊥ y = ⊥) : ∃ w, F ⊥ w = ⊥ ∧ J ≤ F w J := by
  refine joinBridge_of_cover C hJ (fun c hc => ?_) hy hflat
  obtain ⟨q, hq, t, hcq, hne, hq3, htq, htc, ht, hty, hpre, hht⟩ := hin c hc
  exact ⟨t, hty, edge_le_traceImage_of_prefixed hn hht htq htc ht hq3 (hlow c hc) (hk c hc) hcq (hself c hc) hne
    (hJl q hq) (hJl c hc) hpre⟩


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

#print axioms Mordor.OrbitHeight.joinWitness_le_line
#print axioms Mordor.OrbitHeight.le_bJ_of_joinPost
#print axioms Mordor.OrbitHeight.self_le_image_of_le_p
#print axioms Mordor.OrbitHeight.edge_meets_p_of_prefixed
#print axioms Mordor.OrbitHeight.edge_le_traceImage_of_prefixed
#print axioms Mordor.OrbitHeight.joinPost_of_cover
#print axioms Mordor.OrbitHeight.joinBridge_of_cover
#print axioms Mordor.OrbitHeight.joinBridge_of_jointPrefix_cover
#print axioms Mordor.OrbitHeight.target_le_bJ
#print axioms Mordor.OrbitHeight.le_bJ_iff_cover
#print axioms Mordor.OrbitHeight.closed_of_periodic
#print axioms Mordor.OrbitHeight.exists_closed_subcycle
#print axioms Mordor.OrbitHeight.joinBridge_of_bJ_flatCross
#print axioms Mordor.OrbitHeight.flatCross_of_joinPost_flat
