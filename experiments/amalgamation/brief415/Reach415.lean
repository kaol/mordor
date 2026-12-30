import Mordor.FSharp

/-!
# Reach415 (brief run 64): LowReach — BJ from the descents, with no JOut, no OAF, no distributivity

`G` is any map above `F` (in practice `G = F♯` of the row descents, `fsharp_reduction`). A **reach set** for the data
(items, descent steps, `J`) is an element `z` such that
* (start) for every `y ≤ J` of height ≥ 4 some atom `a ≤ z` lies below `G ⊥ y`;
* (item step) at every item `(p, c, t)` with `t ≤ z`, and every `T` with `L p ⊔ L c ≤ T ≤ J` and `z ⊓ G t T ≤ T`: `c ≤ z`;
* (descent step) for every datum `F q d = v` with `q ≤ z` and `d ≤ J`: `v ≤ z`.

* `reach_of_prefixed`: under HU_0 and the hinge outputs (at every `F t`-prefixed `T ≥ L p ⊔ L c`), every prefixed point
  `x` of the column `F (·) J` is a reach set.
* `le_bJ_of_reach` (**payoff**): if every reach set lies above `J` (JointReach(2)), then `J ≤ b F J`.
* `le_bJ_of_lowReach`: the same with the item step asking `G t T ≤ T` instead of `z ⊓ G t T ≤ T` (LowReach(2), a
  stronger hypothesis on the data, i.e. a smaller class of steps).
* `le_bJ_of_reach_fsharp`: the payoff with `G = F♯` of the descents and the hinge outputs at the hinge tops.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α]

/-- A reach set (JointReach form). -/
def IsReach {H : ℕ} (G : α →o α →o α) (Item : α → α → α → Prop) (L : α → α) (D : α → α → α → Prop)
    (J z : α) : Prop :=
  (∀ y ≤ J, 3 < height H y → ∃ a, height H a = 1 ∧ a ≤ z ∧ a ≤ G ⊥ y) ∧
  (∀ p c t, Item p c t → t ≤ z → ∀ T, L p ⊔ L c ≤ T → T ≤ J → z ⊓ G t T ≤ T → c ≤ z) ∧
  (∀ q d v, D q d v → q ≤ z → d ≤ J → v ≤ z)

variable {F G : α →o α →o α}

/-- **Every column-`J` prefixed point is a reach set** (HU_0, the hinge outputs, `F ≤ G`, the data true for `F`). -/
theorem reach_of_prefixed {H : ℕ} (hn : NoChain α (H + 1)) (hFG : ∀ x y, F x y ≤ G x y)
    {Item : α → α → α → Prop} {L : α → α} {D : α → α → α → Prop} {J x : α}
    (hu0 : ∀ B, 3 < height H B → ¬ F ⊥ B ≤ ⊥)
    (hout : ∀ p c t, Item p c t → ∀ T, L p ⊔ L c ≤ T → F t T ≤ T → c ≤ F t T ⊔ t)
    (hD : ∀ q d v, D q d v → F q d = v)
    (hx : F x J ≤ x) : IsReach (H := H) G Item L D J x := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hyJ hy
    obtain ⟨a, hay, ha⟩ := exists_atom_le_of_ne_bot hn (fun h => hu0 y hy h.le)
    exact ⟨a, ha, hay.trans (((F ⊥).mono hyJ).trans (((F.mono bot_le) J).trans hx)), hay.trans (hFG ⊥ y)⟩
  · intro p c t hit htx T hA hTJ hz
    have hFx : F t T ≤ x := ((F.mono htx) T).trans (((F x).mono hTJ).trans hx)
    have hpre : F t T ≤ T := (le_inf hFx (hFG t T)).trans hz
    exact (hout p c t hit T hA hpre).trans (sup_le hFx htx)
  · intro q d v hdat hqx hdJ
    rw [← hD q d v hdat]
    exact ((F.mono hqx) d).trans (((F x).mono hdJ).trans hx)

/-- **Payoff: JointReach(2) ⟹ BJ.** -/
theorem le_bJ_of_reach {H : ℕ} (hn : NoChain α (H + 1)) (hFG : ∀ x y, F x y ≤ G x y)
    {Item : α → α → α → Prop} {L : α → α} {D : α → α → α → Prop} {J : α}
    (hu0 : ∀ B, 3 < height H B → ¬ F ⊥ B ≤ ⊥)
    (hout : ∀ p c t, Item p c t → ∀ T, L p ⊔ L c ≤ T → F t T ≤ T → c ≤ F t T ⊔ t)
    (hD : ∀ q d v, D q d v → F q d = v)
    (hreach : ∀ z, IsReach (H := H) G Item L D J z → J ≤ z) : J ≤ b F J :=
  le_bJ_iff.mpr fun _ hx => hreach _ (reach_of_prefixed hn hFG hu0 hout hD hx)

/-- **Payoff: LowReach(2) ⟹ BJ** (item step only at `T` with `G t T ≤ T`; such `z` include all reach sets). -/
theorem le_bJ_of_lowReach {H : ℕ} (hn : NoChain α (H + 1)) (hFG : ∀ x y, F x y ≤ G x y)
    {Item : α → α → α → Prop} {L : α → α} {D : α → α → α → Prop} {J : α}
    (hu0 : ∀ B, 3 < height H B → ¬ F ⊥ B ≤ ⊥)
    (hout : ∀ p c t, Item p c t → ∀ T, L p ⊔ L c ≤ T → F t T ≤ T → c ≤ F t T ⊔ t)
    (hD : ∀ q d v, D q d v → F q d = v)
    (hlow : ∀ z, (∀ y ≤ J, 3 < height H y → ∃ a, height H a = 1 ∧ a ≤ z ∧ a ≤ G ⊥ y) →
      (∀ p c t, Item p c t → t ≤ z → ∀ T, L p ⊔ L c ≤ T → T ≤ J → G t T ≤ T → c ≤ z) →
      (∀ q d v, D q d v → q ≤ z → d ≤ J → v ≤ z) → J ≤ z) : J ≤ b F J :=
  le_bJ_of_reach hn hFG hu0 hout hD fun z ⟨h1, h2, h3⟩ =>
    hlow z h1 (fun p c t hit htz T hA hTJ hG => h2 p c t hit htz T hA hTJ (inf_le_right.trans hG)) h3

/-- **Payoff with `G = F♯`** of the descents of a set `S` of pairwise incomparable rows, the hinge outputs given at the
hinge tops (`hingeOut_iff_top`). -/
theorem le_bJ_of_reach_fsharp {H : ℕ} (hn : NoChain α (H + 1)) {S : Set α} {ix : α → ℕ}
    (hanti : ∀ q ∈ S, ∀ q' ∈ S, q ≤ q' → q = q')
    {Item : α → α → α → Prop} {L : α → α} {J : α}
    (hu0 : ∀ B, 3 < height H B → ¬ F ⊥ B ≤ ⊥)
    (hout : ∀ p c t, Item p c t → c ≤ F t (hingeTop F t (L p) (L c)) ⊔ t)
    (hreach : ∀ z, IsReach (H := H) (fsharp (descData F S ix)) Item L (descData F S ix) J z → J ≤ z) :
    J ≤ b F J := by
  have hle := (fsharp_reduction (F := F) (S := S) (ix := ix) hanti).1
  refine le_bJ_of_reach hn hle hu0 ?_ (fun _ _ _ h => descData_val h) hreach
  intro p c t hit T hA hT
  exact hingeOut_iff_top.mpr (hout p c t hit) T (le_sup_left.trans hA) (le_sup_right.trans hA) hT

/-! ### ReachHT: the start condition at `⊥` and at the edge atoms, from HT on the columns below `J` -/

/-- A reach set in the HT form: `z ⊓ G s B ≰ s` for `s = ⊥` and for every marked atom `s ≤ z` (in practice the
edge-meet atoms of `S`), at every `B` of height ≥ 4 with `s ≤ B ≤ J`; the item step in its `z`-relative form; the descent
step. With `s = ⊥` the first clause is the start condition of `IsReach` (an atom below `z ⊓ G ⊥ B`). -/
def IsReachHT {H : ℕ} (G : α →o α →o α) (Item : α → α → α → Prop) (L : α → α) (D : α → α → α → Prop)
    (EA : α → Prop) (J z : α) : Prop :=
  (∀ B, 3 < height H B → B ≤ J → ¬ z ⊓ G ⊥ B ≤ ⊥) ∧
  (∀ t, EA t → t ≤ z → ∀ B, 3 < height H B → t ≤ B → B ≤ J → ¬ z ⊓ G t B ≤ t) ∧
  (∀ p c t, Item p c t → t ≤ z → ∀ T, L p ⊔ L c ≤ T → T ≤ J → z ⊓ G t T ≤ T → c ≤ z) ∧
  (∀ q d v, D q d v → q ≤ z → d ≤ J → v ≤ z)

/-- Every column-`J` prefixed point is an HT-reach set (HU_0 and HT at the marked atoms on the columns below `J`, the
hinge outputs, `F ≤ G`, the data true for `F`). -/
theorem reachHT_of_prefixed {H : ℕ} (hFG : ∀ x y, F x y ≤ G x y)
    {Item : α → α → α → Prop} {L : α → α} {D : α → α → α → Prop} {EA : α → Prop} {J x : α}
    (hu0 : ∀ B, 3 < height H B → B ≤ J → ¬ F ⊥ B ≤ ⊥)
    (hht : ∀ t, EA t → ∀ B, 3 < height H B → t ≤ B → B ≤ J → ¬ F t B ≤ t)
    (hout : ∀ p c t, Item p c t → ∀ T, L p ⊔ L c ≤ T → F t T ≤ T → c ≤ F t T ⊔ t)
    (hD : ∀ q d v, D q d v → F q d = v)
    (hx : F x J ≤ x) : IsReachHT (H := H) G Item L D EA J x := by
  have hcol : ∀ s B, s ≤ x → B ≤ J → F s B ≤ x := fun s B hs hB =>
    ((F.mono hs) B).trans (((F x).mono hB).trans hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB hBJ hz
    exact hu0 B hB hBJ ((le_inf (hcol ⊥ B bot_le hBJ) (hFG ⊥ B)).trans hz)
  · intro t ht htx B hB htB hBJ hz
    exact hht t ht B hB htB hBJ ((le_inf (hcol t B htx hBJ) (hFG t B)).trans hz)
  · intro p c t hit htx T hA hTJ hz
    have hFx := hcol t T htx hTJ
    exact (hout p c t hit T hA ((le_inf hFx (hFG t T)).trans hz)).trans (sup_le hFx htx)
  · intro q d v hdat hqx hdJ
    rw [← hD q d v hdat]; exact hcol q d hqx hdJ

/-- **Payoff: ReachHT(2) ⟹ BJ** (no JOut, no OAF, no distributive facts). -/
theorem le_bJ_of_reachHT {H : ℕ} (hFG : ∀ x y, F x y ≤ G x y)
    {Item : α → α → α → Prop} {L : α → α} {D : α → α → α → Prop} {EA : α → Prop} {J : α}
    (hu0 : ∀ B, 3 < height H B → B ≤ J → ¬ F ⊥ B ≤ ⊥)
    (hht : ∀ t, EA t → ∀ B, 3 < height H B → t ≤ B → B ≤ J → ¬ F t B ≤ t)
    (hout : ∀ p c t, Item p c t → ∀ T, L p ⊔ L c ≤ T → F t T ≤ T → c ≤ F t T ⊔ t)
    (hD : ∀ q d v, D q d v → F q d = v)
    (hreach : ∀ z, IsReachHT (H := H) G Item L D EA J z → J ≤ z) : J ≤ b F J :=
  le_bJ_iff.mpr fun _ hx => hreach _ (reachHT_of_prefixed hFG hu0 hht hout hD hx)

/-- The same with `G = F♯` of the descents of pairwise incomparable rows and the hinge outputs at the hinge tops. -/
theorem le_bJ_of_reachHT_fsharp {H : ℕ} {S : Set α} {ix : α → ℕ}
    (hanti : ∀ q ∈ S, ∀ q' ∈ S, q ≤ q' → q = q')
    {Item : α → α → α → Prop} {L : α → α} {EA : α → Prop} {J : α}
    (hu0 : ∀ B, 3 < height H B → B ≤ J → ¬ F ⊥ B ≤ ⊥)
    (hht : ∀ t, EA t → ∀ B, 3 < height H B → t ≤ B → B ≤ J → ¬ F t B ≤ t)
    (hout : ∀ p c t, Item p c t → c ≤ F t (hingeTop F t (L p) (L c)) ⊔ t)
    (hreach : ∀ z, IsReachHT (H := H) (fsharp (descData F S ix)) Item L (descData F S ix) EA J z → J ≤ z) :
    J ≤ b F J := by
  have hle := (fsharp_reduction (F := F) (S := S) (ix := ix) hanti).1
  refine le_bJ_of_reachHT hle hu0 hht ?_ (fun _ _ _ h => descData_val h) hreach
  intro p c t hit T hA hT
  exact hingeOut_iff_top.mpr (hout p c t hit) T (le_sup_left.trans hA) (le_sup_right.trans hA) hT

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.le_bJ_of_reach
#print axioms Mordor.OrbitHeight.le_bJ_of_lowReach
#print axioms Mordor.OrbitHeight.le_bJ_of_reach_fsharp
#print axioms Mordor.OrbitHeight.le_bJ_of_reachHT
#print axioms Mordor.OrbitHeight.le_bJ_of_reachHT_fsharp

