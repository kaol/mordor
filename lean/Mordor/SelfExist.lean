import Mordor.LocalSink

/-!
# SelfExist: no K-edge bad pair forces a self-colour (§34.3z³²⁰)

Setting as in `PLSTrap.lean`.  `Col` is any set of atoms ("colours"); each `x ∈ Col` has a low element `L x` of its
own row's descent (in the applications: its landing).  Write `K(x)` for the members of `Col` below `L x`.

* `selfExist`: assume ZT (`hne`), that some `c ∈ Col` has a member `d ≠ c` of `Col` below `L c` (ColourGain at `c`),
  that no member of `Col` lies below its own `L` (no self-colour), and that every K-edge pair shares a member of `Col`
  (`y ≤ L x ⟹ K(x) ∩ K(y) ≠ ∅`: no bad pair is a K-edge).  Then `False`.
  Proof: `d ∈ K(c)` gives `e ∈ K(c) ∩ K(d)`, `e ≠ c, d`; the edges `c → e`, `d → e` give `h ∈ K(c) ∩ K(e)` and
  `g ∈ K(d) ∩ K(e)`; `noTriangle` on `L c, L d, L e` with the atoms `e, h, g` leaves three cases, each refuted:
  `e ≤ L e` (no self-colour), or a second atom shared by `L c` and `L d`, which forces `L c = L d`
  (`join_of_two_atoms`) and then `d ≤ L d`.
  No Tb, no NoFix, no failure of `hint`.
* `selfExist_contra`: the contrapositive form — under ZT, ColourGain at one colour, and no K-edge bad pair, some colour
  lies below its own landing.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

theorem selfExist {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    (Col : α → Prop) (hCol1 : ∀ x, Col x → height H x = 1) (k : α → ℕ)
    (hlow : ∀ x, Col x → height H ((F x)^[k x] (⊤ : α)) ≤ 2)
    {c : α} (hc : Col c) (hCG : ∃ d, Col d ∧ d ≠ c ∧ d ≤ (F c)^[k c] (⊤ : α))
    (hself : ∀ x, Col x → ¬ x ≤ (F x)^[k x] (⊤ : α))
    (hkb : ∀ x y, Col x → Col y → y ≤ (F x)^[k x] (⊤ : α) →
      ∃ e, Col e ∧ e ≤ (F x)^[k x] (⊤ : α) ∧ e ≤ (F y)^[k y] (⊤ : α)) : False := by
  -- the three landings
  set Lc := (F c)^[k c] (⊤ : α) with hLc
  obtain ⟨d, hd, hdc, hdL⟩ := hCG
  set Ld := (F d)^[k d] (⊤ : α) with hLd
  obtain ⟨e, he, heLc, heLd⟩ := hkb c d hc hd hdL
  set Le := (F e)^[k e] (⊤ : α) with hLe
  obtain ⟨h, hh, hhLc, hhLe⟩ := hkb c e hc he heLc
  obtain ⟨g, hg, hgLd, hgLe⟩ := hkb d e hd he heLd
  have hed : e ≠ d := fun h' => hself d hd (h' ▸ heLd)
  have hce : c ≠ e := fun h' => hself c hc (h' ▸ heLc)
  -- a second atom shared by `L c` and `L d` forces `L c = L d`, hence `d ≤ L d`
  have second : ∀ t, Col t → t ≠ e → t ≤ Lc → t ≤ Ld → False := by
    intro t ht hte htc htd
    obtain ⟨h1, -⟩ := join_of_two_atoms hn (hCol1 t ht) (hCol1 e he) hte htc heLc (hlow c hc)
    obtain ⟨h2, -⟩ := join_of_two_atoms hn (hCol1 t ht) (hCol1 e he) hte htd heLd (hlow d hd)
    have hdd : d ≤ Ld := by rw [h2, ← h1]; exact hdL
    exact hself d hd hdd
  have hhe : h ≠ e := fun h' => hself e he (h' ▸ hhLe)
  have hge : g ≠ e := fun h' => hself e he (h' ▸ hgLe)
  rcases noTriangle hn (fun B hB _ => hne B hB) (hlow c hc) (hlow d hd) (hlow e he)
      (hCol1 e he) (hCol1 h hh) (hCol1 g hg) heLc hhLc heLd hgLd hhLe hgLe with h3 | h3 | h3
  · exact hself e he h3
  · exact second h hh hhe hhLc h3
  · exact second g hg hge h3 hgLd

/-- Contrapositive: ZT, ColourGain at one colour `c`, and no K-edge bad pair give a self-colour. -/
theorem selfExist_contra {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    (Col : α → Prop) (hCol1 : ∀ x, Col x → height H x = 1) (k : α → ℕ)
    (hlow : ∀ x, Col x → height H ((F x)^[k x] (⊤ : α)) ≤ 2)
    {c : α} (hc : Col c) (hCG : ∃ d, Col d ∧ d ≠ c ∧ d ≤ (F c)^[k c] (⊤ : α))
    (hkb : ∀ x y, Col x → Col y → y ≤ (F x)^[k x] (⊤ : α) →
      ∃ e, Col e ∧ e ≤ (F x)^[k x] (⊤ : α) ∧ e ≤ (F y)^[k y] (⊤ : α)) :
    ∃ x, Col x ∧ x ≤ (F x)^[k x] (⊤ : α) := by
  by_contra hno
  push_neg at hno
  exact selfExist hn hne Col hCol1 k hlow hc hCG (fun x hx => hno x hx) hkb

end Mordor.OrbitHeight
