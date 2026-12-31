import Mordor.FlatGfp

/-!
# CycleAtom: the cycle-atom gfp lemma (§34.3z⁴²⁰, from brief run 66)

For a directed cycle `c 0 → c 1 → c 2 → …` (period `n`) of height-2 rows with height-3 lines `L (c i)`
(`c (i+1) ≤ L (c i)`, `L (c (i+1)) ≠ L (c i)`), let `e i = c i ⊓ c (i+1)` be the edge meets (atoms).
Under HU_1, for every `s` above all the edge atoms, the least `F s`-prefixed bound `T` of all lines is post-fixed in
row `s` (`T ≤ F s T`), provided one edge atom is join-prime against its predecessor (`hstart`; automatic in a
distributive lattice when the atoms are not all equal). Hence `L (c 0) ⊔ L (c 1) ≤ a F s`: the gfp of row `s` is high.

* `cycleAtom_gfp_dom`: the domination form (F (m_i) T ≤ F s T at the least bound T); `cycleAtom_gfp` is m_i ≤ s.
* `cycleAtom_gfp`: the lemma (any lattice, `hstart` as hypothesis).
* `atom_le_of_le_sup_atom`: `hstart` from the distributive law and two distinct atoms.
* `cycleAtom_gfp_dist`: the distributive form (no `hstart`; the edge atoms not all equal, the constant-atom case being
  the situation of `noClosedCycleK_region`, not re-derived here).
* `noCycle_of_atomJoinStage_world`: an edge-atom upper bound `s ∈ R_2` contradicts `R_3` tight (k = 2).
* `noCycle_of_atomJoinFlat_ah`: an edge-atom upper bound `s ∈ R_1` contradicts `AH_1`.
* `edgeAtom_mem_one`, `row_mem_one_of_atoms_ne`, `someRow_mem_one` (§34.3z⁴²¹): every edge atom of a cycle is in `R_1`
  (no world); a row with two distinct edge atoms is flat (no world); under HU_1 some row of every cycle is in `R_1`.
* `hingeTop_le_a_iff`: for `s ≤ y`, the hinge top over `s` lies below `a F y` iff the line join does (so D2 is ARoute(2)
  restated, and D2M = D2MS).
-/

namespace Mordor.OrbitHeight

open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- Periodicity iterated. -/
theorem per_mul' {c : ℕ → α} {n : ℕ} (hper : ∀ i, c (i + n) = c i) (j N : ℕ) : c (j + n * N) = c j := by
  induction N with
  | zero => simp
  | succ N ih =>
    have : j + n * (N + 1) = (j + n * N) + n := by ring
    rw [this, hper, ih]

/-- Line of a row of the cycle = the row joined with its successor (heights 2, 2, 3). -/
theorem line_eq_succ_sup {H : ℕ} (hn : NoChain α (H + 1)) {c : ℕ → α} {L : α → α}
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i)) (i : ℕ) : L (c i) = c i ⊔ c (i + 1) := by
  have hcne : c (i + 1) ≠ c i := fun h => hne i (by rw [h])
  have hlt : c i < c i ⊔ c (i + 1) := by
    refine lt_of_le_of_ne le_sup_left (fun h => hcne ?_)
    exact eq_of_le_of_height_ge hn (le_sup_right.trans h.symm.le) (by rw [hk, hk])
  have h1 := height_strictMono hn hlt
  have hle : c i ⊔ c (i + 1) ≤ L (c i) := sup_le (hself i) (hedge i)
  exact (eq_of_le_of_height_ge hn hle (by rw [hL]; rw [hk] at h1; omega)).symm

/-- **Generalized cycle-atom gfp lemma (domination form).** Any row `s` whose value at the least `F s`-prefixed bound
`T` of the lines dominates every edge-atom row there (`F m_i T ≤ F s T`) has `T ≤ F s T`, so all lines lie below
`a F s`. With `m_i ≤ s` this is `cycleAtom_gfp`. -/
theorem cycleAtom_gfp_dom {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu : HU F H 2 1)
    (hstart : ∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x)
    {s : α}
    (hdom : ∀ i, F (c i ⊓ c (i + 1)) (sInf {T | (∀ i, L (c i) ≤ T) ∧ F s T ≤ T}) ≤
      F s (sInf {T | (∀ i, L (c i) ≤ T) ∧ F s T ≤ T})) :
    ∀ i, L (c i) ≤ a F s := by
  classical
  let P : Set α := {T | (∀ i, L (c i) ≤ T) ∧ F s T ≤ T}
  have hTP : ∀ E ∈ P, sInf P ≤ E := fun E hE => sInf_le hE
  have hLT : ∀ i, L (c i) ≤ sInf P := fun i => le_sInf fun E hE => hE.1 i
  have hφT : F s (sInf P) ≤ sInf P := le_sInf fun E hE => ((F s).mono (hTP E hE)).trans hE.2
  set T := sInf P with hTdef
  -- the hinge at every edge `c i → c (i+1)`, over its meet atom
  have hcap : ∀ i, c (i + 1) ≤ F s T ⊔ (c i ⊓ c (i + 1)) := by
    intro i
    set m := c i ⊓ c (i + 1) with hm
    have hmB : ∀ B, L (c i) ≤ B → m ≤ B := fun B hB => inf_le_left.trans ((hself i).trans hB)
    have hnle : ¬ L (c (i + 1)) ≤ L (c i) := fun h =>
      hne i (eq_of_le_of_height_ge hn h (by rw [hL, hL]))
    have h := hingeK_U (k := 2) hn (s := m) (L₀ := L (c i)) (L₁ := L (c (i + 1))) (b := c (i + 1))
      (by rw [hat i])
      (fun B hB hLB _ => hu m (by rw [hat i]) B (hmB B hLB) hB)
      (hcl i m inf_le_left) (hcl (i + 1) m inf_le_right) (hL i) (le_of_eq (hL (i + 1))) (hk (i + 1))
      inf_le_right (hedge i) (hself (i + 1)) hnle (hLT i) (hLT (i + 1)) ((hdom i).trans hφT)
    exact h.trans (sup_le_sup_right (hdom i) m)
  -- propagation: once an edge atom lies below `F s T`, so do all later rows
  have hprop : ∀ i, c i ⊓ c (i + 1) ≤ F s T → c (i + 1) ≤ F s T := fun i hi =>
    (hcap i).trans (sup_le le_rfl hi)
  obtain ⟨i₀, hi₀⟩ := hstart
  have hP1 : c (i₀ + 1) ⊓ c (i₀ + 2) ≤ F s T :=
    hi₀ _ (inf_le_left.trans (hcap i₀))
  have hall : ∀ d, c (i₀ + 2 + d) ≤ F s T ∧ c (i₀ + 2 + d) ⊓ c (i₀ + 2 + d + 1) ≤ F s T := by
    intro d
    induction d with
    | zero =>
      have h0 : c (i₀ + 2) ≤ F s T := hprop (i₀ + 1) hP1
      exact ⟨by simpa using h0, by simpa using inf_le_left.trans h0⟩
    | succ d ih =>
      have h1 : c (i₀ + 2 + d + 1) ≤ F s T := hprop (i₀ + 2 + d) ih.2
      have e : i₀ + 2 + (d + 1) = i₀ + 2 + d + 1 := by ring
      rw [e]
      exact ⟨h1, inf_le_left.trans h1⟩
  have hrow : ∀ j, c j ≤ F s T := by
    intro j
    rw [← per_mul' hper j (i₀ + 2)]
    have hge : i₀ + 2 ≤ j + n * (i₀ + 2) := by
      have := Nat.le_mul_of_pos_left (i₀ + 2) hn0; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
    rw [hd]; exact (hall d).1
  have hline : ∀ j, L (c j) ≤ F s T := fun j => by
    rw [line_eq_succ_sup hn hk hL hself hedge hne j]; exact sup_le (hrow j) (hrow (j + 1))
  have hG : F s T ∈ P := ⟨hline, (F s).mono hφT⟩
  have hTT : T ≤ F s T := hTP _ hG
  exact fun i => (hLT i).trans (le_a hTT)

/-- **The cycle-atom gfp lemma.** -/
theorem cycleAtom_gfp {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu : HU F H 2 1)
    (hstart : ∃ i, ∀ x, c (i + 1) ⊓ c (i + 2) ≤ x ⊔ (c i ⊓ c (i + 1)) → c (i + 1) ⊓ c (i + 2) ≤ x)
    {s : α} (hs : ∀ i, c i ⊓ c (i + 1) ≤ s) :
    ∀ i, L (c i) ≤ a F s := by
  exact cycleAtom_gfp_dom hn c L n hn0 hper hk hL hself hedge hne hat hcl hu hstart (fun i => F.mono (hs i) _)

/-- In a distributive lattice two distinct atoms are join-prime against each other. -/
theorem atom_le_of_le_sup_atom {H : ℕ} (hn : NoChain α (H + 1))
    (hdist : ∀ x y z : α, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) {p q x : α}
    (hp : height H p = 1) (hq : height H q = 1) (hpq : p ≠ q) (h : p ≤ x ⊔ q) : p ≤ x := by
  have hm : p ⊓ q = ⊥ := by
    by_contra hne
    have h0 : 0 < height H (p ⊓ q) := by
      by_contra h0
      exact hne (eq_bot_of_height_zero hn (by omega))
    have hlt : p ⊓ q < p := by
      refine lt_of_le_of_ne inf_le_left (fun e => hpq ?_)
      have hpq' : p ≤ q := e ▸ inf_le_right
      exact eq_of_le_of_height_ge hn hpq' (by rw [hp, hq])
    have := height_strictMono hn hlt
    omega
  have : p = p ⊓ x := by
    calc p = p ⊓ (x ⊔ q) := (inf_eq_left.mpr h).symm
      _ = p ⊓ x ⊔ p ⊓ q := hdist p x q
      _ = p ⊓ x := by rw [hm, sup_bot_eq]
  rw [this]; exact inf_le_right

/-- **The cycle-atom gfp lemma, distributive form.** The edge atoms are not all equal (the constant-atom case is
excluded under HU_1 by `noClosedCycleK_region`, not re-proved here). -/
theorem cycleAtom_gfp_dist {H : ℕ} (hn : NoChain α (H + 1))
    (hdist : ∀ x y z : α, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hu : HU F H 2 1)
    (hnc : ∃ i, c (i + 1) ⊓ c (i + 2) ≠ c i ⊓ c (i + 1))
    {s : α} (hs : ∀ i, c i ⊓ c (i + 1) ≤ s) :
    ∀ i, L (c i) ≤ a F s := by
  obtain ⟨i, hi⟩ := hnc
  refine cycleAtom_gfp hn c L n hn0 hper hk hL hself hedge hne hat hcl hu ⟨i, fun x hx => ?_⟩ hs
  exact atom_le_of_le_sup_atom hn hdist (hat (i + 1)) (hat i) hi hx

/-- **AtomJoinStage ⟹ no cycle in the k = 2 world.** If an upper bound `s` of the edge atoms lies in `R_2`
while `R_3` is tight, the cycle is impossible (`a F s ≥ L (c 0) ⊔ L (c 1)` lands in `R_3` with height ≥ 4). -/
theorem noCycle_of_atomJoinStage_world {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) {s : α}
    (hL : ∀ i, height H (L (c i)) = 3) (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hgfp : ∀ i, L (c i) ≤ a F s) (hs2 : s ∈ Rk F 2)
    (htight : ∀ z ∈ Rk F 3, height H z ≤ 3) : False := by
  have hmem : L (c 0) ⊔ L (c 1) ∈ Rk F 3 := mem_succ_of_a hs2 (sup_le (hgfp 0) (hgfp 1))
  have := height_lt_sup_of_ne hn (hL 0) (hL 1) (hne 0)
  have := htight _ hmem
  omega

/-- **AtomJoinFlat ⟹ ¬AH_1.** If an upper bound `s` of the edge atoms is flat (`s ∈ R_1`), `AH_1` fails. -/
theorem noCycle_of_atomJoinFlat_ah {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) {s : α}
    (hL : ∀ i, height H (L (c i)) = 3) (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hgfp : ∀ i, L (c i) ≤ a F s) (hs1 : s ∈ Rk F 1)
    (hah : ∀ x ∈ Rk F 1, height H (a F x) ≤ 3) : False := by
  have h1 := height_lt_sup_of_ne hn (hL 0) (hL 1) (hne 0)
  have hle : L (c 0) ⊔ L (c 1) ≤ a F s := sup_le (hgfp 0) (hgfp 1)
  have h2 : height H (L (c 0) ⊔ L (c 1)) ≤ height H (a F s) := by
    rcases eq_or_lt_of_le hle with e | lt
    · rw [e]
    · exact (height_strictMono hn lt).le
  have := hah s hs1
  omega

/-- **Ladder audit A1/A2.** The gfp of any row `y` is prefixed in every lower row `s ≤ y`, so the hinge top over `s`
lies below `a F y` iff the line join does: `hingeTop F s L₀ L₁ ≤ a F y ↔ L₀ ⊔ L₁ ≤ a F y`. Hence D2 (`s = ⊥`) is
ARoute(2) restated, and D2M/D2MS (`s = m ≤ y`) are the same statement. -/
theorem hingeTop_le_a_iff {s y L₀ L₁ : α} (hsy : s ≤ y) :
    hingeTop F s L₀ L₁ ≤ a F y ↔ L₀ ⊔ L₁ ≤ a F y := by
  constructor
  · intro h
    have h0 : L₀ ≤ hingeTop F s L₀ L₁ := le_sInf fun T hT => hT.1
    have h1 : L₁ ≤ hingeTop F s L₀ L₁ := le_sInf fun T hT => hT.2.1
    exact sup_le (h0.trans h) (h1.trans h)
  · intro h
    refine sInf_le ⟨le_sup_left.trans h, le_sup_right.trans h, ?_⟩
    calc F s (a F y) ≤ F y (a F y) := F.mono hsy _
      _ = a F y := row_a y

/-- **CycleGfpStage(2) ⟹ C1 (world)** (§34.3z⁴²⁰; brief run 66's lead, in the repository's abstract-cycle form). If
under `HU_1` every cycle yields two distinct height-3 points below the gfp of some row of `R_2`, there is no cycle when
`R_3` is tight. -/
theorem c1World_of_cycleGfpStage {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1)) (Cyc : Prop)
    (hCGS : HU F H 2 1 → Cyc → ∃ x y : α, height H x = 3 ∧ height H y = 3 ∧ y ≠ x ∧
      ∃ s ∈ Rk F 2, x ⊔ y ≤ a F s)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) : ¬ Cyc := fun hc => by
  obtain ⟨x, y, hx, hy, hne, s, hs, hle⟩ := hCGS (hu_of_world IH hn (by omega) hk1) hc
  have hmem : x ⊔ y ∈ Rk F 3 := mem_succ_of_a hs hle
  have := height_lt_sup_of_ne hn hx hy hne
  have := hk1 _ hmem
  omega

/-- **Edge atoms of a cycle lie in `R_1`** (§34.3z⁴²¹; no world hypothesis). The row `c (j+1)` lies on its own line and
on its predecessor's, two distinct `F ⊥`-closed lines, so it is `F ⊥`-closed (`closed_point`). Then
`F ⊥ (L (c (i+1))) ≤ c (i+1) ⊓ c (i+2)` (`line_image_le_edge`), so the edge atom `m` has `F ⊥ m ≤ m`: either
`F ⊥ m = ⊥` (flat, `flat_bot_mem_one`) or `F ⊥ m = m` and `m ≤ a F ⊥` (`mem_succ_of_a`). -/
theorem edgeAtom_mem_one {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl0 : ∀ i, ∀ A, A ≤ F ⊥ A ⊔ L (c i) → A ≤ L (c i))
    (hpre : ∀ i, F ⊥ (L (c i)) ≤ L (c i)) (i : ℕ) :
    c (i + 1) ⊓ c (i + 1 + 1) ∈ Rk F 1 := by
  have hrow : ∀ j, ∀ A, A ≤ F ⊥ A ⊔ c (j + 1) → A ≤ c (j + 1) := fun j =>
    closed_point (φ := F ⊥) hn (hk (j + 1)) (by rw [hL j]) (by rw [hL (j + 1)]) (hne j).symm (hedge j)
      (hself (j + 1)) (hcl0 j) (hcl0 (j + 1))
  have himg : F ⊥ (L (c (i + 1))) ≤ c (i + 1) ⊓ c (i + 1 + 1) :=
    line_image_le_edge (φ := F ⊥) hn (hk (i + 1)) (hk (i + 1 + 1)) (by rw [hL (i + 1)]) (hself (i + 1))
      (hedge (i + 1)) (hpre (i + 1)) (hrow i) (hrow (i + 1))
  have hm : F ⊥ (c (i + 1) ⊓ c (i + 1 + 1)) ≤ c (i + 1) ⊓ c (i + 1 + 1) :=
    ((F ⊥).mono (inf_le_left.trans (hself (i + 1)))).trans himg
  by_cases h0 : F ⊥ (c (i + 1) ⊓ c (i + 1 + 1)) = ⊥
  · exact flat_bot_mem_one h0.le
  · have hlt : (⊥ : α) < F ⊥ (c (i + 1) ⊓ c (i + 1 + 1)) := bot_lt_iff_ne_bot.2 h0
    have h1 := height_strictMono hn hlt
    rw [height_bot_eq_zero] at h1
    have he : F ⊥ (c (i + 1) ⊓ c (i + 1 + 1)) = c (i + 1) ⊓ c (i + 1 + 1) :=
      eq_of_le_of_height_ge hn hm (by rw [hat (i + 1)]; omega)
    exact mem_succ_of_a (show (⊥ : α) ∈ Rk F 0 from le_rfl) (le_a he.ge)

/-- **A row with two different edge atoms is flat** (§34.3z⁴²¹; no world hypothesis). `F ⊥ (c (i+2))` lies below the
image of both lines through `c (i+2)`, hence below both edge atoms (`line_image_le_edge`, rows `F ⊥`-closed as in
`edgeAtom_mem_one`); two distinct atoms meet in `⊥`. So in a cycle whose edge atoms are not all equal some row is in
`R_1` (SomeRowFlat); the constant-atom case is `noClosedCycleK_region`'s. -/
theorem row_mem_one_of_atoms_ne {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl0 : ∀ i, ∀ A, A ≤ F ⊥ A ⊔ L (c i) → A ≤ L (c i))
    (hpre : ∀ i, F ⊥ (L (c i)) ≤ L (c i)) (i : ℕ)
    (hdist : c (i + 1) ⊓ c (i + 1 + 1) ≠ c (i + 1 + 1) ⊓ c (i + 1 + 1 + 1)) :
    F ⊥ (c (i + 1 + 1)) = ⊥ ∧ c (i + 1 + 1) ∈ Rk F 1 := by
  have hrow : ∀ j, ∀ A, A ≤ F ⊥ A ⊔ c (j + 1) → A ≤ c (j + 1) := fun j =>
    closed_point (φ := F ⊥) hn (hk (j + 1)) (by rw [hL j]) (by rw [hL (j + 1)]) (hne j).symm (hedge j)
      (hself (j + 1)) (hcl0 j) (hcl0 (j + 1))
  have h1 : F ⊥ (L (c (i + 1))) ≤ c (i + 1) ⊓ c (i + 1 + 1) :=
    line_image_le_edge (φ := F ⊥) hn (hk (i + 1)) (hk (i + 1 + 1)) (by rw [hL (i + 1)]) (hself (i + 1))
      (hedge (i + 1)) (hpre (i + 1)) (hrow i) (hrow (i + 1))
  have h2 : F ⊥ (L (c (i + 1 + 1))) ≤ c (i + 1 + 1) ⊓ c (i + 1 + 1 + 1) :=
    line_image_le_edge (φ := F ⊥) hn (hk (i + 1 + 1)) (hk (i + 1 + 1 + 1)) (by rw [hL (i + 1 + 1)])
      (hself (i + 1 + 1)) (hedge (i + 1 + 1)) (hpre (i + 1 + 1)) (hrow (i + 1)) (hrow (i + 1 + 1))
  have hle : F ⊥ (c (i + 1 + 1)) ≤ (c (i + 1) ⊓ c (i + 1 + 1)) ⊓ (c (i + 1 + 1) ⊓ c (i + 1 + 1 + 1)) :=
    le_inf (((F ⊥).mono (hedge (i + 1))).trans h1) (((F ⊥).mono (hself (i + 1 + 1))).trans h2)
  have hbot : (c (i + 1) ⊓ c (i + 1 + 1)) ⊓ (c (i + 1 + 1) ⊓ c (i + 1 + 1 + 1)) = ⊥ := by
    by_contra h0
    have hlt : (⊥ : α) < (c (i + 1) ⊓ c (i + 1 + 1)) ⊓ (c (i + 1 + 1) ⊓ c (i + 1 + 1 + 1)) :=
      bot_lt_iff_ne_bot.2 h0
    have hh := height_strictMono hn hlt
    rw [height_bot_eq_zero] at hh
    have e1 := eq_of_le_of_height_ge hn (inf_le_left :
      (c (i + 1) ⊓ c (i + 1 + 1)) ⊓ (c (i + 1 + 1) ⊓ c (i + 1 + 1 + 1)) ≤ c (i + 1) ⊓ c (i + 1 + 1))
      (by rw [hat (i + 1)]; omega)
    have e2 := eq_of_le_of_height_ge hn (inf_le_right :
      (c (i + 1) ⊓ c (i + 1 + 1)) ⊓ (c (i + 1 + 1) ⊓ c (i + 1 + 1 + 1)) ≤ c (i + 1 + 1) ⊓ c (i + 1 + 1 + 1))
      (by rw [hat (i + 1 + 1)]; omega)
    exact hdist (e1.symm.trans e2)
  have hflat : F ⊥ (c (i + 1 + 1)) = ⊥ := le_bot_iff.1 (hbot ▸ hle)
  exact ⟨hflat, flat_bot_mem_one hflat.le⟩

/-- **SomeRowFlat (§34.3z⁴²¹).** Under HU_1 (and the line-closure hypothesis), every periodic cycle of rows has a row in
`R_1`. If no row were, all consecutive edge atoms would be equal (`row_mem_one_of_atoms_ne`), so one atom `s` lies below
every row, and HU_1 at `s` contradicts `noClosedCycleK_region`. -/
theorem someRow_mem_one {H : ℕ} (hn : NoChain α (H + 1)) (c : ℕ → α) (L : α → α) (n : ℕ) (hn0 : 0 < n)
    (hper : ∀ i, c (i + n) = c i)
    (hk : ∀ i, height H (c i) = 2) (hL : ∀ i, height H (L (c i)) = 3)
    (hself : ∀ i, c i ≤ L (c i)) (hedge : ∀ i, c (i + 1) ≤ L (c i))
    (hne : ∀ i, L (c (i + 1)) ≠ L (c i))
    (hat : ∀ i, height H (c i ⊓ c (i + 1)) = 1)
    (hcl : ∀ i, ∀ t, t ≤ c i → ∀ A, A ≤ F t A ⊔ L (c i) → A ≤ L (c i))
    (hpre : ∀ i, F ⊥ (L (c i)) ≤ L (c i))
    (hu : HU F H 2 1) : ∃ j, c j ∈ Rk F 1 := by
  by_contra hno
  push_neg at hno
  have hcl0 : ∀ i, ∀ A, A ≤ F ⊥ A ⊔ L (c i) → A ≤ L (c i) := fun i => hcl i ⊥ bot_le
  have heq : ∀ i, c (i + 1) ⊓ c (i + 1 + 1) = c (i + 1 + 1) ⊓ c (i + 1 + 1 + 1) := by
    intro i
    by_contra hd
    exact hno _ (row_mem_one_of_atoms_ne hn c L hk hL hself hedge hne hat hcl0 hpre i hd).2
  have hconst : ∀ j, c (j + 1) ⊓ c (j + 1 + 1) = c 1 ⊓ c (1 + 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [← ih]; exact (heq j).symm
  set s := c 1 ⊓ c (1 + 1) with hs
  have hsc : ∀ j, s ≤ c j := by
    intro j
    rcases j with _ | j
    · have e : c 0 = c (n - 1 + 1) := by
        rw [Nat.sub_add_cancel hn0]; have := hper 0; rw [Nat.zero_add] at this; exact this.symm
      rw [e, ← hconst (n - 1)]; exact inf_le_left
    · rw [← hconst j]; exact inf_le_left
  have hs1 : height H s = 1 := hat 1
  refine noClosedCycleK_region (F := F) (k := 2) hn (s := s) (by rw [hs1]) L (Set.range c) ⟨c 0, 0, rfl⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro p ⟨i, rfl⟩ _ _ _ _ B hB hLB _
    exact hu s (by rw [hs1]) B (((hsc i).trans (hself i)).trans hLB) hB
  · rintro _ ⟨i, rfl⟩; exact hcl i s (hsc i)
  · rintro _ ⟨i, rfl⟩; rw [hL i]
  · rintro _ ⟨i, rfl⟩; exact hk i
  · rintro _ ⟨i, rfl⟩; exact hsc i
  · rintro _ ⟨i, rfl⟩; exact hself i
  · rintro _ ⟨i, rfl⟩; exact ⟨c (i + 1), ⟨i + 1, rfl⟩, hedge i, hne i⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨c (i + n - 1), ⟨i + n - 1, rfl⟩, ?_, ?_⟩
    · have h1 := hedge (i + n - 1)
      have e : i + n - 1 + 1 = i + n := by omega
      rw [e, hper] at h1; exact h1
    · have h1 := hne (i + n - 1)
      have e : i + n - 1 + 1 = i + n := by omega
      rw [e, hper] at h1; exact h1

end Mordor.OrbitHeight
