import Mordor

/-!
# TwoAtom390: RegionJoinTop with at most two atoms and no change edge reduces to the one-atom case; run and junction covers (brief run 54)

A *junction* of a cycle of height-`k` rows is a row whose in-edge and out-edge carry different points of height `k − 1`:
it lies above both, so it is their join (`junction_eq_sup`). Two distinct junctions over the same pair are equal, and a
cyclic two-letter label sequence that changes at all changes at least twice. So a cycle whose consecutive meets all
contain `s₁` or `s₂` has all its meets above one of them, and `noClosedCycleK_region` (HingeRegion.lean) excludes it with
HT at that point only on the hinge regions.

* `junction_eq_sup`: a height-`k` point above two distinct points of height `k − 1` is their join.
* `noCycleK_twoAtom_region`: no cycle `g : ℕ → α` (period `n`, injective on `[0, n)`) of height-`k` points with
  consecutive edges `g i → g (i+1)` (`g (i+1) ≤ L (g i)`, `L (g (i+1)) ≠ L (g i)`), each edge meet above `s₁` or `s₂`,
  lines closed for `F s` at rows above `s`, and HT at `s ∈ {s₁, s₂}` only on the hinge regions of the edges among the
  cycle's points above `s`.
* `noCycleK_twoAtom_region_land`: the landing form (lines `(F c)^[idx c] ⊤`, closedness by `land_capture_row`).
* `runCover_region`: on a run `g 0 → ⋯ → g m` over one `s` with region HT on its edges, the least `F s`-prefixed bound
  `P` of the run's lines satisfies `P ≤ F s P ⊔ g 0 ⊔ L (g m)` (the run-local identity).
* `certCover_region`: for any `x`, the least `F x`-prefixed bound `P` of the lines of `S` satisfies `P ≤ F x P ⊔ x ⊔ D`
  when every row of `S` is below `D` or is the target of an edge over some `t ≤ x` with region HT (the junction
  identity: with `x` a junction of an atom triangle, `D` is the opposite run).

At `k = 2` with `s₁, s₂` trace atoms this is RegionJoinTop(2) for every successor-closed set containing a cycle with no
change edge and at most two edge atoms: the configuration does not exist under region HT (no world clause is used).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **Junction.** A height-`k` point above two distinct points of height `k − 1` is their join. -/
theorem junction_eq_sup {H k : ℕ} (hn : NoChain α (H + 1)) {s₁ s₂ c : α}
    (h₁ : height H s₁ + 1 = k) (h₂ : height H s₂ + 1 = k) (hne : s₁ ≠ s₂)
    (hc : height H c = k) (h1c : s₁ ≤ c) (h2c : s₂ ≤ c) : c = s₁ ⊔ s₂ := by
  have hlt : s₁ < s₁ ⊔ s₂ := by
    refine lt_of_le_of_ne le_sup_left (fun h => hne ?_)
    have h21 : s₂ ≤ s₁ := le_sup_right.trans h.symm.le
    exact (eq_of_le_of_height_ge hn h21 (by omega)).symm
  have hh := height_strictMono hn hlt
  exact (eq_of_le_of_height_ge hn (sup_le h1c h2c) (by omega)).symm

/-- Periodicity in multiples. -/
theorem per_mul {β : Type*} (g : ℕ → β) {n : ℕ} (hper : ∀ i, g (i + n) = g i) : ∀ m y, g (y + n * m) = g y := by
  intro m
  induction m with
  | zero => intro y; simp
  | succ m ih => intro y; rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]

theorem per_mod {β : Type*} (g : ℕ → β) {n : ℕ} (hper : ∀ i, g (i + n) = g i) (x : ℕ) : g x = g (x % n) := by
  conv_lhs => rw [← Nat.mod_add_div x n]
  exact per_mul g hper _ _

/-- **Two atoms, no change edge.** -/
theorem noCycleK_twoAtom_region {H k : ℕ} (hn : NoChain α (H + 1)) {s₁ s₂ : α}
    (hs₁ : height H s₁ + 1 = k) (hs₂ : height H s₂ + 1 = k)
    (L : α → α) (g : ℕ → α) (n : ℕ) (hn0 : 0 < n) (hper : ∀ i, g (i + n) = g i)
    (hinj : ∀ i j, i < n → j < n → g i = g j → i = j)
    (hk : ∀ i, height H (g i) = k) (hself : ∀ i, g i ≤ L (g i)) (hlow : ∀ i, height H (L (g i)) ≤ k + 1)
    (hedge : ∀ i, g (i + 1) ≤ L (g i)) (hlne : ∀ i, L (g (i + 1)) ≠ L (g i))
    (hlab : ∀ i, (s₁ ≤ g i ∧ s₁ ≤ g (i + 1)) ∨ (s₂ ≤ g i ∧ s₂ ≤ g (i + 1)))
    (hcl : ∀ s, (s = s₁ ∨ s = s₂) → ∀ i, s ≤ g i → ∀ A, A ≤ F s A ⊔ L (g i) → A ≤ L (g i))
    (hne : ∀ s, (s = s₁ ∨ s = s₂) → ∀ i j, s ≤ g i → s ≤ g j → g j ≤ L (g i) → L (g j) ≠ L (g i) →
      ∀ B, k + 1 < height H B → L (g i) ≤ B → B ≤ hingeTop F s (L (g i)) (L (g j)) → ¬ F s B ≤ s) :
    False := by
  classical
  -- the one-atom case, for either point
  have one : ∀ s, (s = s₁ ∨ s = s₂) → (∀ i, s ≤ g i) → False := by
    intro s hs hall
    have hsk : height H s + 1 = k := by rcases hs with rfl | rfl <;> assumption
    let S : Set α := {x | ∃ i, x = g i}
    refine noClosedCycleK_region (F := F) hn hsk L S ⟨g 0, 0, rfl⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro p ⟨i, rfl⟩ c ⟨j, rfl⟩ hcp hL B hB hpB hBU
      exact hne s hs i j (hall i) (hall j) hcp hL B hB hpB hBU
    · rintro c ⟨i, rfl⟩ A hA; exact hcl s hs i (hall i) A hA
    · rintro c ⟨i, rfl⟩; exact hlow i
    · rintro c ⟨i, rfl⟩; exact hk i
    · rintro c ⟨i, rfl⟩; exact hall i
    · rintro c ⟨i, rfl⟩; exact hself i
    · rintro c ⟨i, rfl⟩; exact ⟨g (i + 1), ⟨i + 1, rfl⟩, hedge i, hlne i⟩
    · rintro c ⟨i, rfl⟩
      have e : g (i + n - 1 + 1) = g i := by
        rw [show i + n - 1 + 1 = i + n by omega, hper]
      refine ⟨g (i + n - 1), ⟨i + n - 1, rfl⟩, ?_, ?_⟩
      · have := hedge (i + n - 1); rwa [e] at this
      · have := hlne (i + n - 1); rwa [e] at this
  -- label predicate and its periodicity
  let P : ℕ → Prop := fun i => s₁ ≤ g i ∧ s₁ ≤ g (i + 1)
  have hPmod : ∀ x, P x ↔ P (x % n) := by
    intro x
    have e1 : g x = g (x % n) := per_mod g hper x
    have e2 : g (x + 1) = g (x % n + 1) := by
      have : x + 1 = (x % n + 1) + n * (x / n) := by have := Nat.mod_add_div x n; omega
      rw [this, per_mul g hper]
    simp only [P, e1, e2]
  by_cases hall1 : ∀ i, P i
  · exact one s₁ (Or.inl rfl) (fun i => (hall1 i).1)
  by_cases hall2 : ∀ i, ¬ P i
  · refine one s₂ (Or.inr rfl) (fun i => ?_)
    rcases hlab i with h | h
    · exact absurd h (hall2 i)
    · exact h.1
  push_neg at hall1 hall2
  obtain ⟨b, hb⟩ := hall1
  obtain ⟨a, ha⟩ := hall2
  have hP2 : ∀ i, ¬ P i → s₂ ≤ g i ∧ s₂ ≤ g (i + 1) := fun i hi => (hlab i).resolve_left hi
  have hs12 : s₁ ≠ s₂ := by
    intro e; exact hb (by have := hP2 b hb; exact ⟨e ▸ this.1, e ▸ this.2⟩)
  -- shift a failure / a success past any index
  have shift : ∀ (Q : ℕ → Prop), (∀ x, Q x ↔ Q (x % n)) → ∀ c m, Q c → ∃ c', m < c' ∧ Q c' := by
    intro Q hQ c m hc
    refine ⟨c + n * (m + 1), ?_, ?_⟩
    · have : m + 1 ≤ n * (m + 1) := Nat.le_mul_of_pos_left _ hn0
      omega
    · rw [hQ, Nat.add_mul_mod_self_left, ← hQ]; exact hc
  -- a step from P to ¬P: index i with P i ∧ ¬ P (i+1)
  have hnPmod : ∀ x, ¬ P x ↔ ¬ P (x % n) := fun x => not_congr (hPmod x)
  have stepDown : ∃ i, P i ∧ ¬ P (i + 1) := by
    obtain ⟨c', hc', hnc⟩ := shift (fun x => ¬ P x) hnPmod b a hb
    have hex : ∃ m, a < m ∧ ¬ P m := ⟨c', hc', hnc⟩
    let m := Nat.find hex
    obtain ⟨hm1, hm2⟩ := Nat.find_spec hex
    refine ⟨m - 1, ?_, ?_⟩
    · by_cases hma : m - 1 = a
      · rw [hma]; exact ha
      · by_contra hP
        have := Nat.find_min hex (show m - 1 < m by omega)
        exact this ⟨by omega, hP⟩
    · rw [show m - 1 + 1 = m by omega]; exact hm2
  have stepUp : ∃ j, ¬ P j ∧ P (j + 1) := by
    obtain ⟨c', hc', hpc⟩ := shift P hPmod a b ha
    have hex : ∃ m, b < m ∧ P m := ⟨c', hc', hpc⟩
    let m := Nat.find hex
    obtain ⟨hm1, hm2⟩ := Nat.find_spec hex
    refine ⟨m - 1, ?_, ?_⟩
    · by_cases hmb : m - 1 = b
      · rw [hmb]; exact hb
      · intro hP
        exact Nat.find_min hex (show m - 1 < m by omega) ⟨by omega, hP⟩
    · rw [show m - 1 + 1 = m by omega]; exact hm2
  obtain ⟨i, hPi, hnPi⟩ := stepDown
  obtain ⟨j, hnPj, hPj⟩ := stepUp
  -- both junction rows are s₁ ⊔ s₂
  have ei : g (i + 1) = s₁ ⊔ s₂ := junction_eq_sup hn hs₁ hs₂ hs12 (hk _) hPi.2 (hP2 _ hnPi).1
  have ej : g (j + 1) = s₁ ⊔ s₂ := junction_eq_sup hn hs₁ hs₂ hs12 (hk _) hPj.1 (hP2 _ hnPj).2
  have hmod : (i + 1) % n = (j + 1) % n := by
    apply hinj _ _ (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0)
    rw [← per_mod g hper, ← per_mod g hper, ei, ej]
  exact hnPi ((hPmod _).2 (hmod ▸ (hPmod _).1 hPj))

/-- **Landing form**: lines `(F c)^[idx c] ⊤`; closedness for `F s` at rows above `s` is `land_capture_row`. -/
theorem noCycleK_twoAtom_region_land {H k : ℕ} (hn : NoChain α (H + 1)) {s₁ s₂ : α}
    (hs₁ : height H s₁ + 1 = k) (hs₂ : height H s₂ + 1 = k)
    (idx : α → ℕ) (g : ℕ → α) (n : ℕ) (hn0 : 0 < n) (hper : ∀ i, g (i + n) = g i)
    (hinj : ∀ i j, i < n → j < n → g i = g j → i = j)
    (hk : ∀ i, height H (g i) = k) (hself : ∀ i, g i ≤ (F (g i))^[idx (g i)] (⊤ : α))
    (hlow : ∀ i, height H ((F (g i))^[idx (g i)] (⊤ : α)) ≤ k + 1)
    (hedge : ∀ i, g (i + 1) ≤ (F (g i))^[idx (g i)] (⊤ : α))
    (hlne : ∀ i, (F (g (i + 1)))^[idx (g (i + 1))] (⊤ : α) ≠ (F (g i))^[idx (g i)] (⊤ : α))
    (hlab : ∀ i, (s₁ ≤ g i ∧ s₁ ≤ g (i + 1)) ∨ (s₂ ≤ g i ∧ s₂ ≤ g (i + 1)))
    (hne : ∀ s, (s = s₁ ∨ s = s₂) → ∀ i j, s ≤ g i → s ≤ g j →
      g j ≤ (F (g i))^[idx (g i)] (⊤ : α) →
      (F (g j))^[idx (g j)] (⊤ : α) ≠ (F (g i))^[idx (g i)] (⊤ : α) →
      ∀ B, k + 1 < height H B → (F (g i))^[idx (g i)] (⊤ : α) ≤ B →
        B ≤ hingeTop F s ((F (g i))^[idx (g i)] (⊤ : α)) ((F (g j))^[idx (g j)] (⊤ : α)) → ¬ F s B ≤ s) :
    False :=
  noCycleK_twoAtom_region (F := F) hn hs₁ hs₂ (fun c => (F c)^[idx c] (⊤ : α)) g n hn0 hper hinj hk hself hlow
    hedge hlne hlab (fun _ _ _ hsi _ hA => land_capture_row hsi le_rfl hA) hne

/-- **Run cover** (brief run 54, the run-local identity of the triangle programme). A path `g 0 → g 1 → ⋯ → g m` of
height-`k` points above one `s` of height `k − 1`, lines of height `k + 1` (`g (i+1) ≤ L (g i)`, `L (g (i+1)) ≠ L (g i)`), with HT at `s` only on
the hinge regions of its `m` edges. Let `P` be the least `F s`-prefixed bound of the run's lines `L (g 0), …, L (g m)`.
Then `P ≤ F s P ⊔ g 0 ⊔ L (g m)`: the hinge outputs cover `g 1, …, g m`, and only the head row `g 0` and the exit line
`L (g m)` stay outside. In an atom triangle the exit line is `j ⊔ (first interior row of the next run)`, so the
run-local capture (`land_capture_row`) fails by exactly one row of the next run. -/
theorem runCover_region {H k : ℕ} (hn : NoChain α (H + 1)) {s : α} (hs : height H s + 1 = k)
    (L : α → α) (g : ℕ → α) (m : ℕ)
    (hk : ∀ i ≤ m, height H (g i) = k) (hsg : ∀ i ≤ m, s ≤ g i) (hself : ∀ i ≤ m, g i ≤ L (g i))
    (hhi : ∀ i ≤ m, height H (L (g i)) = k + 1)
    (hedge : ∀ i < m, g (i + 1) ≤ L (g i)) (hlne : ∀ i < m, L (g (i + 1)) ≠ L (g i))
    (hcl : ∀ i ≤ m, ∀ A, A ≤ F s A ⊔ L (g i) → A ≤ L (g i))
    (hne : ∀ i < m, ∀ B, k + 1 < height H B → L (g i) ≤ B → B ≤ hingeTop F s (L (g i)) (L (g (i + 1))) →
      ¬ F s B ≤ s) :
    sInf {T | (∀ i ≤ m, L (g i) ≤ T) ∧ F s T ≤ T} ≤
      F s (sInf {T | (∀ i ≤ m, L (g i) ≤ T) ∧ F s T ≤ T}) ⊔ g 0 ⊔ L (g m) := by
  classical
  -- the lines along the run
  have hline : ∀ i < m, L (g i) = g i ⊔ g (i + 1) ∧ height H (L (g i)) = k + 1 := by
    intro i hi
    have hne' : g i ≠ g (i + 1) := fun h => hlne i hi (h ▸ rfl)
    have hlt : g i < g i ⊔ g (i + 1) := by
      refine lt_of_le_of_ne le_sup_left (fun h => hne' ?_)
      exact (eq_of_le_of_height_ge hn (le_sup_right.trans h.symm.le)
        (by rw [hk i hi.le, hk (i + 1) hi])).symm
    have h1 := height_strictMono hn hlt
    have hle : g i ⊔ g (i + 1) ≤ L (g i) := sup_le (hself i hi.le) (hedge i hi)
    have hlc := hhi i hi.le
    have hkc := hk i hi.le
    have e2 := eq_of_le_of_height_ge hn hle (by omega)
    exact ⟨e2.symm, hlc⟩
  let Q : Set α := {T | (∀ i ≤ m, L (g i) ≤ T) ∧ F s T ≤ T}
  have hTQ : ∀ E ∈ Q, sInf Q ≤ E := fun E hE => sInf_le hE
  have hLT : ∀ i ≤ m, L (g i) ≤ sInf Q := fun i hi => le_sInf fun E hE => hE.1 i hi
  have hφT : F s (sInf Q) ≤ sInf Q := le_sInf fun E hE => ((F s).mono (hTQ E hE)).trans hE.2
  set P := sInf Q with hPdef
  -- hinge outputs at P cover g 1, …, g m
  have hcov : ∀ i < m, g (i + 1) ≤ F s P ⊔ s := by
    intro i hi
    have hp2 := (hline i hi).2
    have hnle : ¬ L (g (i + 1)) ≤ L (g i) := fun h => hlne i hi (eq_of_le_of_height_ge hn h (by
      have := hhi (i + 1) hi; omega))
    exact hingeK_U hn hs (fun B hB hLB hBU => hne i hi B hB hLB hBU) (hcl i hi.le) (hcl (i + 1) hi) hp2
      (hhi (i + 1) hi).le (hk (i + 1) hi) (hsg (i + 1) hi) (hedge i hi) (hself (i + 1) hi) hnle (hLT i hi.le)
      (hLT (i + 1) hi) hφT
  set T' := F s P ⊔ g 0 ⊔ L (g m) with hT'
  have hs0 : s ≤ T' := (hsg 0 (Nat.zero_le _)).trans (le_sup_right.trans le_sup_left)
  have hgT : ∀ i ≤ m, g i ≤ T' := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact le_sup_right.trans le_sup_left
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact (hcov j (by omega)).trans (sup_le (le_sup_left.trans le_sup_left) hs0)
  have hLT' : ∀ i ≤ m, L (g i) ≤ T' := by
    intro i hi
    rcases lt_or_eq_of_le hi with hlt | rfl
    · rw [(hline i hlt).1]; exact sup_le (hgT i hi) (hgT (i + 1) hlt)
    · exact le_sup_right
  have hT'P : T' ≤ P := sup_le (sup_le hφT ((hself 0 (Nat.zero_le _)).trans (hLT 0 (Nat.zero_le _))))
    (hLT m le_rfl)
  exact hTQ T' ⟨hLT', ((F s).mono hT'P).trans (le_sup_left.trans le_sup_left)⟩

/-- **Certified cover at any `x`** (brief run 54, the junction identity of the triangle programme). Let `P` be the least
`F x`-prefixed bound of the lines of `S`. Every row `c ∈ S` that is the target of an edge `p → c` over some `t ≤ x` of
height `k − 1` with HT at `t` on the edge's hinge region lies below `F x P ⊔ x` (`hingeK_U` at `P`, which is
`F t`-prefixed because `t ≤ x`). Every other row is assumed below `D`. Then `P ≤ F x P ⊔ x ⊔ D`.
In an atom triangle with junction `x = t₁ ⊔ t₂` this leaves only the opposite run's rows in `D`: `land_capture_row` at
`s = x` (a row) closes the argument as soon as `D` lies below `F x P ⊔ λ_x`. -/
theorem certCover_region {H k : ℕ} (hn : NoChain α (H + 1)) (L : α → α) (S : Set α) (x D : α)
    (hk : ∀ c ∈ S, height H c = k) (hhi : ∀ c ∈ S, height H (L c) = k + 1)
    (hline : ∀ c ∈ S, ∃ e ∈ S, L c = c ⊔ e)
    (hcert : ∀ c ∈ S, c ≤ D ∨ ∃ p ∈ S, ∃ t : α, t ≤ x ∧ t ≤ p ∧ t ≤ c ∧ height H t + 1 = k ∧ c ≤ L p ∧
      L c ≠ L p ∧ c ≤ L c ∧ (∀ A, A ≤ F t A ⊔ L p → A ≤ L p) ∧ (∀ A, A ≤ F t A ⊔ L c → A ≤ L c) ∧
      ∀ B, k + 1 < height H B → L p ≤ B → B ≤ hingeTop F t (L p) (L c) → ¬ F t B ≤ t)
    (hxP : x ≤ sInf {T | (∀ c ∈ S, L c ≤ T) ∧ F x T ≤ T})
    (hDP : D ≤ sInf {T | (∀ c ∈ S, L c ≤ T) ∧ F x T ≤ T}) :
    sInf {T | (∀ c ∈ S, L c ≤ T) ∧ F x T ≤ T} ≤
      F x (sInf {T | (∀ c ∈ S, L c ≤ T) ∧ F x T ≤ T}) ⊔ x ⊔ D := by
  classical
  let Q : Set α := {T | (∀ c ∈ S, L c ≤ T) ∧ F x T ≤ T}
  have hTQ : ∀ E ∈ Q, sInf Q ≤ E := fun E hE => sInf_le hE
  have hLT : ∀ c ∈ S, L c ≤ sInf Q := fun c hc => le_sInf fun E hE => hE.1 c hc
  have hφT : F x (sInf Q) ≤ sInf Q := le_sInf fun E hE => ((F x).mono (hTQ E hE)).trans hE.2
  set P := sInf Q with hPdef
  have hcov : ∀ c ∈ S, c ≤ F x P ⊔ x ⊔ D := by
    intro c hc
    rcases hcert c hc with hD | ⟨p, hp, t, htx, htp, htc, ht, hcp, hne, hcc, hc₀, hc₁, hreg⟩
    · exact hD.trans (le_sup_right : D ≤ F x P ⊔ x ⊔ D)
    · have hFt : F t P ≤ F x P := (F.mono htx) P
      have hnle : ¬ L c ≤ L p := fun h => hne (eq_of_le_of_height_ge hn h (by rw [hhi p hp, hhi c hc]))
      have hout := hingeK_U hn ht hreg hc₀ hc₁ (hhi p hp) (hhi c hc).le (hk c hc) htc hcp hcc hnle
        (hLT p hp) (hLT c hc) (hFt.trans hφT)
      exact hout.trans (sup_le (hFt.trans (le_sup_left.trans le_sup_left))
        (htx.trans (le_sup_right.trans le_sup_left)))
  have hLT' : ∀ c ∈ S, L c ≤ F x P ⊔ x ⊔ D := by
    intro c hc
    obtain ⟨e, he, hJ⟩ := hline c hc
    rw [hJ]; exact sup_le (hcov c hc) (hcov e he)
  have hT'P : F x P ⊔ x ⊔ D ≤ P := sup_le (sup_le hφT hxP) hDP
  exact hTQ _ ⟨hLT', ((F x).mono hT'P).trans (le_sup_left.trans le_sup_left)⟩

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.junction_eq_sup
#print axioms Mordor.OrbitHeight.noCycleK_twoAtom_region
#print axioms Mordor.OrbitHeight.noCycleK_twoAtom_region_land
#print axioms Mordor.OrbitHeight.runCover_region
#print axioms Mordor.OrbitHeight.certCover_region
