import Mordor.ExitUp
import Mordor.NoTriangle

/-!
# TightPoly: no triangle of landings at level `k` (§34.3z³⁵⁴)

The level-1 `noTriangle_core` (`φ = F ⊥`, ZT) lifted to level `k`. The row `⊥` is replaced by the meet
`s = L₁ ⊓ L₂ ⊓ L₃` of the three lines, and ZT by **HT**: no row of height `≤ k − 1` has a lower cell at a column of
height `≥ k + 2` (a consequence of the tightness of `R_{k+1}` for rows of `R_{k−1}`; exact runs §354: HT at height
`≤ k − 1` suffices for the whole exit-up digraph to be acyclic on every lattice run, HT at height `≤ k − 2` does not).

* `land_capture_row`: `land_capture` with any row `s ≤ x` in place of `⊥`.
* `noTriangleK_core`: three closed (for `φ = F s`) elements of height `k + 1` pairwise sharing the points `x, y, z`
  of height `k`, none below all three, with `L₁ ⊓ L₂ ⊓ L₃ ≤ s` and no lower cell of `s` at a high column above
  `L₁`: impossible. Proof as at level 1; the atom step becomes: `φ(w) ≤ L₁`, `φ(w) ≰ s`, so `φ(w)` misses `L₂` or
  `L₃`, and `φ(w) ⊔ x = L₁` (resp. `φ(w) ⊔ y = L₁`) by heights.
* `noTriangleK`: three rows `c₁, c₂, c₃` of height `k` whose landings `L_i` (any descent points of height `k + 1`)
  satisfy `c_i, c_{i+1} ≤ L_i`, pairwise distinct: impossible under HT. In particular the exit-up digraph
  (ExitUp.lean) has no directed triangle.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- `land_capture` with a row `s ≤ x` in place of `⊥`. -/
theorem land_capture_row {x s c A : α} {i : ℕ} (hsx : s ≤ x) (hci : c ≤ (F x)^[i] (⊤ : α))
    (hA : A ≤ F s A ⊔ c) : A ≤ (F x)^[i] (⊤ : α) := by
  have hanti : ∀ j, j < i → c ≤ (F x)^[j+1] (⊤ : α) := fun j hj =>
    hci.trans (iter_antitone_of_le (F x).monotone (le_top : F x ⊤ ≤ ⊤) (by omega))
  have hQ : A ≤ F x A ⊔ c := hA.trans (sup_le_sup_right ((F.mono hsx) A) c)
  exact desc_ge_of_postfixed hanti hQ i le_rfl

/-- **NoTriangle at level `k` (core).** -/
theorem noTriangleK_core {H k : ℕ} (hn : NoChain α (H + 1)) {s L₁ L₂ L₃ x y z : α}
    (hne : ∀ B, k + 1 < height H B → L₁ ≤ B → ¬ F s B ≤ s)
    (hs : ∀ v, v ≤ L₁ → v ≤ L₂ → v ≤ L₃ → v ≤ s)
    (hc₁ : ∀ A, A ≤ F s A ⊔ L₁ → A ≤ L₁) (hc₂ : ∀ A, A ≤ F s A ⊔ L₂ → A ≤ L₂)
    (hc₃ : ∀ A, A ≤ F s A ⊔ L₃ → A ≤ L₃)
    (h₁ : height H L₁ = k + 1) (h₂ : height H L₂ = k + 1) (h₃ : height H L₃ = k + 1)
    (hx : height H x = k) (hy : height H y = k) (hz : height H z = k)
    (hx₁ : x ≤ L₁) (hy₁ : y ≤ L₁) (hx₂ : x ≤ L₂) (hz₂ : z ≤ L₂) (hy₃ : y ≤ L₃) (hz₃ : z ≤ L₃)
    (hx₃ : ¬ x ≤ L₃) (hy₂ : ¬ y ≤ L₂) (hz₁ : ¬ z ≤ L₁) : False := by
  classical
  have hxz : x ≠ z := fun e => hz₁ (e ▸ hx₁)
  have hyz : y ≠ z := fun e => hy₂ (e ▸ hz₂)
  have e₂ : L₂ = x ⊔ z := line_eq_sup hn hx hz hxz hx₂ hz₂ h₂
  have e₃ : L₃ = y ⊔ z := line_eq_sup hn hy hz hyz hy₃ hz₃ h₃
  let S : Set α := {T | L₁ ≤ T ∧ L₂ ≤ T ∧ L₃ ≤ T ∧ F s T ≤ T}
  have hTS : ∀ E ∈ S, sInf S ≤ E := fun E hE => sInf_le hE
  have hL₁T : L₁ ≤ sInf S := le_sInf fun E hE => hE.1
  have hL₂T : L₂ ≤ sInf S := le_sInf fun E hE => hE.2.1
  have hL₃T : L₃ ≤ sInf S := le_sInf fun E hE => hE.2.2.1
  have hφT : F s (sInf S) ≤ sInf S := le_sInf fun E hE => ((F s).mono (hTS E hE)).trans hE.2.2.2
  set T := sInf S with hTdef
  have step1 : ∀ L, L ≤ T → (∀ A, A ≤ F s A ⊔ L → A ≤ L) → L₁ ≤ F s T ⊔ L → L₂ ≤ F s T ⊔ L →
      L₃ ≤ F s T ⊔ L → T ≤ L := by
    intro L hLT hc h1 h2 h3
    have hle : F s T ⊔ L ≤ T := sup_le hφT hLT
    have hE : F s T ⊔ L ∈ S := ⟨h1, h2, h3, ((F s).mono hle).trans le_sup_left⟩
    exact hc T (hTS _ hE)
  have hL₁lt : L₁ < T := lt_of_le_of_ne hL₁T (fun e => hz₁ (hz₂.trans (e ▸ hL₂T)))
  have hTh : k + 1 < height H T := by have := height_strictMono hn hL₁lt; omega
  have hex : ∃ n, ∃ w, L₁ ≤ w ∧ w ≤ T ∧ F s w ⊔ L₁ ≤ w ∧ k + 1 < height H w ∧ height H w = n :=
    ⟨_, T, hL₁T, le_rfl, sup_le hφT hL₁T, hTh, rfl⟩
  obtain ⟨w, hw1, hwT, hwp, hwh, hwn⟩ := Nat.find_spec hex
  have hvlow : height H (F s w ⊔ L₁) ≤ k + 1 := by
    by_contra hvh
    push_neg at hvh
    by_cases heq : F s w ⊔ L₁ = w
    · have := hc₁ w (le_of_eq heq.symm)
      have := (height_strictMono hn).monotone this; omega
    · have hlt := height_strictMono hn (lt_of_le_of_ne hwp heq)
      have hvp : F s (F s w ⊔ L₁) ⊔ L₁ ≤ F s w ⊔ L₁ :=
        sup_le (((F s).mono hwp).trans le_sup_left) le_sup_right
      have := Nat.find_min' hex ⟨F s w ⊔ L₁, le_sup_right, hwp.trans hwT, hvp, hvh, rfl⟩
      omega
  have hvL : L₁ = F s w ⊔ L₁ := eq_of_le_of_height_ge hn le_sup_right (by rw [h₁]; exact hvlow)
  have hφw : F s w ≤ L₁ := hvL ▸ le_sup_left
  have hφws : ¬ F s w ≤ s := hne w hwh hw1
  have hφwT : F s w ≤ F s T := (F s).mono hwT
  -- a point `p ≤ L₁ ⊓ L_j` with `F s w ⊔ p = L₁` when `F s w ≰ L_j`
  have hjoin : ∀ p, height H p = k → p ≤ L₁ → ∀ L, p ≤ L → ¬ F s w ≤ L → L₁ ≤ F s T ⊔ L := by
    intro p hp hpL₁ L hpL hwL
    have hlt : p < F s w ⊔ p := lt_of_le_of_ne le_sup_right (fun e => hwL ((e ▸ le_sup_left).trans hpL))
    have h1 := height_strictMono hn hlt
    have e : F s w ⊔ p = L₁ := eq_of_le_of_height_ge hn (sup_le hφw hpL₁) (by omega)
    exact e ▸ sup_le (hφwT.trans le_sup_left) (hpL.trans le_sup_right)
  by_cases hw2 : F s w ≤ L₂
  · by_cases hw3 : F s w ≤ L₃
    · exact hφws (hs _ hφw hw2 hw3)
    · have h1 : L₁ ≤ F s T ⊔ L₃ := hjoin y hy hy₁ L₃ hy₃ hw3
      have h2 : L₂ ≤ F s T ⊔ L₃ := e₂ ▸ sup_le (hx₁.trans h1) (hz₃.trans le_sup_right)
      have := step1 L₃ hL₃T hc₃ h1 h2 le_sup_right
      exact hx₃ (hx₁.trans (hL₁T.trans this))
  · have h1 : L₁ ≤ F s T ⊔ L₂ := hjoin x hx hx₁ L₂ hx₂ hw2
    have h3 : L₃ ≤ F s T ⊔ L₂ := e₃ ▸ sup_le (hy₁.trans h1) (hz₂.trans le_sup_right)
    have := step1 L₂ hL₂T hc₂ h1 le_sup_right h3
    exact hy₂ (hy₁.trans (hL₁T.trans this))

/-- Two distinct elements of height `k + 1` above a point `p` of height `k` meet in `p`. -/
theorem meet_lines {H k : ℕ} (hn : NoChain α (H + 1)) {p L L' : α} (hp : height H p = k)
    (hL : height H L = k + 1) (hL' : height H L' = k + 1) (hLL : L ≠ L') (hpL : p ≤ L) (hpL' : p ≤ L') :
    L ⊓ L' = p := by
  have hle : p ≤ L ⊓ L' := le_inf hpL hpL'
  have hlt : L ⊓ L' < L := lt_of_le_of_ne inf_le_left (fun e => hLL
    (eq_of_le_of_height_ge hn (e ▸ inf_le_right : L ≤ L') (by omega)))
  have h1 := height_strictMono hn hlt
  exact (eq_of_le_of_height_ge hn hle (by omega)).symm

/-- **NoTriangle at level `k`** for three distinct rows of height `k` and their landings: no row of height `≤ k − 1`
with a lower cell at a high column (HT, needed only below `c₁`) rules out `c₁, c₂ ≤ L₁`, `c₂, c₃ ≤ L₂`, `c₃, c₁ ≤ L₃` with pairwise distinct
`L_i` of height `k + 1`, `L_i` a descent point of row `c_i`. -/
theorem noTriangleK {H k : ℕ} (hn : NoChain α (H + 1))
    {c₁ c₂ c₃ : α} {i₁ i₂ i₃ : ℕ}
    (hHT : ∀ r, r ≤ c₁ → height H r < k → ∀ B, k + 1 < height H B → ¬ F r B ≤ r)
    (hc₁ : height H c₁ = k) (hc₂ : height H c₂ = k) (hc₃ : height H c₃ = k)
    (n12 : c₁ ≠ c₂) (n23 : c₂ ≠ c₃)
    (h₁ : height H ((F c₁)^[i₁] (⊤ : α)) = k + 1) (h₂ : height H ((F c₂)^[i₂] (⊤ : α)) = k + 1)
    (h₃ : height H ((F c₃)^[i₃] (⊤ : α)) = k + 1)
    (h11 : c₁ ≤ (F c₁)^[i₁] (⊤ : α)) (h21 : c₂ ≤ (F c₁)^[i₁] (⊤ : α))
    (h22 : c₂ ≤ (F c₂)^[i₂] (⊤ : α)) (h32 : c₃ ≤ (F c₂)^[i₂] (⊤ : α))
    (h33 : c₃ ≤ (F c₃)^[i₃] (⊤ : α)) (h13 : c₁ ≤ (F c₃)^[i₃] (⊤ : α))
    (d12 : (F c₁)^[i₁] (⊤ : α) ≠ (F c₂)^[i₂] (⊤ : α)) (d23 : (F c₂)^[i₂] (⊤ : α) ≠ (F c₃)^[i₃] (⊤ : α))
    (d13 : (F c₁)^[i₁] (⊤ : α) ≠ (F c₃)^[i₃] (⊤ : α)) : False := by
  set L₁ := (F c₁)^[i₁] (⊤ : α)
  set L₂ := (F c₂)^[i₂] (⊤ : α)
  set L₃ := (F c₃)^[i₃] (⊤ : α)
  have m12 : L₁ ⊓ L₂ = c₂ := meet_lines hn hc₂ h₁ h₂ d12 h21 h22
  have m13 : L₁ ⊓ L₃ = c₁ := meet_lines hn hc₁ h₁ h₃ d13 h11 h13
  set s := L₁ ⊓ L₂ ⊓ L₃ with hsdef
  have hs1 : s ≤ c₁ := by rw [← m13]; exact le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have hs2 : s ≤ c₂ := by rw [← m12]; exact inf_le_left
  have hs3 : s ≤ c₃ := by
    have m23 : L₂ ⊓ L₃ = c₃ := meet_lines hn hc₃ h₂ h₃ d23 h32 h33
    rw [← m23]; exact le_inf (inf_le_left.trans inf_le_right) inf_le_right
  have hsk : height H s < k := by
    by_contra hh
    push_neg at hh
    have e1 : s = c₁ := eq_of_le_of_height_ge hn hs1 (by omega)
    have e2 : s = c₂ := eq_of_le_of_height_ge hn hs2 (by omega)
    exact n12 (e1.symm.trans e2)
  have hx₃ : ¬ c₂ ≤ L₃ := fun h => n12 (eq_of_le_of_height_ge hn (m13 ▸ le_inf h21 h) (by omega)).symm
  have hy₂ : ¬ c₁ ≤ L₂ := fun h => n12 (eq_of_le_of_height_ge hn (m12 ▸ le_inf h11 h) (by omega))
  have hz₁ : ¬ c₃ ≤ L₁ := fun h => n23 (eq_of_le_of_height_ge hn (m12 ▸ le_inf h h32) (by omega)).symm
  exact noTriangleK_core hn (s := s) (fun B hB _ => hHT s hs1 hsk B hB)
    (fun v v1 v2 v3 => le_inf (le_inf v1 v2) v3)
    (fun A hA => land_capture_row hs1 le_rfl hA) (fun A hA => land_capture_row hs2 le_rfl hA)
    (fun A hA => land_capture_row hs3 le_rfl hA) h₁ h₂ h₃ hc₂ hc₁ hc₃ h21 h11 h22 h32 h13 h33 hx₃ hy₂ hz₁

/-- **NoTriangle in the level-`k` world.** Three distinct rows of `R_k` of height `k` with pairwise distinct landing
points of height `k + 1` (`L_i` a descent point of row `c_i`, `c_i, c_{i+1} ≤ L_i`) are impossible when `R_{k+1}` is
tight. HT at the meet row comes from `tbK` (the meet lies in `R_k`, a down-set). -/
theorem noTriangleK_world {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {c₁ c₂ c₃ : α} {i₁ i₂ i₃ : ℕ} (hR : c₁ ∈ Rk F k)
    (hc₁ : height H c₁ = k) (hc₂ : height H c₂ = k) (hc₃ : height H c₃ = k)
    (n12 : c₁ ≠ c₂) (n23 : c₂ ≠ c₃)
    (h₁ : height H ((F c₁)^[i₁] (⊤ : α)) = k + 1) (h₂ : height H ((F c₂)^[i₂] (⊤ : α)) = k + 1)
    (h₃ : height H ((F c₃)^[i₃] (⊤ : α)) = k + 1)
    (h11 : c₁ ≤ (F c₁)^[i₁] (⊤ : α)) (h21 : c₂ ≤ (F c₁)^[i₁] (⊤ : α))
    (h22 : c₂ ≤ (F c₂)^[i₂] (⊤ : α)) (h32 : c₃ ≤ (F c₂)^[i₂] (⊤ : α))
    (h33 : c₃ ≤ (F c₃)^[i₃] (⊤ : α)) (h13 : c₁ ≤ (F c₃)^[i₃] (⊤ : α))
    (d12 : (F c₁)^[i₁] (⊤ : α) ≠ (F c₂)^[i₂] (⊤ : α)) (d23 : (F c₂)^[i₂] (⊤ : α) ≠ (F c₃)^[i₃] (⊤ : α))
    (d13 : (F c₁)^[i₁] (⊤ : α) ≠ (F c₃)^[i₃] (⊤ : α)) : False :=
  noTriangleK hn (fun r hr _ B hB => tbK hk1 (Rk_down k hr hR) hB) hc₁ hc₂ hc₃ n12 n23 h₁ h₂ h₃
    h11 h21 h22 h32 h33 h13 d12 d23 d13

end Mordor.OrbitHeight
