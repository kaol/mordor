import Mordor.TightPoly
import Mordor.WalkHinge

/-!
# TightCycle: no cycle of landings at level `k` over a common lower cover (§34.3z³⁵⁵)

The level-1 `hinge` / `noClosedCycle` (`φ = F ⊥`, ZT, atoms) relativised to the interval above a row `s` of height
`k − 1`: points of height `k` above `s` play the atoms, `φ = F s` and HT at `s` (`F(s, B) ≰ s` for high `B`) plays ZT.
The atom step becomes: for the minimal high `w`, `φ(w) ⊔ s` lies strictly above `s`, hence has height `≥ k`.

* `hingeK`: two distinct closed elements `L₀` (height `k + 1`) and `L₁` (height `≤ k + 1`, `L₁ ≰ L₀`) sharing a
  point `b` of height `k` above `s`: `b ≤ φ(T) ⊔ s` for every prefixed `T ≥ L₀ ⊔ L₁`.
* `noClosedCycleK`: a nonempty set of points of height `k`, all above one `s` of height `k − 1`, each below its own
  closed element of height `≤ k + 1`, each with a successor and a predecessor (on distinct elements): impossible
  under HT at `s`.
* `noCycleK_cover`: the same for rows of height `k` and their descent points (closedness by `land_capture_row`).
  Exact runs (§355) found a directed 5-cycle with no triangle when HT fails only at the common lower cover; this
  theorem rules out every such cycle once HT holds there. Cycles whose points have no common lower cover remain open.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **General hinge** (any row `s` below the shared point `b`, no height condition on `s`): some `ψ` strictly
above `s` and below `b` lies below `F s T ⊔ s`. With `h s = k − 1` this forces `ψ = b` (`hingeK`). -/
theorem hingeK_gen {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ L₁ b : α}
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → ¬ F s B ≤ s)
    (hc₀ : ∀ A, A ≤ F s A ⊔ L₀ → A ≤ L₀) (hc₁ : ∀ A, A ≤ F s A ⊔ L₁ → A ≤ L₁)
    (h₀ : height H L₀ = k + 1) (h₁ : height H L₁ ≤ k + 1) (hb : height H b = k) (hsb : s ≤ b)
    (hb₀ : b ≤ L₀) (hb₁ : b ≤ L₁) (h10 : ¬ L₁ ≤ L₀)
    {T : α} (hT₀ : L₀ ≤ T) (hT₁ : L₁ ≤ T) (hTp : F s T ≤ T) : ∃ ψ, s < ψ ∧ ψ ≤ b ∧ ψ ≤ F s T ⊔ s := by
  classical
  have h01 : ¬ L₀ ≤ L₁ := fun h => h10 (le_of_eq (eq_of_le_of_height_ge hn h (by omega)).symm)
  let S : Set α := {T | L₀ ≤ T ∧ L₁ ≤ T ∧ F s T ≤ T}
  have hTS : ∀ E ∈ S, sInf S ≤ E := fun E hE => sInf_le hE
  have hL₀U : L₀ ≤ sInf S := le_sInf fun E hE => hE.1
  have hL₁U : L₁ ≤ sInf S := le_sInf fun E hE => hE.2.1
  have hφU : F s (sInf S) ≤ sInf S := le_sInf fun E hE => ((F s).mono (hTS E hE)).trans hE.2.2
  set U := sInf S with hUdef
  have hUT : U ≤ T := hTS T ⟨hT₀, hT₁, hTp⟩
  have step1 : L₀ ≤ F s U ⊔ L₁ → False := by
    intro h
    have hle : F s U ⊔ L₁ ≤ U := sup_le hφU hL₁U
    have hE : F s U ⊔ L₁ ∈ S := ⟨h, le_sup_right, ((F s).mono hle).trans le_sup_left⟩
    exact h01 (hL₀U.trans (hc₁ U (hTS _ hE)))
  have hL₀lt : L₀ < U := lt_of_le_of_ne hL₀U (fun e => h10 (e ▸ hL₁U))
  have hUh : k + 1 < height H U := by have := height_strictMono hn hL₀lt; omega
  have hex : ∃ n, ∃ w, L₀ ≤ w ∧ w ≤ U ∧ F s w ⊔ L₀ ≤ w ∧ k + 1 < height H w ∧ height H w = n :=
    ⟨_, U, hL₀U, le_rfl, sup_le hφU hL₀U, hUh, rfl⟩
  obtain ⟨w, hw1, hwU, hwp, hwh, hwn⟩ := Nat.find_spec hex
  have hvlow : height H (F s w ⊔ L₀) ≤ k + 1 := by
    by_contra hvh
    push_neg at hvh
    by_cases heq : F s w ⊔ L₀ = w
    · have := hc₀ w (le_of_eq heq.symm)
      have := (height_strictMono hn).monotone this; omega
    · have hlt := height_strictMono hn (lt_of_le_of_ne hwp heq)
      have hvp : F s (F s w ⊔ L₀) ⊔ L₀ ≤ F s w ⊔ L₀ :=
        sup_le (((F s).mono hwp).trans le_sup_left) le_sup_right
      have := Nat.find_min' hex ⟨F s w ⊔ L₀, le_sup_right, hwp.trans hwU, hvp, hvh, rfl⟩
      omega
  have hvL : L₀ = F s w ⊔ L₀ := eq_of_le_of_height_ge hn le_sup_right (by rw [h₀]; exact hvlow)
  have hφw : F s w ≤ L₀ := hvL ▸ le_sup_left
  have hφws : ¬ F s w ≤ s := hne w hwh hw1
  have hφwU : F s w ≤ F s U := (F s).mono hwU
  -- `ψ = φ(w) ⊔ s`: strictly above `s`, below `L₀`
  set ψ := F s w ⊔ s with hψ
  have hsψ : s < ψ := lt_of_le_of_ne le_sup_right (fun e => hφws (le_sup_left.trans e.symm.le))
  have hψL : ψ ≤ L₀ := sup_le hφw (hsb.trans hb₀)
  have hψU : ψ ≤ F s U ⊔ s := sup_le_sup_right hφwU s
  have hsL₁ : s ≤ L₁ := hsb.trans hb₁
  have hψb : ψ ≤ b := by
    by_contra hnb
    have hblt : b < ψ ⊔ b := lt_of_le_of_ne le_sup_right (fun e => hnb (e ▸ le_sup_left))
    have hle : ψ ⊔ b ≤ L₀ := sup_le hψL hb₀
    have e : ψ ⊔ b = L₀ := eq_of_le_of_height_ge hn hle (by have := height_strictMono hn hblt; omega)
    exact step1 (e ▸ sup_le (hψU.trans (sup_le le_sup_left (hsL₁.trans le_sup_right))) (hb₁.trans le_sup_right))
  exact ⟨ψ, hsψ, hψb, hψU.trans (sup_le_sup_right ((F s).mono hUT) s)⟩

/-- **Hinge at level `k`.** -/
theorem hingeK {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ L₁ b : α} (hs : height H s + 1 = k)
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → ¬ F s B ≤ s)
    (hc₀ : ∀ A, A ≤ F s A ⊔ L₀ → A ≤ L₀) (hc₁ : ∀ A, A ≤ F s A ⊔ L₁ → A ≤ L₁)
    (h₀ : height H L₀ = k + 1) (h₁ : height H L₁ ≤ k + 1) (hb : height H b = k) (hsb : s ≤ b)
    (hb₀ : b ≤ L₀) (hb₁ : b ≤ L₁) (h10 : ¬ L₁ ≤ L₀)
    {T : α} (hT₀ : L₀ ≤ T) (hT₁ : L₁ ≤ T) (hTp : F s T ≤ T) : b ≤ F s T ⊔ s := by
  obtain ⟨ψ, hsψ, hψb, hψT⟩ := hingeK_gen hn hne hc₀ hc₁ h₀ h₁ hb hsb hb₀ hb₁ h10 hT₀ hT₁ hTp
  have := height_strictMono hn hsψ
  have e : ψ = b := eq_of_le_of_height_ge hn hψb (by omega)
  exact e ▸ hψT

/-- **No closed cycle at level `k`** (points above a common `s` of height `k − 1`). -/
theorem noClosedCycleK {H k : ℕ} (hn : NoChain α (H + 1)) {s : α} (hs : height H s + 1 = k)
    (hne : ∀ B, k + 1 < height H B → ¬ F s B ≤ s)
    (L : α → α) (S : Set α) (hSne : S.Nonempty)
    (hcl : ∀ c ∈ S, ∀ A, A ≤ F s A ⊔ L c → A ≤ L c) (hlow : ∀ c ∈ S, height H (L c) ≤ k + 1)
    (hk : ∀ c ∈ S, height H c = k) (hsc : ∀ c ∈ S, s ≤ c) (hself : ∀ c ∈ S, c ≤ L c)
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ L c ∧ L e ≠ L c)
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ L p ∧ L c ≠ L p) : False := by
  classical
  have hline : ∀ c ∈ S, ∃ e ∈ S, e ≤ L c ∧ L e ≠ L c ∧ L c = c ⊔ e ∧ height H (L c) = k + 1 := by
    intro c hc
    obtain ⟨e, he, heL, hne'⟩ := hsucc c hc
    have hec : c ≠ e := fun h => hne' (h ▸ rfl)
    have hlt : c < c ⊔ e := by
      refine lt_of_le_of_ne le_sup_left (fun h => hec ?_)
      exact (eq_of_le_of_height_ge hn (le_sup_right.trans h.symm.le) (by rw [hk c hc, hk e he])).symm
    have h1 := height_strictMono hn hlt
    have hle : c ⊔ e ≤ L c := sup_le (hself c hc) heL
    have hlc := hlow c hc
    have hkc := hk c hc
    have e2 := eq_of_le_of_height_ge hn hle (by omega)
    have h2 : height H (L c) = k + 1 := by rw [← e2]; have := (height_strictMono hn).monotone hle; omega
    exact ⟨e, he, heL, hne', e2.symm, h2⟩
  let P : Set α := {T | (∀ c ∈ S, L c ≤ T) ∧ F s T ≤ T}
  have hTP : ∀ E ∈ P, sInf P ≤ E := fun E hE => sInf_le hE
  have hLT : ∀ c ∈ S, L c ≤ sInf P := fun c hc => le_sInf fun E hE => hE.1 c hc
  have hφT : F s (sInf P) ≤ sInf P := le_sInf fun E hE => ((F s).mono (hTP E hE)).trans hE.2
  set T := sInf P with hTdef
  have hcφ : ∀ c ∈ S, c ≤ F s T ⊔ s := by
    intro c hc
    obtain ⟨p, hp, hcp, hcpne⟩ := hpred c hc
    obtain ⟨-, -, -, -, -, hp2⟩ := hline p hp
    obtain ⟨-, -, -, -, -, hc2⟩ := hline c hc
    have hnle : ¬ L c ≤ L p := fun h => hcpne (eq_of_le_of_height_ge hn h (by omega))
    exact hingeK hn hs (fun B hB _ => hne B hB) (hcl p hp) (hcl c hc) hp2 (hlow c hc) (hk c hc) (hsc c hc)
      hcp (hself c hc) hnle (hLT p hp) (hLT c hc) hφT
  have hLφ : ∀ c ∈ S, L c ≤ F s T ⊔ s := by
    intro c hc
    obtain ⟨e, he, -, -, hJ, -⟩ := hline c hc
    rw [hJ]; exact sup_le (hcφ c hc) (hcφ e he)
  obtain ⟨c₀, hc₀⟩ := hSne
  have hsT : s ≤ T := (hsc c₀ hc₀).trans ((hself c₀ hc₀).trans (hLT c₀ hc₀))
  have hφP : F s T ⊔ s ∈ P := ⟨hLφ, ((F s).mono (sup_le hφT hsT)).trans le_sup_left⟩
  have hTφ : T ≤ F s T ⊔ s := hTP _ hφP
  obtain ⟨e, he, -, hne', -, hc2⟩ := hline c₀ hc₀
  have hsL : s ≤ L c₀ := (hsc c₀ hc₀).trans (hself c₀ hc₀)
  have hTc : T ≤ L c₀ := hcl c₀ hc₀ T (hTφ.trans (sup_le le_sup_left (hsL.trans le_sup_right)))
  have heT : L e ≤ L c₀ := (hLT e he).trans hTc
  obtain ⟨-, -, -, -, -, he2⟩ := hline e he
  exact hne' (eq_of_le_of_height_ge hn heT (by omega))

/-- **No cycle of landings over a common lower cover** (rows of height `k`, descent points `L c` of row `c`). -/
theorem noCycleK_cover {H k : ℕ} (hn : NoChain α (H + 1)) {s : α} (hs : height H s + 1 = k)
    (hne : ∀ B, k + 1 < height H B → ¬ F s B ≤ s)
    (idx : α → ℕ) (S : Set α) (hSne : S.Nonempty)
    (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1)
    (hk : ∀ c ∈ S, height H c = k) (hsc : ∀ c ∈ S, s ≤ c) (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α)) :
    False :=
  noClosedCycleK hn hs hne (fun c => (F c)^[idx c] (⊤ : α)) S hSne
    (fun c hc _ hA => land_capture_row (hsc c hc) le_rfl hA) hlow hk hsc hself hsucc hpred

/-- **In the residue world** (`R_{k+1}` of height `≤ k + 1`): no cycle of landings of rows of `R_k` that all
cover one element `s`; HT at `s` is `tbK`. -/
theorem noCycleK_world {H k : ℕ} (hn : NoChain α (H + 1)) (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1)
    {s : α} (hs : height H s + 1 = k) (idx : α → ℕ) (S : Set α) (hSR : S ⊆ Rk F k) (hSne : S.Nonempty)
    (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1)
    (hk : ∀ c ∈ S, height H c = k) (hsc : ∀ c ∈ S, s ≤ c) (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α)) :
    False := by
  obtain ⟨c₀, hc₀⟩ := hSne
  exact noCycleK_cover hn hs (fun B hB => tbK hk1 (Rk_down k (hsc c₀ hc₀) (hSR hc₀)) hB) idx S ⟨c₀, hc₀⟩
    hlow hk hsc hself hsucc hpred

end Mordor.OrbitHeight
