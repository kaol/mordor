import Mordor.TightCycle
import Mordor.TraceClose

/-!
# HingeRegion: the hinge reads HT only on its region `[L₀, U]` (brief run 53, §34.3z³⁸⁸)

`U = sInf {T | L₀ ≤ T ∧ L₁ ≤ T ∧ F s T ≤ T}` is the least `F s`-prefixed bound of the two lines of an edge. The proof of
`hingeK_gen` (TightCycle.lean) applies HT at `s` only at one column `w` with `L₀ ≤ w ≤ U`. So:

* `hingeK_gen_U`, `hingeK_U`: `hingeK_gen` / `hingeK` with HT at `s` assumed only on the hinge region
  `{B | L₀ ≤ B ≤ U, h B ≥ k + 2}`.
* `noClosedCycleK_region`: the one-atom case of JTMU(2) (and of every k): a nonempty set of height-`k` points above one
  `s` of height `k − 1`, each with a successor and a predecessor, lines closed for `F s`, with HT at `s` only on the
  hinge regions `[L p, U(p, c)]` of the edges `p → c` of the set: impossible. No acyclicity clause is used, matching
  the exact finding that JTMn (TraceHingeJoinTop without "no cycle above an atom") holds.
* `noCycleK_cover_region`: the same for rows and their landings (closedness by `land_capture_row`).
* `hubHinge_region`: HT at `⊥` on the hinge region gives the hub hinge output `e ⊓ F ⊥ T ≠ ⊥` at every `F ⊥`-prefixed
  bound `T` of the lines (so HU_0 gives HB, Programme C).
* `edge_le_hubImage_region`, `fullU_of_certified_region` (worker, §34.3z³⁸⁸): `edge_le_hubImage` and
  `fullU_of_certified` with the certification's HT at `t` assumed only on the hinge region `[L p, hingeTop t (L p) (L c)]`.
* `jointPrefixTop_of_joinTop`, `hubPrefixTop_of_jointPrefixTop`: JointPrefixTop (every upper bound `T` of the lines with
  `F t T ≤ T` for every trace atom `t` is `⊤`) sits between JoinTop and HubPrefixTop, the input of `fullU_of_certified`.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- The hinge region's top: the least `F s`-prefixed upper bound of `L₀` and `L₁`. -/
noncomputable def hingeTop (F : α →o α →o α) (s L₀ L₁ : α) : α :=
  sInf {T | L₀ ≤ T ∧ L₁ ≤ T ∧ F s T ≤ T}

/-- **General hinge, HT only on the hinge region.** -/
theorem hingeK_gen_U {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ L₁ b : α}
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → B ≤ hingeTop F s L₀ L₁ → ¬ F s B ≤ s)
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
  have hUtop : U = hingeTop F s L₀ L₁ := rfl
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
  -- the only use of HT: at the column `w`, which lies in the hinge region `[L₀, U]`
  have hφws : ¬ F s w ≤ s := hne w hwh hw1 (hUtop ▸ hwU)
  have hφwU : F s w ≤ F s U := (F s).mono hwU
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

/-- **Hinge at level `k`, HT only on the hinge region.** -/
theorem hingeK_U {H k : ℕ} (hn : NoChain α (H + 1)) {s L₀ L₁ b : α} (hs : height H s + 1 = k)
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → B ≤ hingeTop F s L₀ L₁ → ¬ F s B ≤ s)
    (hc₀ : ∀ A, A ≤ F s A ⊔ L₀ → A ≤ L₀) (hc₁ : ∀ A, A ≤ F s A ⊔ L₁ → A ≤ L₁)
    (h₀ : height H L₀ = k + 1) (h₁ : height H L₁ ≤ k + 1) (hb : height H b = k) (hsb : s ≤ b)
    (hb₀ : b ≤ L₀) (hb₁ : b ≤ L₁) (h10 : ¬ L₁ ≤ L₀)
    {T : α} (hT₀ : L₀ ≤ T) (hT₁ : L₁ ≤ T) (hTp : F s T ≤ T) : b ≤ F s T ⊔ s := by
  obtain ⟨ψ, hsψ, hψb, hψT⟩ := hingeK_gen_U hn hne hc₀ hc₁ h₀ h₁ hb hsb hb₀ hb₁ h10 hT₀ hT₁ hTp
  have := height_strictMono hn hsψ
  have e : ψ = b := eq_of_le_of_height_ge hn hψb (by omega)
  exact e ▸ hψT

/-- **No closed cycle over one `s` with HT only on the hinge regions** (the one-atom case of JTMU; no acyclicity
clause). HT at `s` is assumed only at high columns `B` with `L p ≤ B ≤ hingeTop F s (L p) (L c)` for the edges
`p → c` of the set (`c ≤ L p`, `L c ≠ L p`). -/
theorem noClosedCycleK_region {H k : ℕ} (hn : NoChain α (H + 1)) {s : α} (hs : height H s + 1 = k)
    (L : α → α) (S : Set α) (hSne : S.Nonempty)
    (hne : ∀ p ∈ S, ∀ c ∈ S, c ≤ L p → L c ≠ L p →
      ∀ B, k + 1 < height H B → L p ≤ B → B ≤ hingeTop F s (L p) (L c) → ¬ F s B ≤ s)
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
    exact hingeK_U hn hs (fun B hB hLB hBU => hne p hp c hc hcp hcpne B hB hLB hBU) (hcl p hp) (hcl c hc) hp2
      (hlow c hc) (hk c hc) (hsc c hc) hcp (hself c hc) hnle (hLT p hp) (hLT c hc) hφT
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

/-- **Landing form**: rows of height `k` above one `s` of height `k − 1`, landings `(F c)^[idx c] ⊤`, HT at `s` only on
the hinge regions of the edges of `S`. -/
theorem noCycleK_cover_region {H k : ℕ} (hn : NoChain α (H + 1)) {s : α} (hs : height H s + 1 = k)
    (idx : α → ℕ) (S : Set α) (hSne : S.Nonempty)
    (hne : ∀ p ∈ S, ∀ c ∈ S, c ≤ (F p)^[idx p] (⊤ : α) → (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α) →
      ∀ B, k + 1 < height H B → (F p)^[idx p] (⊤ : α) ≤ B →
        B ≤ hingeTop F s ((F p)^[idx p] (⊤ : α)) ((F c)^[idx c] (⊤ : α)) → ¬ F s B ≤ s)
    (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1)
    (hk : ∀ c ∈ S, height H c = k) (hsc : ∀ c ∈ S, s ≤ c) (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α)) :
    False :=
  noClosedCycleK_region hn hs (fun c => (F c)^[idx c] (⊤ : α)) S hSne hne
    (fun c hc _ hA => land_capture_row (hsc c hc) le_rfl hA) hlow hk hsc hself hsucc hpred

/-- **Hub hinge output from region HT at `⊥`** (Programme C, HB): HT at `⊥` only on the hinge region of `(L₀, L₁)`
gives `e ⊓ F ⊥ T ≠ ⊥` at every `F ⊥`-prefixed bound `T` of the two lines (`hub_meet` is the case `T = ⊤`). -/
theorem hubHinge_region {H k : ℕ} (hn : NoChain α (H + 1)) {L₀ L₁ e : α}
    (hne : ∀ B, k + 1 < height H B → L₀ ≤ B → B ≤ hingeTop F ⊥ L₀ L₁ → ¬ F ⊥ B ≤ ⊥)
    (hc₀ : ∀ A, A ≤ F ⊥ A ⊔ L₀ → A ≤ L₀) (hc₁ : ∀ A, A ≤ F ⊥ A ⊔ L₁ → A ≤ L₁)
    (h₀ : height H L₀ = k + 1) (h₁ : height H L₁ ≤ k + 1) (he : height H e = k)
    (he₀ : e ≤ L₀) (he₁ : e ≤ L₁) (h10 : ¬ L₁ ≤ L₀)
    {T : α} (hT₀ : L₀ ≤ T) (hT₁ : L₁ ≤ T) (hTp : F ⊥ T ≤ T) : e ⊓ F ⊥ T ≠ ⊥ := by
  obtain ⟨ψ, hsψ, hψb, hψT⟩ := hingeK_gen_U hn hne hc₀ hc₁ h₀ h₁ he bot_le he₀ he₁ h10 hT₀ hT₁ hTp
  intro h
  have hle : ψ ≤ e ⊓ F ⊥ T := le_inf hψb (by simpa using hψT)
  rw [h] at hle
  exact (ne_of_gt hsψ) (le_bot_iff.mp hle)

/-- JoinTop gives JointPrefixTop for any set `A` of atoms. -/
theorem jointPrefixTop_of_joinTop (S A : Set α) (L : α → α) (hJT : ∀ T, (∀ c ∈ S, L c ≤ T) → T = ⊤) :
    ∀ T, (∀ c ∈ S, L c ≤ T) → (∀ t ∈ A, F t T ≤ T) → T = ⊤ :=
  fun T hT _ => hJT T hT

/-- **JointPrefixTop gives HubPrefixTop** when every `t ∈ A` lies below the hub `u = F ⊥ ⊤`: an `F u`-prefixed bound is
`F t`-prefixed for every `t ≤ u`. -/
theorem hubPrefixTop_of_jointPrefixTop (S A : Set α) (L : α → α) (hA : ∀ t ∈ A, t ≤ F ⊥ (⊤ : α))
    (hJP : ∀ T, (∀ c ∈ S, L c ≤ T) → (∀ t ∈ A, F t T ≤ T) → T = ⊤) :
    ∀ T, (∀ c ∈ S, L c ≤ T) → F (F ⊥ (⊤ : α)) T ≤ T → T = ⊤ :=
  fun T hT hu => hJP T hT fun t ht => (F.mono (hA t ht) T).trans hu

/-- **`edge_le_hubImage` with HT only on the hinge region** (worker, §34.3z³⁸⁸): an edge `p → c` of rows with a common atom
`t ≤ u = F ⊥ ⊤` of height `k − 1`, HT at `t` only at high `B` with `L p ≤ B ≤ hingeTop F t (L p) (L c)`: then
`c ≤ F t ⊤ ≤ F u ⊤`. Proof: `hingeK_U` at `T = ⊤`, and `t ≤ u = F ⊥ ⊤ ≤ F t ⊤`. -/
theorem edge_le_hubImage_region {H k : ℕ} (hn : NoChain α (H + 1)) {t p c : α} {ip ic : ℕ}
    (hht : ∀ B, k + 1 < height H B → (F p)^[ip] (⊤ : α) ≤ B →
      B ≤ hingeTop F t ((F p)^[ip] (⊤ : α)) ((F c)^[ic] (⊤ : α)) → ¬ F t B ≤ t)
    (htp : t ≤ p) (htc : t ≤ c) (hp : height H ((F p)^[ip] (⊤ : α)) = k + 1)
    (hcL : height H ((F c)^[ic] (⊤ : α)) ≤ k + 1) (hc : height H c = k)
    (hcp : c ≤ (F p)^[ip] (⊤ : α)) (hcc : c ≤ (F c)^[ic] (⊤ : α))
    (hne : ¬ (F c)^[ic] (⊤ : α) ≤ (F p)^[ip] (⊤ : α))
    (ht : height H t + 1 = k) (htu : t ≤ F ⊥ (⊤ : α)) :
    c ≤ F t (⊤ : α) ∧ c ≤ F (F ⊥ (⊤ : α)) (⊤ : α) := by
  have h := hingeK_U hn ht hht (fun _ hA => land_capture_row htp le_rfl hA)
    (fun _ hA => land_capture_row htc le_rfl hA) hp hcL hc htc hcp hcc hne
    (le_top : (F p)^[ip] (⊤ : α) ≤ ⊤) le_top le_top
  have htF : t ≤ F t (⊤ : α) := htu.trans ((F.mono bot_le) ⊤)
  have h1 : c ≤ F t (⊤ : α) := h.trans (sup_le le_rfl htF)
  exact ⟨h1, h1.trans ((F.mono htu) ⊤)⟩

/-- **`fullU_of_certified` with region certification** (worker, §34.3z³⁸⁸): a certified row needs HT at its trace atom `t`
only on the hinge region of its in-edge `p → c`. -/
theorem fullU_of_certified_region {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (S : Set α)
    (hk : ∀ c ∈ S, height H c = k) (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1)
    (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hline : ∀ c ∈ S, ∃ e ∈ S, (F c)^[idx c] (⊤ : α) = c ⊔ e)
    (hcert : ∀ c ∈ S, c ≤ F (F ⊥ (⊤ : α)) ⊤ ∨ ∃ p : α, ∃ ip : ℕ, ∃ t : α,
      height H ((F p)^[ip] (⊤ : α)) = k + 1 ∧ c ≤ (F p)^[ip] (⊤ : α) ∧
      ¬ (F c)^[idx c] (⊤ : α) ≤ (F p)^[ip] (⊤ : α) ∧ t ≤ p ∧ t ≤ c ∧ t ≤ F ⊥ (⊤ : α) ∧ height H t + 1 = k ∧
      ∀ B, k + 1 < height H B → (F p)^[ip] (⊤ : α) ≤ B →
        B ≤ hingeTop F t ((F p)^[ip] (⊤ : α)) ((F c)^[idx c] (⊤ : α)) → ¬ F t B ≤ t)
    (hPT : ∀ T, (∀ c ∈ S, (F c)^[idx c] (⊤ : α) ≤ T) → F (F ⊥ (⊤ : α)) T ≤ T → T = ⊤) :
    F (F ⊥ (⊤ : α)) ⊤ = ⊤ := by
  refine fullU_of_rowsW_hubPrefixTop S (fun c => (F c)^[idx c] (⊤ : α)) hline ?_ hPT
  intro c hc
  rcases hcert c hc with hcu | ⟨p, ip, t, hp, hcp, hne, htp, htc, htu, ht, hht⟩
  · exact hcu
  · exact (edge_le_hubImage_region hn hht htp htc hp (hlow c hc) (hk c hc) hcp (hself c hc) hne ht htu).2

end Mordor.OrbitHeight
