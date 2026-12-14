import Mordor.EdgeCycle
import Mordor.SideEntry
import Mordor.Stable

/-!
# StageHinge (brief run 44): how a stage hypothesis reaches the hinge

Setting of `TightCycle.lean`. `TK F H k j` is "HT on the stage `R_j`" at level `k`: no `x ∈ R_j` has a lower cell
`F x y ≤ x` at a column of height `≥ k + 2`. StageC1 (§361) is: `TK F H k (k-1)` excludes every cycle of
height-`k` rows in the exit-up relation.

* `tk_iff_bstage` (normal form): `TK_j ⟺` every `y` with `b y ∈ R_j` has height `≤ k + 1`, i.e. the `b`-part of
  `R_{j+1}` is `(k+1)`-tight. At `k = 1, j = 0` this is ZT (`Z = b⁻¹(⊥)` of height `≤ 2`).
* `top_not_mem_of_tk`: with `h ⊤ ≥ k + 2`, `TK_j` gives `⊤ ∉ R_{j+1}` (and `⊤ ∉ R_j`).
* `meet_diagPre`: the meet `s` of the lines of a family of rows (each line a prefixed point of its owner row, every
  owner above `s`) is diagonal-prefixed: `F t s ≤ s` for every `t ≤ s`, in particular `F s s ≤ s`.
* `diagPre_mem_Rk` (**DPStage**): a diagonal-prefixed `t` (`F t t ≤ t`) lies in `R_{h t}`, provided every `b`-fixed
  `u ≤ t` lies in `R_{h u}` (true for `u = ⊥`). Proof by the `b`-chain `t > b t > b (b t) > …`: `b t ≤ t`, `b t` is
  again diagonal-prefixed, and `t ∈ b⁻¹(R_{h t - 1})`. This is the STAGE RECURSION entering: the inductive object
  is the `b`-chain, not a height band.
* `htUp_of_tk` (**stage ⟹ upward height band**): `TK_j` (+ the `b`-fixed proviso at heights `≤ j`) gives, at EVERY
  `s` of height `≤ j` (no stage or position condition), `¬ F s B ≤ s` for every high column `B ≥ s`. The witness is
  `x₀ = b B ≤ s`, diagonal-prefixed because `B ≥ s ≥ x₀`, hence in `R_{h x₀} ⊆ R_j` by DPStage.
* Every hinge on file uses HT only at columns above a line, hence above `s` (`hingeK_gen`, `lineStep`,
  `noTriangleK_core`, `tallCap`, `exists_pendantK`). So the proved special cases of C1 become special cases of
  StageC1 for ANY height-`k` rows (no `R_k` membership, no tightness): `noClosedCycleK_up` (common lower `s` of height
  `k − 1`), `noCycleK_cover_stage`, `noTriangleK_stage`.
* `flatLine_mem`, `exitLine_not_flat`: a line flat for `F s` (`s` diagonal-prefixed) lies in `R_{h s + 1}`; so in
  the level-`k` world no exit line of a cycle is flat over the cycle's meet, and (`line_image_le_edge`) every
  cycle line points into its own edge meet.
* Proviso everywhere: every nonzero `b`-fixed `u` (`b u = u`) of height `≤ k − 1` lies in `R_{h u}`. In the
  DiagFree world this says no such `u` exists (it would be a diagonal base); 0 of 324 stored models violate it
  inside the world (samples only). Discharged in `StageNB.lean` (§34.3z³⁶³): a `b`-fixed `u` has `F u u ≤ u`, so
  `diagGood_of_ohBelow` places it from `OHAt` below `k` (`nb_of_ohBelow`; unconditional for `k ≤ 4`).
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- HT on the stage `R_j`, at level `k`. -/
def TK (F : α →o α →o α) (H k j : ℕ) : Prop :=
  ∀ x ∈ Rk F j, ∀ y, k + 1 < height H y → ¬ F x y ≤ x

/-- **Normal form of TK**: HT on `R_j` iff the `b`-preimage of `R_j` has height `≤ k + 1`. -/
theorem tk_iff_bstage {H k j : ℕ} :
    TK F H k j ↔ ∀ y, b F y ∈ Rk F j → height H y ≤ k + 1 := by
  constructor
  · intro h y hy
    by_contra hh
    push_neg at hh
    exact h _ hy y hh (col_b y).le
  · intro h x hx y hy hle
    have := h y (Rk_down j (b_le hle) hx)
    omega

/-- With `h ⊤ ≥ k + 2`, HT on `R_j` keeps `⊤` and `b ⊤` out of `R_j` (so `⊤` cannot enter `R_{j+1}` by the
`b`-route). It does NOT keep `⊤` out of `R_{j+1}`: a top row `x ∈ R_j` (`a x = ⊤`) violates no clause of `TK_j`
(bank `s360_lmcc_k3_h6`: `TK_1` holds, `a 25 = ⊤`, `R_2 = L`). -/
theorem top_not_mem_of_tk {H k j : ℕ} (htk : TK F H k j) (htop : k + 1 < height H (⊤ : α)) :
    (⊤ : α) ∉ Rk F j ∧ b F (⊤ : α) ∉ Rk F j := by
  refine ⟨fun hm => htk ⊤ hm ⊤ htop le_top, fun hb => ?_⟩
  have := (tk_iff_bstage.1 htk) ⊤ hb
  omega

/-- **The meet of a family of lines is diagonal-prefixed**: if every line `L c` is prefixed for its owner row `c`
and `s` lies below every owner and is the meet of the lines, then `F t s ≤ s` for every `t ≤ s`. -/
theorem meet_diagPre (S : Set α) (L : α → α) {s : α} (hpre : ∀ c ∈ S, F c (L c) ≤ L c)
    (hsc : ∀ c ∈ S, s ≤ c) (hsL : ∀ c ∈ S, s ≤ L c) (hmeet : ∀ v, (∀ c ∈ S, v ≤ L c) → v ≤ s)
    {t : α} (hts : t ≤ s) : F t s ≤ s :=
  hmeet _ fun c hc => (((F t).mono (hsL c hc)).trans ((F.mono (hts.trans (hsc c hc))) (L c))).trans (hpre c hc)

/-- **DPStage**: a diagonal-prefixed element lies in the stage of its height, provided every `b`-fixed element
below it does (the `b`-chain `t > b t > …` ends at a `b`-fixed point; for `⊥` the proviso is free). -/
theorem diagPre_mem_Rk {H : ℕ} (hn : NoChain α (H + 1)) :
    ∀ (n : ℕ) (t : α), height H t = n → F t t ≤ t →
      (∀ u, u ≤ t → b F u = u → u ∈ Rk F (height H u)) → t ∈ Rk F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht hdp hfix
    by_cases hbt : b F t = t
    · rw [← ht]; exact hfix t le_rfl hbt
    · have hle : b F t ≤ t := b_le hdp
      have hlt : b F t < t := lt_of_le_of_ne hle hbt
      have hdp' : F (b F t) (b F t) ≤ b F t := ((F (b F t)).mono hle).trans (col_b t).le
      have hm := height_strictMono hn hlt
      have hmem := ih (height H (b F t)) (by omega) (b F t) rfl hdp'
        (fun u hu hbu => hfix u (hu.trans hle) hbu)
      have hmem' : b F t ∈ Rk F (n - 1) := Rk_mono (by omega) hmem
      have : t ∈ Rk F (n - 1 + 1) := mem_succ_of_le_b le_rfl hmem'
      rwa [show n - 1 + 1 = n by omega] at this

/-- **Stage ⟹ upward height band.** HT on `R_j` (with the `b`-fixed proviso at heights `≤ j`) gives, at every `s`
of height `≤ j`, no lower cell at a high column `B ≥ s`. -/
theorem htUp_of_tk {H k j : ℕ} (hn : NoChain α (H + 1)) (htk : TK F H k j)
    (hfix : ∀ u, height H u ≤ j → b F u = u → u ∈ Rk F (height H u))
    {s : α} (hs : height H s ≤ j) {B : α} (hsB : s ≤ B) (hB : k + 1 < height H B) : ¬ F s B ≤ s := by
  intro hle
  have hx : b F B ≤ s := b_le hle
  have hdp : F (b F B) (b F B) ≤ b F B := ((F (b F B)).mono (hx.trans hsB)).trans (col_b B).le
  have hhx : height H (b F B) ≤ height H s := (height_strictMono hn).monotone hx
  have hmem := diagPre_mem_Rk hn _ (b F B) rfl hdp
    (fun u hu hbu => hfix u (((height_strictMono hn).monotone hu).trans (hhx.trans hs)) hbu)
  exact htk _ (Rk_mono (by omega) hmem) B hB (col_b B).le

/-- `noClosedCycleK` with HT only at columns above `s` (all that the hinge uses). -/
theorem noClosedCycleK_up {H k : ℕ} (hn : NoChain α (H + 1)) {s : α} (hs : height H s + 1 = k)
    (hne : ∀ B, k + 1 < height H B → s ≤ B → ¬ F s B ≤ s)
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
    have hsLp : s ≤ L p := (hsc c hc).trans hcp
    exact hingeK hn hs (fun B hB hLB => hne B hB (hsLp.trans hLB)) (hcl p hp) (hcl c hc) hp2 (hlow c hc)
      (hk c hc) (hsc c hc) hcp (hself c hc) hnle (hLT p hp) (hLT c hc) hφT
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

/-- **StageC1 over a common lower cover** (ANY height-`k` rows, no `R_k` membership, no tightness): HT on the stage
`R_{k-1}` (with the `b`-fixed proviso at heights `≤ k - 1`) excludes every cycle of landings whose rows all lie
above one `s` of height `k − 1`. -/
theorem noCycleK_cover_stage {H k : ℕ} (hn : NoChain α (H + 1)) (htk : TK F H k (k - 1))
    (hfix : ∀ u, height H u ≤ k - 1 → b F u = u → u ∈ Rk F (height H u))
    {s : α} (hs : height H s + 1 = k)
    (idx : α → ℕ) (S : Set α) (hSne : S.Nonempty)
    (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1)
    (hk : ∀ c ∈ S, height H c = k) (hsc : ∀ c ∈ S, s ≤ c) (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hsucc : ∀ c ∈ S, ∃ e ∈ S, e ≤ (F c)^[idx c] (⊤ : α) ∧ (F e)^[idx e] (⊤ : α) ≠ (F c)^[idx c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α)) :
    False :=
  noClosedCycleK_up hn hs (fun B hB hsB => htUp_of_tk hn htk hfix (by omega) hsB hB)
    (fun c => (F c)^[idx c] (⊤ : α)) S hSne
    (fun c hc _ hA => land_capture_row (hsc c hc) le_rfl hA) hlow hk hsc hself hsucc hpred

/-- **StageC1 for triangles** (ANY three height-`k` rows): HT on `R_{k-1}` (with the `b`-fixed proviso) excludes
a triangle of pairwise distinct landings. The meet row `s = L₁ ⊓ L₂ ⊓ L₃` has height `< k`, and HT is needed only
at columns above `L₁`. -/
theorem noTriangleK_stage {H k : ℕ} (hn : NoChain α (H + 1)) (htk : TK F H k (k - 1))
    (hfix : ∀ u, height H u ≤ k - 1 → b F u = u → u ∈ Rk F (height H u))
    {c₁ c₂ c₃ : α} {i₁ i₂ i₃ : ℕ}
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
  have hsL₁ : s ≤ L₁ := inf_le_left.trans inf_le_left
  exact noTriangleK_core hn (s := s)
    (fun B hB hLB => htUp_of_tk hn htk hfix (by omega) (hsL₁.trans hLB) hB)
    (fun v v1 v2 v3 => le_inf (le_inf v1 v2) v3)
    (fun A hA => land_capture_row hs1 le_rfl hA) (fun A hA => land_capture_row hs2 le_rfl hA)
    (fun A hA => land_capture_row hs3 le_rfl hA) h₁ h₂ h₃ hc₂ hc₁ hc₃ h21 h11 h22 h32 h13 h33 hx₃ hy₂ hz₁

/-- **A flat line enters the stages through the `b`-chain of the meet.** If `s` is diagonal-prefixed (e.g. the meet
of a cycle's lines, `meet_diagPre`) with the `b`-fixed proviso below it, and the line `L` is FLAT for `F s`
(`F s L ≤ s`), then `L ∈ R_{h s + 1}`: `b L ≤ s ∈ R_{h s}`. -/
theorem flatLine_mem {H : ℕ} (hn : NoChain α (H + 1)) {s L : α} (hdp : F s s ≤ s)
    (hfix : ∀ u, u ≤ s → b F u = u → u ∈ Rk F (height H u)) (hflat : F s L ≤ s) :
    L ∈ Rk F (height H s + 1) :=
  mem_succ_of_le_b le_rfl (Rk_down _ (b_le hflat) (diagPre_mem_Rk hn _ s rfl hdp hfix))

/-- **No exit line is flat** (level-`k` world, any depth): a line `L ∉ R_k` over a diagonal-prefixed `s` of height
`≤ k − 1` (with the `b`-fixed proviso) has `F s L ≰ s`. With `line_image_le_edge` (EdgeCycle.lean): every line of a
cycle of exit rows points into its own edge meet, `s < F s L ⊔ s ≤ c ⊓ c'`. -/
theorem exitLine_not_flat {H k : ℕ} (hn : NoChain α (H + 1)) {s L : α} (hdp : F s s ≤ s)
    (hfix : ∀ u, u ≤ s → b F u = u → u ∈ Rk F (height H u)) (hs : height H s + 1 ≤ k)
    (hL : L ∉ Rk F k) : ¬ F s L ≤ s := fun hflat =>
  hL (Rk_mono hs (flatLine_mem hn hdp hfix hflat))

end Mordor.OrbitHeight
