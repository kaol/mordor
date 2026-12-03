import Mordor.PinWorld

/-!
# SelfStar: the star of a self-landing element (brief run 28)

Setting as in `PLSTrap.lean`: `F` monotone in both arguments, `φ = F ⊥`, `NoChain α (H+1)`.

Let `m` have height 2, and let `S` be a nonempty set of atoms below `m`, each with Tb and each with `m` on its own
descent (in W0: atoms of `Z` landing at `m`, "self-colours of `m`").  If row `m` leaves `↑m` (D_p at `m`), then there is
ONE high-column atom value `τ = φ(X) ≤ m`, outside `S`, whose descent has no low element above ANY member of `S`.

* `selfStar`: the statement above, with D_p at `m` given as a leave step of row `m`'s descent (`hr`, `hrh`, `hns`).
  Proof: `crossAtom` from every `q ∈ S` at that leave step gives an atom `t_q = φ(X_q) ≠ q` of `m` below the next
  descent element `s`; `s ≱ m`, so `s` holds at most one atom of `m` and all the `t_q` are one atom `τ`, which is
  therefore outside `S`; `plsTrap` with `c₀ = q`, the atom `τ`, and `y = m` gives the conclusion for each `q ∈ S`.
* `selfStar_land`: the same with D_p stated as `λ(m) ≰ m` for a landing row `m`.
* `selfStar_W0` (W0): for `m ∈ Z` of height 2 and a nonempty set `S` of atoms below `m` landing at `m`.
  `pls_W0` is the case `S = {c₀}`; `kSelf_absurd` is the case where every high-column atom value below `m` lies in `S`.
  Uses: ZT, Tb at the atoms below `m`, D_p at `m` (`land_not_le`).  No NoFix, no ColourGain, no colours.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **SelfStar** (leave-step form). -/
theorem selfStar {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    {m : α} {K : ℕ} (hm2 : height H m = 2)
    (hr : m ≤ (F m)^[K] (⊤ : α)) (hrh : 2 < height H ((F m)^[K] (⊤ : α)))
    (hns : ¬ m ≤ (F m)^[K + 1] (⊤ : α))
    (hTb : ∀ t, height H t = 1 → t ≤ m → ∀ B, 2 < height H B → ¬ F t B ≤ t)
    (S : Set α) (hS1 : ∀ q ∈ S, height H q = 1) (hSm : ∀ q ∈ S, q ≤ m)
    (hSp : ∀ q ∈ S, ∃ i, (F q)^[i] (⊤ : α) = m) (hS0 : S.Nonempty) :
    ∃ X, 2 < height H X ∧ height H (F ⊥ X) = 1 ∧ F ⊥ X ≤ m ∧ F ⊥ X ∉ S ∧
      ∀ q ∈ S, ∀ k, height H ((F (F ⊥ X))^[k] (⊤ : α)) ≤ 2 → ¬ q ≤ (F (F ⊥ X))^[k] (⊤ : α) := by
  -- the cross atom from each member of `S`
  have cross : ∀ q ∈ S, ∃ X, 2 < height H X ∧ F q X = F ⊥ X ∧ height H (F q X) = 1 ∧ F q X ≤ m ∧
      F q X ≠ q ∧ F q X ≤ (F m)^[K + 1] (⊤ : α) := by
    intro q hq
    obtain ⟨i, hi⟩ := hSp q hq
    have hp2 : height H ((F q)^[i] (⊤ : α)) = 2 := hi ▸ hm2
    have hr' : (F q)^[i] (⊤ : α) ≤ (F m)^[K] (⊤ : α) := hi ▸ hr
    have hns' : ¬ (F q)^[i] (⊤ : α) ≤ (F m)^[K + 1] (⊤ : α) := hi ▸ hns
    obtain ⟨X, hX, he, h1, hle, hneq, hs⟩ :=
      crossAtom hn hne (hS1 q hq) (hTb q (hS1 q hq) (hSm q hq)) hp2 (hSm q hq) hr' hrh hns'
    exact ⟨X, hX, he, h1, hi ▸ hle, hneq, hs⟩
  -- the next descent element holds at most one atom of `m`
  have uniq : ∀ t t', height H t = 1 → height H t' = 1 → t ≤ m → t' ≤ m →
      t ≤ (F m)^[K + 1] (⊤ : α) → t' ≤ (F m)^[K + 1] (⊤ : α) → t = t' := by
    intro t t' ht ht' htm ht'm hts ht's
    by_contra htt
    obtain ⟨hJ, -⟩ := join_of_two_atoms hn ht ht' htt htm ht'm (le_of_eq hm2)
    exact hns (hJ.le.trans (sup_le hts ht's))
  obtain ⟨q₀, hq₀⟩ := hS0
  obtain ⟨X, hX, he, h1, hle, -, hs⟩ := cross q₀ hq₀
  rw [he] at h1 hle hs
  -- `τ = φ(X)` is the cross atom of every member of `S`
  have hall : ∀ q ∈ S, F ⊥ X ≠ q := by
    intro q hq
    obtain ⟨Y, -, heY, h1Y, hleY, hneY, hsY⟩ := cross q hq
    rw [heY] at h1Y hleY hsY hneY
    have := uniq _ _ h1 h1Y hle hleY hs hsY
    rw [this]; exact hneY
  refine ⟨X, hX, h1, hle, fun hmem => hall _ hmem rfl, ?_⟩
  intro q hq k hk hqk
  obtain ⟨i₀, hi₀⟩ := hSp q hq
  exact plsTrap hn hne (hS1 q hq) h1 (Ne.symm (hall q hq)) (hSm q hq) hle (le_of_eq hm2) hi₀
    (hTb _ h1 hle) hle hr hrh hns hs hk hqk

/-- **SelfStar** (landing form): D_p at `m` as `λ(m) ≰ m`. -/
theorem selfStar_land {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    {m : α} (hm2 : height H m = 2) {i' : ℕ} (hi' : height H ((F m)^[i'] (⊤ : α)) ≤ 2)
    (hmin' : ∀ j < i', 2 < height H ((F m)^[j] (⊤ : α))) (hnl : ¬ (F m)^[i'] (⊤ : α) ≤ m)
    (hTb : ∀ t, height H t = 1 → t ≤ m → ∀ B, 2 < height H B → ¬ F t B ≤ t)
    (S : Set α) (hS1 : ∀ q ∈ S, height H q = 1) (hSm : ∀ q ∈ S, q ≤ m)
    (hSp : ∀ q ∈ S, ∃ i, (F q)^[i] (⊤ : α) = m) (hS0 : S.Nonempty) :
    ∃ X, 2 < height H X ∧ height H (F ⊥ X) = 1 ∧ F ⊥ X ≤ m ∧ F ⊥ X ∉ S ∧
      ∀ q ∈ S, ∀ k, height H ((F (F ⊥ X))^[k] (⊤ : α)) ≤ 2 → ¬ q ≤ (F (F ⊥ X))^[k] (⊤ : α) := by
  have hml : ¬ m ≤ (F m)^[i'] (⊤ : α) := fun h =>
    hnl (le_of_eq (eq_of_le_of_height_ge hn h (by omega)).symm)
  obtain ⟨K, hK, hr, hns⟩ := exists_leave hml
  exact selfStar hn hne hm2 hr (hmin' K hK) hns hTb S hS1 hSm hSp hS0

/-- **SelfStar in W0.**  `m ∈ Z` of height 2 and a nonempty set `S` of atoms below `m` whose rows reach `m`: some
high-column atom value `τ ≤ m` outside `S` has no low descent element above any member of `S`. -/
theorem selfStar_W0 {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    {m : α} (hm0 : F ⊥ m = ⊥) (hm2 : height H m = 2)
    (S : Set α) (hS1 : ∀ q ∈ S, height H q = 1) (hSm : ∀ q ∈ S, q ≤ m)
    (hSp : ∀ q ∈ S, ∃ i, (F q)^[i] (⊤ : α) = m) (hS0 : S.Nonempty) :
    ∃ X, 2 < height H X ∧ height H (F ⊥ X) = 1 ∧ F ⊥ X ≤ m ∧ F ⊥ X ∉ S ∧
      ∀ q ∈ S, ∀ k, height H ((F (F ⊥ X))^[k] (⊤ : α)) ≤ 2 → ¬ q ≤ (F (F ⊥ X))^[k] (⊤ : α) := by
  have hR12 : Rk F 1 ⊆ Rk F 2 := Rk_mono (F := F) (by norm_num)
  have hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2 := fun z hz => hk2 z (hR12 ((mem_one_iff ha).2 hz))
  have hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥ := fun B hB h => by have := hZT B h; omega
  have hTa : ∀ x ∈ Rk F 1, ∀ y, 2 < height H y → ¬ y ≤ F x y := fun x hx y hy hc => by
    have := hk2 y (mem_succ_of_cell (k := 1) hx le_rfl (Or.inr hc)); omega
  have hmR : m ∈ Rk F 1 := (mem_one_iff ha).2 hm0
  have hbelowZ : ∀ {t : α}, t ≤ m → t ∈ Rk F 1 := fun ht =>
    (mem_one_iff ha).2 (le_bot_iff.1 (((F ⊥).mono ht).trans (le_of_eq hm0)))
  obtain ⟨i', hi', hmin'⟩ := exists_first_low ((ta_iff_lands hn _).1 (hTa _ hmR))
  exact selfStar_land hn hne hm2 hi' hmin' (land_not_le hk2 hmR htop hi' hmin')
    (fun t _ htm => tb_of_tight hk2 (hbelowZ htm)) S hS1 hSm hSp hS0

/-- **Star configurations are absurd in W0.**  If every high-column atom value below `m` outside `S` has some member
of `S` below its landing, contradiction.  (`pls_W0`: `S = {c₀}`; `kSelf_absurd`: no such atom outside `S`.) -/
theorem star_W0 {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    {m : α} (hm0 : F ⊥ m = ⊥) (hm2 : height H m = 2)
    (S : Set α) (hS1 : ∀ q ∈ S, height H q = 1) (hSm : ∀ q ∈ S, q ≤ m)
    (hSp : ∀ q ∈ S, ∃ i, (F q)^[i] (⊤ : α) = m) (hS0 : S.Nonempty)
    (hstar : ∀ X, 2 < height H X → height H (F ⊥ X) = 1 → F ⊥ X ≤ m → F ⊥ X ∉ S →
      ∃ q ∈ S, ∃ k, height H ((F (F ⊥ X))^[k] (⊤ : α)) ≤ 2 ∧ q ≤ (F (F ⊥ X))^[k] (⊤ : α)) : False := by
  obtain ⟨X, hX, h1, hle, hnS, hno⟩ := selfStar_W0 hn ha hk2 htop hm0 hm2 S hS1 hSm hSp hS0
  obtain ⟨q, hq, k, hk, hqk⟩ := hstar X hX h1 hle hnS
  exact hno q hq k hk hqk

/-- **`pls_W0` is the case `S = {c₀}` of `star_W0`.** (Same statement as `pls_W0`, re-derived.) -/
theorem pls_W0_of_star {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α)) :
    ∀ (c₀ : α) (i : ℕ), height H c₀ = 1 → F ⊥ c₀ = ⊥ → height H ((F c₀)^[i] (⊤ : α)) ≤ 2 →
      (∀ j < i, 2 < height H ((F c₀)^[j] (⊤ : α))) → c₀ ≤ (F c₀)^[i] (⊤ : α) → F ⊥ ((F c₀)^[i] (⊤ : α)) = ⊥ →
      (∀ X, 2 < height H X → F ⊥ X ≤ (F c₀)^[i] (⊤ : α) → height H (F ⊥ X) = 1 → F ⊥ X ≠ c₀ →
        ∀ k, height H ((F (F ⊥ X))^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F (F ⊥ X))^[j] (⊤ : α))) →
        c₀ ≤ (F (F ⊥ X))^[k] (⊤ : α)) → False := by
  intro c₀ i hc₀1 hc₀0 hi hmin hc₀m hm0 hU
  have hTa : ∀ x ∈ Rk F 1, ∀ y, 2 < height H y → ¬ y ≤ F x y := fun x hx y hy hc => by
    have := hk2 y (mem_succ_of_cell (k := 1) hx le_rfl (Or.inr hc)); omega
  set m := (F c₀)^[i] (⊤ : α) with hmdef
  have hc₀R : c₀ ∈ Rk F 1 := (mem_one_iff ha).2 hc₀0
  have hmc : m ≠ c₀ := fun e => land_not_le hk2 hc₀R htop hi hmin (le_of_eq e)
  have hm2 : height H m = 2 := by
    have := height_strictMono hn (lt_of_le_of_ne hc₀m (Ne.symm hmc)); omega
  refine star_W0 hn ha hk2 htop hm0 hm2 {c₀} (fun q hq => by rw [Set.mem_singleton_iff.1 hq]; exact hc₀1)
    (fun q hq => by rw [Set.mem_singleton_iff.1 hq]; exact hc₀m)
    (fun q hq => ⟨i, by rw [Set.mem_singleton_iff.1 hq]⟩) ⟨c₀, rfl⟩ ?_
  intro X hX h1 hle hnS
  have hne : F ⊥ X ≠ c₀ := fun e => hnS (e ▸ rfl)
  have hτ0 : F ⊥ (F ⊥ X) = ⊥ := le_bot_iff.1 (((F ⊥).mono hle).trans (le_of_eq hm0))
  obtain ⟨k, hk, hmink⟩ := exists_first_low ((ta_iff_lands hn _).1 (hTa _ ((mem_one_iff ha).2 hτ0)))
  exact ⟨c₀, rfl, k, hk, hU X hX hle h1 hne k hk hmink⟩

/-- **`kSelf_absurd` is the case of `star_W0` with no high-column atom value outside `S`.** -/
theorem kSelf_absurd_of_star {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    {m q₀ : α} (hm0 : F ⊥ m = ⊥) (hm2 : height H m = 2)
    (hq₀1 : height H q₀ = 1) (hq₀m : q₀ ≤ m) (hq₀p : ∃ i, (F q₀)^[i] (⊤ : α) = m)
    (hcl : ∀ X, 2 < height H X → F ⊥ X ≤ m → height H (F ⊥ X) = 1 → ∃ i, (F (F ⊥ X))^[i] (⊤ : α) = m) :
    False := by
  let S : Set α := {q | height H q = 1 ∧ q ≤ m ∧ ∃ i, (F q)^[i] (⊤ : α) = m}
  exact star_W0 hn ha hk2 htop hm0 hm2 S (fun q hq => hq.1) (fun q hq => hq.2.1) (fun q hq => hq.2.2)
    ⟨q₀, hq₀1, hq₀m, hq₀p⟩ (fun X hX h1 hle hnS => absurd ⟨h1, hle, hcl X hX hle h1⟩ hnS)

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.pls_W0_of_star
#print axioms Mordor.OrbitHeight.kSelf_absurd_of_star
#print axioms Mordor.OrbitHeight.selfStar
#print axioms Mordor.OrbitHeight.selfStar_land
#print axioms Mordor.OrbitHeight.selfStar_W0
#print axioms Mordor.OrbitHeight.star_W0
