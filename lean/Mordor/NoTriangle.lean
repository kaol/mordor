import Mordor.KSelf

/-!
# NoTriangle: landings never form a triangle (§34.3z³⁰⁶, brief run 24)

Setting: a finite lattice (`NoChain α (H+1)`), `F` monotone in both arguments, `φ = F ⊥`.

* `noTriangle_core`: let `L₁, L₂, L₃` have height `≤ 2` and be **closed**: no `A ≰ L_k` has `A ≤ φ(A) ⊔ L_k`
  (every landing is closed, by `land_capture`).  Let atoms `x ≤ L₁, L₂`, `y ≤ L₁, L₃`, `z ≤ L₂, L₃` with
  `x ≰ L₃`, `y ≰ L₂`, `z ≰ L₁`.  If `φ(B) ≠ ⊥` for every high `B ≥ L₁` (ZT above `L₁` only), contradiction.
  Proof: `T` := least prefixed point of `φ` above `L₁ ⊔ L₂ ⊔ L₃` (meets of prefixed points are prefixed).
  (1) `φ(T) ⊔ L_k` is again a prefixed point `≤ T`; if it were above `L₁ ⊔ L₂ ⊔ L₃` it would be `T`, and then
  `T ≤ φ(T) ⊔ L_k` puts `T` below `L_k` by closedness.  (2) Take a high `w ∈ [L₁, T]` with `φ(w) ⊔ L₁ ≤ w`
  of least height; `φ(w) ⊔ L₁` is low (else it is a smaller such element, or `w` itself and then `w ≤ L₁`),
  so `φ(w) ≤ L₁`; ZT gives an atom `t ≤ φ(w) ≤ φ(T)` of `L₁`.  If `t = y`, `φ(T) ⊔ L₂` covers all three;
  if `t ≠ y`, `L₁ = t ⊔ y` and `φ(T) ⊔ L₃` covers all three.  Both contradict (1).
  No `a(⊥) = ⊥`, no `Z`, no colours, no Tb, no NoFix, no ColourGain, rows arbitrary.
* `noTriangle`: the same for three landings `(F r_k)^[i_k] ⊤` of arbitrary rows.
* `helly_landings`: Helly for landings: if a family of landings (height `≤ 2`) pairwise shares a member of a
  set `C` of atoms, some member of `C` lies below all of them.
* `sharedAtom`: two distinct closed landings sharing an atom `x` (ZT above the first): `x = φ(w)` for a high
  `w ≥ L₁` (so `x ∈ C′(L₁) ∩ C′(L₂)`).
* `certAtom_of_hint_pls` (W0): `hint` (any two colour rows' landings share a colour) and PLS (`hPLS`, as in
  `certAtom_of_colourUniv`) give CertAtom.  NoTriangle is no longer a hypothesis of the skeleton.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **NoTriangle (core).** Three closed elements of height `≤ 2`, pairwise sharing the atoms `x, y, z` and with
no one of these below all three, are impossible when `φ` has no zero at a high element above `L₁`. -/
theorem noTriangle_core {H : ℕ} (hn : NoChain α (H + 1)) {L₁ L₂ L₃ x y z : α}
    (hne : ∀ B, 2 < height H B → L₁ ≤ B → F ⊥ B ≠ ⊥)
    (hc₁ : ∀ A, A ≤ F ⊥ A ⊔ L₁ → A ≤ L₁) (hc₂ : ∀ A, A ≤ F ⊥ A ⊔ L₂ → A ≤ L₂)
    (hc₃ : ∀ A, A ≤ F ⊥ A ⊔ L₃ → A ≤ L₃)
    (h₁ : height H L₁ ≤ 2) (h₂ : height H L₂ ≤ 2) (h₃ : height H L₃ ≤ 2)
    (hx : height H x = 1) (hy : height H y = 1) (hz : height H z = 1)
    (hx₁ : x ≤ L₁) (hy₁ : y ≤ L₁) (hx₂ : x ≤ L₂) (hz₂ : z ≤ L₂) (hy₃ : y ≤ L₃) (hz₃ : z ≤ L₃)
    (hx₃ : ¬ x ≤ L₃) (hy₂ : ¬ y ≤ L₂) (hz₁ : ¬ z ≤ L₁) : False := by
  classical
  have hxy : x ≠ y := fun e => hx₃ (e ▸ hy₃)
  have hxz : x ≠ z := fun e => hz₁ (e ▸ hx₁)
  have hyz : y ≠ z := fun e => hy₂ (e ▸ hz₂)
  obtain ⟨e₁, h₁2⟩ := join_of_two_atoms hn hx hy hxy hx₁ hy₁ h₁
  obtain ⟨e₂, -⟩ := join_of_two_atoms hn hx hz hxz hx₂ hz₂ h₂
  obtain ⟨e₃, -⟩ := join_of_two_atoms hn hy hz hyz hy₃ hz₃ h₃
  -- `T`: the least prefixed point of `φ` above `L₁ ⊔ L₂ ⊔ L₃`
  let S : Set α := {T | L₁ ≤ T ∧ L₂ ≤ T ∧ L₃ ≤ T ∧ F ⊥ T ≤ T}
  have hTS : ∀ E ∈ S, sInf S ≤ E := fun E hE => sInf_le hE
  have hL₁T : L₁ ≤ sInf S := le_sInf fun E hE => hE.1
  have hL₂T : L₂ ≤ sInf S := le_sInf fun E hE => hE.2.1
  have hL₃T : L₃ ≤ sInf S := le_sInf fun E hE => hE.2.2.1
  have hφT : F ⊥ (sInf S) ≤ sInf S := le_sInf fun E hE => ((F ⊥).mono (hTS E hE)).trans hE.2.2.2
  set T := sInf S with hTdef
  -- (1) `φ(T) ⊔ L` above all three forces `T ≤ L` (for a closed `L ≤ T`)
  have step1 : ∀ L, L ≤ T → (∀ A, A ≤ F ⊥ A ⊔ L → A ≤ L) → L₁ ≤ F ⊥ T ⊔ L → L₂ ≤ F ⊥ T ⊔ L →
      L₃ ≤ F ⊥ T ⊔ L → T ≤ L := by
    intro L hLT hc h1 h2 h3
    have hle : F ⊥ T ⊔ L ≤ T := sup_le hφT hLT
    have hE : F ⊥ T ⊔ L ∈ S := ⟨h1, h2, h3, ((F ⊥).mono hle).trans le_sup_left⟩
    exact hc T (hTS _ hE)
  -- `T` is high
  have hL₁lt : L₁ < T := lt_of_le_of_ne hL₁T (fun e => hz₁ (hz₂.trans (e ▸ hL₂T)))
  have hTh : 2 < height H T := by have := height_strictMono hn hL₁lt; omega
  -- (2) a high `w ∈ [L₁, T]` with `φ(w) ⊔ L₁ ≤ w`, of least height
  have hex : ∃ n, ∃ w, L₁ ≤ w ∧ w ≤ T ∧ F ⊥ w ⊔ L₁ ≤ w ∧ 2 < height H w ∧ height H w = n :=
    ⟨_, T, hL₁T, le_rfl, sup_le hφT hL₁T, hTh, rfl⟩
  obtain ⟨w, hw1, hwT, hwp, hwh, hwn⟩ := Nat.find_spec hex
  have hvw : F ⊥ w ⊔ L₁ ≤ w := hwp
  have hvlow : height H (F ⊥ w ⊔ L₁) ≤ 2 := by
    by_contra hvh
    push_neg at hvh
    by_cases heq : F ⊥ w ⊔ L₁ = w
    · have := hc₁ w (le_of_eq heq.symm)
      have := (height_strictMono hn).monotone this; omega
    · have hlt := height_strictMono hn (lt_of_le_of_ne hvw heq)
      have hvp : F ⊥ (F ⊥ w ⊔ L₁) ⊔ L₁ ≤ F ⊥ w ⊔ L₁ :=
        sup_le (((F ⊥).mono hvw).trans le_sup_left) le_sup_right
      have := Nat.find_min' hex ⟨F ⊥ w ⊔ L₁, le_sup_right, hvw.trans hwT, hvp, hvh, rfl⟩
      omega
  have hvL : L₁ = F ⊥ w ⊔ L₁ := eq_of_le_of_height_ge hn le_sup_right (by rw [h₁2]; exact hvlow)
  have hφw : F ⊥ w ≤ L₁ := hvL ▸ le_sup_left
  have hφw0 : F ⊥ w ≠ ⊥ := hne w hwh hw1
  have hφwT : F ⊥ w ≤ F ⊥ T := (F ⊥).mono hwT
  -- an atom `t ≤ φ(w)`, below `L₁` and `φ(T)`
  obtain ⟨t, ht1, htL, htT⟩ : ∃ t, height H t = 1 ∧ t ≤ L₁ ∧ t ≤ F ⊥ T := by
    have h0 : 1 ≤ height H (F ⊥ w) := by
      have := height_strictMono hn (bot_lt_iff_ne_bot.2 hφw0); rw [height_bot_eq_zero] at this; omega
    have h2 : height H (F ⊥ w) ≤ 2 := by have := (height_strictMono hn).monotone hφw; omega
    rcases (show height H (F ⊥ w) = 1 ∨ height H (F ⊥ w) = 2 by omega) with h | h
    · exact ⟨F ⊥ w, h, hφw, hφwT⟩
    · have e : F ⊥ w = L₁ := eq_of_le_of_height_ge hn hφw (by omega)
      exact ⟨y, hy, hy₁, (e ▸ hy₁).trans hφwT⟩
  by_cases hty : t = y
  · -- `y ≤ φ(T)`: `φ(T) ⊔ L₂` covers all three
    subst hty
    have h1 : L₁ ≤ F ⊥ T ⊔ L₂ := e₁ ▸ sup_le (hx₂.trans le_sup_right) (htT.trans le_sup_left)
    have h3 : L₃ ≤ F ⊥ T ⊔ L₂ := e₃ ▸ sup_le (htT.trans le_sup_left) (hz₂.trans le_sup_right)
    have := step1 L₂ hL₂T hc₂ h1 le_sup_right h3
    exact hy₂ (hy₁.trans (hL₁T.trans this))
  · -- `L₁ = t ⊔ y`: `φ(T) ⊔ L₃` covers all three
    obtain ⟨e₁', -⟩ := join_of_two_atoms hn ht1 hy hty htL hy₁ h₁
    have h1 : L₁ ≤ F ⊥ T ⊔ L₃ := e₁' ▸ sup_le (htT.trans le_sup_left) (hy₃.trans le_sup_right)
    have h2 : L₂ ≤ F ⊥ T ⊔ L₃ := e₂ ▸ sup_le (hx₁.trans h1) (hz₃.trans le_sup_right)
    have := step1 L₃ hL₃T hc₃ h1 h2 le_sup_right
    exact hx₃ (hx₁.trans (hL₁T.trans this))

/-- **NoTriangle** for landings of arbitrary rows: if three landings pairwise share the atoms `x, y, z`, one of
these lies below all three.  Only ZT above the first landing is used. -/
theorem noTriangle {H : ℕ} (hn : NoChain α (H + 1)) {r₁ r₂ r₃ : α} {i₁ i₂ i₃ : ℕ}
    (hne : ∀ B, 2 < height H B → (F r₁)^[i₁] (⊤ : α) ≤ B → F ⊥ B ≠ ⊥)
    (h₁ : height H ((F r₁)^[i₁] (⊤ : α)) ≤ 2) (h₂ : height H ((F r₂)^[i₂] (⊤ : α)) ≤ 2)
    (h₃ : height H ((F r₃)^[i₃] (⊤ : α)) ≤ 2) {x y z : α}
    (hx : height H x = 1) (hy : height H y = 1) (hz : height H z = 1)
    (hx₁ : x ≤ (F r₁)^[i₁] (⊤ : α)) (hy₁ : y ≤ (F r₁)^[i₁] (⊤ : α)) (hx₂ : x ≤ (F r₂)^[i₂] (⊤ : α))
    (hz₂ : z ≤ (F r₂)^[i₂] (⊤ : α)) (hy₃ : y ≤ (F r₃)^[i₃] (⊤ : α)) (hz₃ : z ≤ (F r₃)^[i₃] (⊤ : α)) :
    x ≤ (F r₃)^[i₃] (⊤ : α) ∨ y ≤ (F r₂)^[i₂] (⊤ : α) ∨ z ≤ (F r₁)^[i₁] (⊤ : α) := by
  by_contra hno
  push_neg at hno
  exact noTriangle_core hn hne (fun A hA => land_capture le_rfl hA) (fun A hA => land_capture le_rfl hA)
    (fun A hA => land_capture le_rfl hA) h₁ h₂ h₃ hx hy hz hx₁ hy₁ hx₂ hz₂ hy₃ hz₃ hno.1 hno.2.1 hno.2.2

/-- **Helly for landings.** A nonempty family of landings of height `≤ 2` (arbitrary rows `r i`, arbitrary
indices `k i`) whose members pairwise share an element of a set `C` of atoms has a member of `C` below all of
them.  (ZT is used everywhere: `hne`.) -/
theorem helly_landings {H : ℕ} (hn : NoChain α (H + 1)) (hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥)
    {ι : Type*} [Nonempty ι] (r : ι → α) (k : ι → ℕ)
    (hlow : ∀ i, height H ((F (r i))^[k i] (⊤ : α)) ≤ 2) (C : α → Prop) (hC : ∀ c, C c → height H c = 1)
    (hpair : ∀ i j, ∃ c, C c ∧ c ≤ (F (r i))^[k i] (⊤ : α) ∧ c ≤ (F (r j))^[k j] (⊤ : α)) :
    ∃ c, C c ∧ ∀ i, c ≤ (F (r i))^[k i] (⊤ : α) := by
  classical
  by_cases hall : ∀ i j, (F (r i))^[k i] (⊤ : α) = (F (r j))^[k j] (⊤ : α)
  · obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
    obtain ⟨c, hc, hci, -⟩ := hpair i₀ i₀
    exact ⟨c, hc, fun i => (hall i₀ i) ▸ hci⟩
  · push_neg at hall
    obtain ⟨a, b, hab⟩ := hall
    obtain ⟨x, hxC, hxa, hxb⟩ := hpair a b
    refine ⟨x, hxC, fun i => ?_⟩
    by_contra hxi
    obtain ⟨u, huC, hua, hui⟩ := hpair a i
    obtain ⟨v, hvC, hvb, hvi⟩ := hpair b i
    have hx1 := hC x hxC
    -- an atom shared by the two distinct landings `a`, `b` is `x`
    have hshared : ∀ w, C w → w ≤ (F (r a))^[k a] (⊤ : α) → w ≤ (F (r b))^[k b] (⊤ : α) → w = x := by
      intro w hwC hwa hwb
      by_contra hwx
      obtain ⟨ea, -⟩ := join_of_two_atoms hn hx1 (hC w hwC) (Ne.symm hwx) hxa hwa (hlow a)
      obtain ⟨eb, -⟩ := join_of_two_atoms hn hx1 (hC w hwC) (Ne.symm hwx) hxb hwb (hlow b)
      exact hab (ea.trans eb.symm)
    have hub : ¬ u ≤ (F (r b))^[k b] (⊤ : α) := fun h => hxi ((hshared u huC hua h) ▸ hui)
    have hva : ¬ v ≤ (F (r a))^[k a] (⊤ : α) := fun h => hxi ((hshared v hvC h hvb) ▸ hvi)
    exact noTriangle_core hn (fun B hB _ => hne B hB) (fun A hA => land_capture le_rfl hA)
      (fun A hA => land_capture le_rfl hA) (fun A hA => land_capture le_rfl hA) (hlow a) (hlow b) (hlow i)
      hx1 (hC u huC) (hC v hvC) hxa hua hxb hvb hui hvi hxi hub hva

/-- **CertAtom ⟸ hint ∧ PLS** (W0, every branch).  `hint`: the landings of any two colour rows share a colour.
`hPLS`: PairLocalS in W0 form, as in `certAtom_of_colourUniv`.  (Helly for the colour-row landings gives a
colour below all of them; `certAtom_of_colourUniv` finishes.) -/
theorem certAtom_of_hint_pls {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    (hPLS : ∀ (c₀ : α) (i : ℕ), height H c₀ = 1 → F ⊥ c₀ = ⊥ → height H ((F c₀)^[i] (⊤ : α)) ≤ 2 →
      (∀ j < i, 2 < height H ((F c₀)^[j] (⊤ : α))) → c₀ ≤ (F c₀)^[i] (⊤ : α) → F ⊥ ((F c₀)^[i] (⊤ : α)) = ⊥ →
      (∀ X, 2 < height H X → F ⊥ X ≤ (F c₀)^[i] (⊤ : α) → height H (F ⊥ X) = 1 → F ⊥ X ≠ c₀ →
        ∀ k, height H ((F (F ⊥ X))^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F (F ⊥ X))^[j] (⊤ : α))) →
        c₀ ≤ (F (F ⊥ X))^[k] (⊤ : α)) → False)
    (hint : ∀ c c' : α, height H c = 1 → F ⊥ c = ⊥ → (∃ w, F ⊥ w = c) →
      height H c' = 1 → F ⊥ c' = ⊥ → (∃ w, F ⊥ w = c') → ∀ k k',
      height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      height H ((F c')^[k'] (⊤ : α)) ≤ 2 → (∀ j < k', 2 < height H ((F c')^[j] (⊤ : α))) →
      ∃ u, height H u = 1 ∧ F ⊥ u = ⊥ ∧ (∃ w, F ⊥ w = u) ∧ u ≤ (F c)^[k] (⊤ : α) ∧ u ≤ (F c')^[k'] (⊤ : α)) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ k, height H ((F q)^[k] (⊤ : α)) ≤ 2 ∧
      (∀ j < k, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[k] (⊤ : α)) = q := by
  classical
  by_contra hno
  have hR12 : Rk F 1 ⊆ Rk F 2 := Rk_mono (F := F) (by norm_num)
  have hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2 := fun z hz => hk2 z (hR12 ((mem_one_iff ha).2 hz))
  have hne : ∀ B, 2 < height H B → F ⊥ B ≠ ⊥ := fun B hB h => by have := hZT B h; omega
  have hTa : ∀ x ∈ Rk F 1, ∀ y, 2 < height H y → ¬ y ≤ F x y := fun x hx y hy hc => by
    have := hk2 y (mem_succ_of_cell (k := 1) hx le_rfl (Or.inr hc)); omega
  -- every row of `Z` lands
  have hland : ∀ z, F ⊥ z = ⊥ → ∃ i, height H ((F z)^[i] (⊤ : α)) ≤ 2 ∧
      ∀ j < i, 2 < height H ((F z)^[j] (⊤ : α)) := fun z hz =>
    exists_first_low ((ta_iff_lands hn _).1 (hTa _ ((mem_one_iff ha).2 hz)))
  -- some colour exists (ColourGain at row `⊥`)
  have hb0 : F ⊥ (⊥ : α) = ⊥ := by
    have h : F ⊥ (⊥ : α) ≤ a F ⊥ := le_a ((F ⊥).mono (bot_le : (⊥ : α) ≤ F ⊥ ⊥))
    rw [ha] at h; exact le_bot_iff.1 h
  obtain ⟨ib, hib, hminb⟩ := hland ⊥ hb0
  obtain ⟨kb, rfl⟩ : ∃ kb, ib = kb + 1 := ⟨ib - 1, by have := land_index_pos htop hib; omega⟩
  obtain ⟨w₀, hw₀1, hw₀0, -, -⟩ := colourGain hn ha hk2 htop hno hib hminb
  -- the family of colour rows
  let ι := {c : α // height H c = 1 ∧ F ⊥ c = ⊥ ∧ ∃ w, F ⊥ w = c}
  haveI : Nonempty ι := ⟨⟨F ⊥ w₀, hw₀1, hw₀0, w₀, rfl⟩⟩
  let kk : ι → ℕ := fun c => Classical.choose (hland c.1 c.2.2.1)
  have hkk : ∀ c : ι, height H ((F c.1)^[kk c] (⊤ : α)) ≤ 2 ∧
      ∀ j < kk c, 2 < height H ((F c.1)^[j] (⊤ : α)) := fun c => Classical.choose_spec (hland c.1 c.2.2.1)
  -- the first low index is unique
  have huniq : ∀ (c : α) (k k' : ℕ), height H ((F c)^[k] (⊤ : α)) ≤ 2 → (∀ j < k, 2 < height H ((F c)^[j] (⊤ : α))) →
      height H ((F c)^[k'] (⊤ : α)) ≤ 2 → (∀ j < k', 2 < height H ((F c)^[j] (⊤ : α))) → k = k' := by
    intro c k k' h hm h' hm'
    rcases lt_trichotomy k k' with hl | he | hl
    · have := hm' k hl; omega
    · exact he
    · have := hm k' hl; omega
  let C : α → Prop := fun u => height H u = 1 ∧ F ⊥ u = ⊥ ∧ ∃ w, F ⊥ w = u
  obtain ⟨c₀, ⟨hc₀1, hc₀0, hc₀w⟩, hc₀all⟩ := helly_landings hn hne (fun c : ι => c.1) kk (fun c => (hkk c).1) C
    (fun u hu => hu.1) (fun c c' => by
      obtain ⟨u, hu1, hu0, huw, huc, huc'⟩ := hint c.1 c'.1 c.2.1 c.2.2.1 c.2.2.2 c'.2.1 c'.2.2.1 c'.2.2.2
        (kk c) (kk c') (hkk c).1 (hkk c).2 (hkk c').1 (hkk c').2
      exact ⟨u, ⟨hu1, hu0, huw⟩, huc, huc'⟩)
  apply hno
  refine certAtom_of_colourUniv hn ha hk2 htop hPLS hc₀1 hc₀0 ?_ hc₀w
  intro c hc1 hc0 hcw k hk hmink
  have e := huniq c k (kk ⟨c, hc1, hc0, hcw⟩) hk hmink (hkk ⟨c, hc1, hc0, hcw⟩).1 (hkk ⟨c, hc1, hc0, hcw⟩).2
  have := hc₀all ⟨c, hc1, hc0, hcw⟩
  rw [e]; exact this

/-- **Shared atom** (two closed landings).  If closed `L₁ ≠ L₂` (heights `2` and `≤ 2`, `L₂ ≰ L₁`) share the atom `x`,
and `φ` has no zero at a high element above `L₁`, then `x = φ(w)` for a high `w ≥ L₁`: a shared atom of two distinct
landings is a high-column value of row `⊥` (it lies in `C′(L₁) ∩ C′(L₂)`). -/
theorem sharedAtom {H : ℕ} (hn : NoChain α (H + 1)) {L₁ L₂ x : α}
    (hne : ∀ B, 2 < height H B → L₁ ≤ B → F ⊥ B ≠ ⊥)
    (hc₁ : ∀ A, A ≤ F ⊥ A ⊔ L₁ → A ≤ L₁) (hc₂ : ∀ A, A ≤ F ⊥ A ⊔ L₂ → A ≤ L₂)
    (h₁ : height H L₁ = 2) (h₂ : height H L₂ ≤ 2) (hx : height H x = 1)
    (hx₁ : x ≤ L₁) (hx₂ : x ≤ L₂) (h21 : ¬ L₂ ≤ L₁) :
    ∃ w, 2 < height H w ∧ L₁ ≤ w ∧ F ⊥ w = x := by
  classical
  have h12 : ¬ L₁ ≤ L₂ := fun h => h21 (le_of_eq (eq_of_le_of_height_ge hn h (by omega)).symm)
  let S : Set α := {T | L₁ ≤ T ∧ L₂ ≤ T ∧ F ⊥ T ≤ T}
  have hTS : ∀ E ∈ S, sInf S ≤ E := fun E hE => sInf_le hE
  have hL₁T : L₁ ≤ sInf S := le_sInf fun E hE => hE.1
  have hL₂T : L₂ ≤ sInf S := le_sInf fun E hE => hE.2.1
  have hφT : F ⊥ (sInf S) ≤ sInf S := le_sInf fun E hE => ((F ⊥).mono (hTS E hE)).trans hE.2.2
  set T := sInf S with hTdef
  -- `φ(T) ⊔ L₂` above `L₁` forces `T ≤ L₂`
  have step1 : L₁ ≤ F ⊥ T ⊔ L₂ → False := by
    intro h1
    have hle : F ⊥ T ⊔ L₂ ≤ T := sup_le hφT hL₂T
    have hE : F ⊥ T ⊔ L₂ ∈ S := ⟨h1, le_sup_right, ((F ⊥).mono hle).trans le_sup_left⟩
    exact h12 (hL₁T.trans (hc₂ T (hTS _ hE)))
  have hL₁lt : L₁ < T := lt_of_le_of_ne hL₁T (fun e => h21 (e ▸ hL₂T))
  have hTh : 2 < height H T := by have := height_strictMono hn hL₁lt; omega
  have hex : ∃ n, ∃ w, L₁ ≤ w ∧ w ≤ T ∧ F ⊥ w ⊔ L₁ ≤ w ∧ 2 < height H w ∧ height H w = n :=
    ⟨_, T, hL₁T, le_rfl, sup_le hφT hL₁T, hTh, rfl⟩
  obtain ⟨w, hw1, hwT, hwp, hwh, hwn⟩ := Nat.find_spec hex
  have hvw : F ⊥ w ⊔ L₁ ≤ w := hwp
  have hvlow : height H (F ⊥ w ⊔ L₁) ≤ 2 := by
    by_contra hvh
    push_neg at hvh
    by_cases heq : F ⊥ w ⊔ L₁ = w
    · have := hc₁ w (le_of_eq heq.symm)
      have := (height_strictMono hn).monotone this; omega
    · have hlt := height_strictMono hn (lt_of_le_of_ne hvw heq)
      have hvp : F ⊥ (F ⊥ w ⊔ L₁) ⊔ L₁ ≤ F ⊥ w ⊔ L₁ :=
        sup_le (((F ⊥).mono hvw).trans le_sup_left) le_sup_right
      have := Nat.find_min' hex ⟨F ⊥ w ⊔ L₁, le_sup_right, hvw.trans hwT, hvp, hvh, rfl⟩
      omega
  have hvL : L₁ = F ⊥ w ⊔ L₁ := eq_of_le_of_height_ge hn le_sup_right (by rw [h₁]; exact hvlow)
  have hφw : F ⊥ w ≤ L₁ := hvL ▸ le_sup_left
  have hφw0 : F ⊥ w ≠ ⊥ := hne w hwh hw1
  have hφwT : F ⊥ w ≤ F ⊥ T := (F ⊥).mono hwT
  refine ⟨w, hwh, hw1, ?_⟩
  have h0 : 1 ≤ height H (F ⊥ w) := by
    have := height_strictMono hn (bot_lt_iff_ne_bot.2 hφw0); rw [height_bot_eq_zero] at this; omega
  have h2 : height H (F ⊥ w) ≤ 2 := by have := (height_strictMono hn).monotone hφw; omega
  rcases (show height H (F ⊥ w) = 1 ∨ height H (F ⊥ w) = 2 by omega) with h | h
  · by_contra hwx
    obtain ⟨e, -⟩ := join_of_two_atoms hn h hx hwx hφw hx₁ (by omega)
    exact step1 (e ▸ sup_le (hφwT.trans le_sup_left) (hx₂.trans le_sup_right))
  · exfalso
    have e : F ⊥ w = L₁ := eq_of_le_of_height_ge hn hφw (by omega)
    exact step1 ((e ▸ hφwT).trans le_sup_left)

end Mordor.OrbitHeight
