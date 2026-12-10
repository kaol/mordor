import Mordor.LineCert
import Mordor.ThinColour
import Mordor.Normalize

/-!
# IntervalCut (§34.3z³³⁸): the restriction-induction step

`F_w(x, y) = F(x, y) ⊓ w` on the interval `Set.Iic w`. Heights, `Z` and the restricted rows transfer.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α} {w : α}

theorem chainTo_Iic : ∀ (k : ℕ) (x : Set.Iic w), chainTo x k ↔ chainTo (x : α) k
  | 0, _ => Iff.rfl
  | k + 1, x => by
    constructor
    · rintro ⟨y, hy, hc⟩
      exact ⟨y, Subtype.coe_lt_coe.2 hy, (chainTo_Iic k y).1 hc⟩
    · rintro ⟨y, hy, hc⟩
      exact ⟨⟨y, hy.le.trans x.2⟩, Subtype.coe_lt_coe.1 hy, (chainTo_Iic k ⟨y, hy.le.trans x.2⟩).2 hc⟩

theorem noChain_Iic {H : ℕ} (hn : NoChain α (H + 1)) : NoChain (Set.Iic w) (H + 1) :=
  fun x hx => hn x ((chainTo_Iic _ x).1 hx)

theorem height_Iic {H : ℕ} (x : Set.Iic w) : height H x = height H (x : α) :=
  le_antisymm (le_height (height_le x) ((chainTo_Iic _ x).1 (chainTo_height x)))
    (le_height (height_le (x : α)) ((chainTo_Iic _ x).2 (chainTo_height (x : α))))

/-- The restriction `F_w` of `F` to `Set.Iic w`. -/
def restrictF (F : α →o α →o α) (w : α) : Set.Iic w →o Set.Iic w →o Set.Iic w :=
  ⟨fun x => ⟨fun y => ⟨F x y ⊓ w, inf_le_right⟩, fun _ _ h => inf_le_inf_right _ ((F x).mono h)⟩,
   fun _ _ h y => inf_le_inf_right _ ((F.mono h) y)⟩

theorem restrictF_coe (x y : Set.Iic w) : ((restrictF F w x y : Set.Iic w) : α) = F x y ⊓ w := rfl

theorem restrictF_iter (x : Set.Iic w) :
    ∀ k : ℕ, (((restrictF F w x)^[k] ⊤ : Set.Iic w) : α) = (restrictRow F x w)^[k] w
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', restrictF_coe, restrictF_iter x k]; rfl

theorem restrictF_bot (hφw : F ⊥ ⊤ ≤ w) (y : Set.Iic w) :
    ((restrictF F w ⊥ y : Set.Iic w) : α) = F ⊥ y := by
  show F ⊥ (y : α) ⊓ w = F ⊥ y
  exact inf_eq_left.2 (((F ⊥).mono le_top).trans hφw)

theorem a_restrictF (ha : a F ⊥ = ⊥) : a (restrictF F w) ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  have hfix : restrictF F w ⊥ (a (restrictF F w) ⊥) = a (restrictF F w) ⊥ := OrderHom.map_gfp _
  have h1 : ((a (restrictF F w) ⊥ : Set.Iic w) : α) ≤ F ⊥ (a (restrictF F w) ⊥) := by
    have := congrArg Subtype.val hfix
    rw [restrictF_coe] at this
    exact this.symm.le.trans inf_le_left
  have h2 := le_a (F := F) h1
  rw [ha] at h2
  exact h2

theorem mem_one_restrictF (ha : a F ⊥ = ⊥) (hφw : F ⊥ ⊤ ≤ w) (z : Set.Iic w) :
    z ∈ Rk (restrictF F w) 1 ↔ F ⊥ z = ⊥ := by
  rw [mem_one_iff (a_restrictF ha), ← restrictF_bot hφw z, ← Subtype.coe_inj]; rfl

/-- W0 consequences used below. -/
theorem w0_facts {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    (htop : 2 < height H (⊤ : α)) :
    (∀ z, F ⊥ z = ⊥ → height H z ≤ 2) ∧
    (∀ x, F ⊥ x = ⊥ → ∀ y, 2 < height H y → ¬ y ≤ F x y) ∧
    (∀ z, F ⊥ z = ⊥ → ∃ N, height H ((F z)^[N] (⊤ : α)) ≤ 2) ∧
    (∀ c, F ⊥ c = ⊥ → ∀ y, 2 < height H y → ¬ F c y ≤ c) ∧
    (∀ z, F ⊥ z = ⊥ → height H z = 2 →
      ¬ ∃ j, (F z)^[j] (⊤ : α) = z ∧ ∀ i < j, 2 < height H ((F z)^[i] (⊤ : α))) := by
  have hR12 : Rk F 1 ⊆ Rk F 2 := Rk_mono (F := F) (by norm_num)
  have hZT : ∀ z, F ⊥ z = ⊥ → height H z ≤ 2 := fun z hz => hk2 z (hR12 ((mem_one_iff ha).2 hz))
  have hTa : ∀ x, F ⊥ x = ⊥ → ∀ y, 2 < height H y → ¬ y ≤ F x y := fun x hx y hy hc => by
    have := hk2 y (mem_succ_of_cell (k := 1) ((mem_one_iff ha).2 hx) le_rfl (Or.inr hc)); omega
  refine ⟨hZT, hTa, fun z hz => (ta_iff_lands hn z).1 (hTa z hz),
    fun c hc => tb_of_tight hk2 ((mem_one_iff ha).2 hc), fun z hz hz2 ⟨j, hj, _⟩ => ?_⟩
  have hzt : z ≠ ⊤ := fun e => by rw [e] at hz2; omega
  exact not_good_of_ahead (j := 1) hn hk2 ((mem_one_iff ha).2 hz) (by omega) hzt (Or.inr ⟨j, hj⟩)

/-- **Lift.** A μ-fixed atom of `F_w` at an atom cut is a μ-fixed atom of `F` (`reflectPhi_W0N`). -/
theorem lift_fixed {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    (htop : 2 < height H (⊤ : α)) (hφw : F ⊥ ⊤ ≤ w)
    (hTbw : ∀ c, F ⊥ c = ⊥ → height H c = 1 → c ≤ w → ∀ y, 2 < height H y → y ≤ w → ¬ F c y ⊓ w ≤ c)
    {q : Set.Iic w} (hqR : q ∈ Rk (restrictF F w) 1) (hq1 : height H q = 1) {k : ℕ}
    (hk : height H ((restrictF F w q)^[k] ⊤) ≤ 2)
    (hfix : restrictF F w ⊥ ((restrictF F w q)^[k] ⊤) = q) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ 2 ∧
      (∀ j < i, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[i] (⊤ : α)) = q := by
  obtain ⟨hZT, -, hland, hTbZ, hNSL⟩ := w0_facts hn ha hk2 htop
  have hqZ : F ⊥ (q : α) = ⊥ := (mem_one_restrictF ha hφw q).1 hqR
  rw [height_Iic] at hq1 hk
  rw [restrictF_iter] at hk
  set p := (restrictRow F q w)^[k] w with hp
  have hqp : F ⊥ p = q := by
    have := congrArg Subtype.val hfix
    rw [restrictF_bot hφw, restrictF_iter] at this; exact this
  have hdesc : restrictRow F q w p ≤ p := by
    have := iter_antitone_of_le (restrictRow F q w).monotone (inf_le_right : F q w ⊓ w ≤ w) (Nat.le_succ k)
    rwa [Function.iterate_succ_apply'] at this
  have hφp : F ⊥ p ≤ p := le_inf ((F.mono bot_le) p) (((F ⊥).mono le_top).trans hφw) |>.trans hdesc
  have hne : (q : α) ≠ p := fun e => by
    have h' : p ≤ a F ⊥ := le_a (F := F) (by rw [hqp]; exact e.ge)
    rw [ha, le_bot_iff] at h'
    rw [e, h', height_bot_eq_zero] at hq1; omega
  have hp2 : height H p = 2 := by
    have := height_strictMono hn (lt_of_le_of_ne (hqp ▸ hφp) hne); omega
  obtain ⟨i, hi, hmin⟩ := exists_first_low (hland q hqZ)
  refine ⟨q, (mem_one_iff ha).2 hqZ, hq1, i, hi, hmin, ?_⟩
  exact reflectPhi_W0N hn hZT hland hNSL hφw hq1 q.2 (hTbZ q hqZ) (hTbw q hqZ hq1 q.2) hqp hp.symm hp2 hi hmin htop

/-- At a thin atom cut (`Z ∩ ↓w` has no line) the restriction satisfies W0's `hk2`. -/
theorem hk2_restrictF_thin {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥) (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2)
    (htop : 2 < height H (⊤ : α)) (hφw : F ⊥ ⊤ ≤ w)
    (hTbw : ∀ c, F ⊥ c = ⊥ → height H c = 1 → c ≤ w → ∀ y, 2 < height H y → y ≤ w → ¬ F c y ⊓ w ≤ c)
    (hthin : ∀ z, F ⊥ z = ⊥ → z ≤ w → height H z ≤ 1) :
    ∀ z ∈ Rk (restrictF F w) 2, height H z ≤ 2 := by
  obtain ⟨hZT, hTa, -, -, -⟩ := w0_facts hn ha hk2 htop
  have hm1 := mem_one_restrictF (F := F) ha hφw
  intro z hz
  rw [Rk_succ] at hz
  obtain ⟨y, hzy, hy⟩ := hz
  have hmono := (height_strictMono (noChain_Iic (w := w) hn)).monotone
  refine (hmono hzy).trans ?_
  rw [height_Iic]
  by_contra hhi
  push_neg at hhi
  rcases hy with hy | ⟨z', hz', hyz⟩ | hb
  · have := hZT _ ((hm1 y).1 hy); omega
  · have hfix : restrictF F w z' (a (restrictF F w) z') = a (restrictF F w) z' := OrderHom.map_gfp _
    have hval := congrArg Subtype.val hfix
    rw [restrictF_coe, ← hyz] at hval
    exact hTa z' ((hm1 z').1 hz') _ hhi (hval.symm.le.trans inf_le_left)
  · have hfix : restrictF F w (b (restrictF F w) y) y = b (restrictF F w) y :=
      OrderHom.map_lfp (col (restrictF F w) y)
    set c := b (restrictF F w) y with hcdef
    have hcZ := (hm1 c).1 hb
    have hval := congrArg Subtype.val hfix
    rw [restrictF_coe] at hval
    have hφ : F ⊥ (y : α) ≤ c :=
      calc F ⊥ (y : α) ≤ F c y ⊓ w := le_inf ((F.mono bot_le) y) (((F ⊥).mono le_top).trans hφw)
        _ = c := hval
    by_cases hc0 : (c : α) = ⊥
    · have h0 : F ⊥ (y : α) = ⊥ := le_bot_iff.1 (hc0 ▸ hφ)
      have := hZT _ h0; omega
    · have hc1 : height H (c : α) = 1 := by
        have := hthin c hcZ c.2
        have h' := height_strictMono hn (bot_lt_iff_ne_bot.2 hc0)
        rw [height_bot_eq_zero] at h'; omega
      exact hTbw c hcZ hc1 c.2 y hhi y.2 hval.le

/-- **The restriction-induction step (§34.3z³³⁸).** `F` in W0 (`a(⊥) = ⊥`, `hk2`); an **atom cut** `w`: high, with
`φ(⊤) ≤ w` and Tb_w at every atom of `Z` below `w`; and CertAtom for every map on `[⊥, w]` (the induction hypothesis).
Then `F` has a μ-fixed atom. Non-thin cut: `goodTop_of_certAtom` on `F_w`, whose μ-fixed atoms lift (`lift_fixed`)
and whose self-landing line is certified (`certAtom_of_restrictLine`). Thin cut: `certAtom_of_thin` on `F_w`
(`hk2_restrictF_thin`). -/
theorem certAtom_of_atomCut {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (hφw : F ⊥ ⊤ ≤ w) (hwh : 2 < height H w)
    (hTbw : ∀ c, F ⊥ c = ⊥ → height H c = 1 → c ≤ w → ∀ y, 2 < height H y → y ≤ w → ¬ F c y ⊓ w ≤ c)
    (hIH : ∀ G : Set.Iic w →o Set.Iic w →o Set.Iic w, CertAtom G H) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ 2 ∧
      (∀ j < i, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[i] (⊤ : α)) = q := by
  have htop : 2 < height H (⊤ : α) := lt_of_lt_of_le hwh ((height_strictMono hn).monotone le_top)
  obtain ⟨hZT, hTa, hland, hTbZ, hNSL⟩ := w0_facts hn ha hk2 htop
  have hnG := noChain_Iic (w := w) hn
  have haG : a (restrictF F w) ⊥ = ⊥ := a_restrictF ha
  have hm1 := mem_one_restrictF (F := F) ha hφw
  have htopG : 2 < height H (⊤ : Set.Iic w) := by rw [height_Iic]; exact hwh
  by_contra hno
  have hNoFixG : ¬ ∃ q ∈ Rk (restrictF F w) 1, height H q = 1 ∧ ∃ i,
      height H ((restrictF F w q)^[i] ⊤) ≤ 2 ∧ (∀ j < i, 2 < height H ((restrictF F w q)^[j] ⊤)) ∧
      restrictF F w ⊥ ((restrictF F w q)^[i] ⊤) = q :=
    fun ⟨_, hqR, hq1, _, hi, _, hfix⟩ => hno (lift_fixed hn ha hk2 htop hφw hTbw hqR hq1 hi hfix)
  by_cases hthin : ∀ z, F ⊥ z = ⊥ → z ≤ w → height H z ≤ 1
  · have hk2G := hk2_restrictF_thin hn ha hk2 htop hφw hTbw hthin
    apply hNoFixG
    refine certAtom_of_thin hnG haG hk2G htopG ?_
    intro z w1 w2 hz h1 _ h2 _ hle1 hle2
    have hz1 : height H z ≤ 1 := by
      rw [height_Iic]; exact hthin z ((hm1 z).1 ((mem_one_iff haG).2 hz)) z.2
    have e1 := eq_of_le_of_height_ge hnG hle1 (by omega)
    have e2 := eq_of_le_of_height_ge hnG hle2 (by omega)
    exact e1.trans e2.symm
  · push_neg at hthin
    obtain ⟨z, hz0, hzw, hz2⟩ := hthin
    have hTbG : ∀ q ∈ Rk (restrictF F w) 1, height H q ≤ 1 → ∀ y, 2 < height H y →
        ¬ restrictF F w q y ≤ q := by
      intro q hq hq1 y hy hc
      rw [height_Iic] at hq1 hy
      have hqZ := (hm1 q).1 hq
      have hcv : F q y ⊓ w ≤ q := hc
      by_cases hq0 : (q : α) = ⊥
      · have h' : F ⊥ (y : α) ≤ ⊥ :=
          calc F ⊥ (y : α) ≤ F q y ⊓ w := le_inf ((F.mono bot_le) y) (((F ⊥).mono le_top).trans hφw)
            _ ≤ q := hcv
            _ = ⊥ := hq0
        have := hZT _ (le_bot_iff.1 h'); omega
      · have h1 : height H (q : α) = 1 := by
          have h' := height_strictMono hn (bot_lt_iff_ne_bot.2 hq0)
          rw [height_bot_eq_zero] at h'; omega
        exact hTbw q hqZ h1 q.2 y hy y.2 hcv
    have hTaG : ∀ x ∈ Rk (restrictF F w) 1, ∀ y, 2 < height H y → ¬ y ≤ restrictF F w x y := by
      intro x hx y hy hc
      rw [height_Iic] at hy
      exact hTa x ((hm1 x).1 hx) y hy ((show (y : α) ≤ F x y ⊓ w from hc).trans inf_le_left)
    have hZTG : ∀ z ∈ Rk (restrictF F w) 1, height H z ≤ 2 := fun z hz => by
      rw [height_Iic]; exact hZT _ ((hm1 z).1 hz)
    have hn1G : ∃ z ∈ Rk (restrictF F w) 1, height H z = 2 :=
      ⟨⟨z, hzw⟩, (hm1 _).2 hz0, by rw [height_Iic]; show height H z = 2; have := hZT z hz0; omega⟩
    obtain ⟨m, hmR, hm2, i, hmi⟩ :=
      goodTop_of_certAtom (F := restrictF F w) hnG hIH haG hZTG hn1G htopG hTaG hTbG hNoFixG
    apply hno
    rw [height_Iic] at hm2
    have hmZ := (hm1 m).1 hmR
    have hk : (restrictRow F m w)^[i] w = m := by
      rw [← restrictF_iter]; exact congrArg Subtype.val hmi
    exact certAtom_of_restrictLine hn hk2 ha htop hland (fun c _ hc => hTbZ c hc) hNSL hφw hm2 hmZ m.2
      (tbL_of_tbA fun c hc1 hcm y hy hyw => hTbw c (le_bot_iff.1 (((F ⊥).mono hcm).trans hmZ.le)) hc1
        (hcm.trans m.2) y hy hyw) hk

/-- **ReduceΦ_A** for one map: in W0 (CertAtom's hypotheses) with no μ-fixed atom, there is an atom cut `w < ⊤`. -/
def ReduceA {β : Type u} [CompleteLattice β] (G : β →o β →o β) (H : ℕ) : Prop :=
  a G ⊥ = ⊥ → (∀ z ∈ Rk G 2, height H z ≤ 2) → (⊤ : β) ∉ Rk G 2 → ¬ (∀ z ∈ Rk G 1, height H z ≤ 1) →
    (¬ ∃ q ∈ Rk G 1, height H q = 1 ∧ ∃ i, height H ((G q)^[i] (⊤ : β)) ≤ 2 ∧
        (∀ j < i, 2 < height H ((G q)^[j] (⊤ : β))) ∧ G ⊥ ((G q)^[i] (⊤ : β)) = q) →
    ∃ w : β, w ≠ ⊤ ∧ G ⊥ ⊤ ≤ w ∧ 2 < height H w ∧
      ∀ c, G ⊥ c = ⊥ → height H c = 1 → c ≤ w → ∀ y, 2 < height H y → y ≤ w → ¬ G c y ⊓ w ≤ c

/-- **CertAtom ⟸ ReduceΦ_A, induction-hypothesis form** (§34.3z³³⁸), by induction on the height of `⊤`. ReduceΦ_A
may assume CertAtom on every interval `[⊥, w]`, `w < ⊤`; the atom cut's interval is lower, and `certAtom_of_atomCut`
closes the step. -/
theorem certAtom_of_reduceA_IH {H : ℕ}
    (hR : ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ G : β →o β →o β,
      (∀ w : β, w ≠ ⊤ → ∀ G' : Set.Iic w →o Set.Iic w →o Set.Iic w, CertAtom G' H) → ReduceA G H) :
    ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ G : β →o β →o β, CertAtom G H := by
  suffices h : ∀ n (β : Type u) [CompleteLattice β], NoChain β (H + 1) → height H (⊤ : β) ≤ n →
      ∀ G : β →o β →o β, CertAtom G H from
    fun β _ hn G => h _ β hn le_rfl G
  intro n
  induction n with
  | zero =>
    intro β _ hn hle G ha hk2 htR hnt
    by_contra hno
    have hlow : ∀ w : β, w ≠ ⊤ → ∀ G' : Set.Iic w →o Set.Iic w →o Set.Iic w, CertAtom G' H := by
      intro w hwt; have := height_strictMono hn (lt_top_iff_ne_top.2 hwt); omega
    obtain ⟨w, -, -, hwh, -⟩ := hR β hn G hlow ha hk2 htR hnt hno
    have := (height_strictMono hn).monotone (le_top : w ≤ ⊤); omega
  | succ n ih =>
    intro β _ hn hle G ha hk2 htR hnt
    by_contra hno
    have hlow : ∀ w : β, w ≠ ⊤ → ∀ G' : Set.Iic w →o Set.Iic w →o Set.Iic w, CertAtom G' H := by
      intro w hwt G'
      have hlt := height_strictMono hn (lt_top_iff_ne_top.2 hwt)
      exact ih (Set.Iic w) (noChain_Iic hn) (by rw [height_Iic]; show height H w ≤ n; omega) G'
    obtain ⟨w, hwt, hφw, hwh, hTbw⟩ := hR β hn G hlow ha hk2 htR hnt hno
    exact hno (certAtom_of_atomCut hn ha hk2 hφw hwh hTbw (hlow w hwt))

/-- **CertAtom ⟸ ReduceΦ_A** (no induction hypothesis used). -/
theorem certAtom_of_reduceA {H : ℕ}
    (hR : ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ G : β →o β →o β, ReduceA G H) :
    ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ G : β →o β →o β, CertAtom G H :=
  certAtom_of_reduceA_IH fun β _ hn G _ => hR β hn G

/-- **No candidate cut (§34.3z³³⁹).** In W0, if every `w ≠ ⊤` above `φ(⊤)` is low, every row of `Z` lands in one
step, and `F` has a μ-fixed atom: `φ(⊤)` itself if it is an atom (otherwise its landing is a self-landing line), and
`φ(φ(⊤))` if `φ(⊤)` is a line. -/
theorem certAtom_of_noCut {H : ℕ} (hn : NoChain α (H + 1)) (ha : a F ⊥ = ⊥)
    (hk2 : ∀ z ∈ Rk F 2, height H z ≤ 2) (htop : 2 < height H (⊤ : α))
    (hnocut : ∀ w : α, w ≠ ⊤ → F ⊥ ⊤ ≤ w → height H w ≤ 2) :
    ∃ q ∈ Rk F 1, height H q = 1 ∧ ∃ i, height H ((F q)^[i] (⊤ : α)) ≤ 2 ∧
      (∀ j < i, 2 < height H ((F q)^[j] (⊤ : α))) ∧ F ⊥ ((F q)^[i] (⊤ : α)) = q := by
  obtain ⟨hZT, hTa, -, hTbZ, hNSL⟩ := w0_facts hn ha hk2 htop
  have hz0 : ∀ x : α, height H x < 1 → x = ⊥ := fun x hx => by
    by_contra h
    have := height_strictMono hn (bot_lt_iff_ne_bot.2 h); rw [height_bot_eq_zero] at this; omega
  have hpos : ∀ x : α, x ≠ ⊥ → 0 < height H x := fun x h => by
    have := height_strictMono hn (bot_lt_iff_ne_bot.2 h); rwa [height_bot_eq_zero] at this
  have key : ∀ x z : α, x ≤ z → F ⊥ z = x → x ≠ ⊥ → F ⊥ x < x := fun x z hxz hz hx0 => by
    have hle : F ⊥ x ≤ x := le_of_le_of_eq ((F ⊥).mono hxz) hz
    refine lt_of_le_of_ne hle (fun e => hx0 ?_)
    have := le_a (F := F) e.ge; rw [ha] at this; exact le_bot_iff.1 this
  set t := F ⊥ ⊤ with ht
  have ht0 : t ≠ ⊥ := fun e => by have := hZT ⊤ e; omega
  have httop : t ≠ ⊤ := fun e => by
    have h := le_a (F := F) (show (⊤ : α) ≤ F ⊥ ⊤ from e.ge); rw [ha] at h
    have := hz0 ⊤ (by rw [le_bot_iff.1 h, height_bot_eq_zero]; omega); rw [this, height_bot_eq_zero] at htop; omega
  have ht2 : height H t ≤ 2 := hnocut t httop le_rfl
  -- every row of `Z` lands at its first step
  have hrow : ∀ x, F ⊥ x = ⊥ → t ≤ F x ⊤ ∧ height H (F x ⊤) ≤ 2 := fun x hx =>
    ⟨(F.mono bot_le) ⊤, hnocut _ (fun e => hTa x hx ⊤ htop e.ge) ((F.mono bot_le) ⊤)⟩
  have hmin1 : ∀ x : α, ∀ j < 1, 2 < height H ((F x)^[j] (⊤ : α)) := fun x j hj => by
    obtain rfl : j = 0 := by omega
    exact htop
  have hself : ∀ l, F ⊥ l = ⊥ → height H l = 2 → ¬ l ≤ F l ⊤ := fun l hl0 hl2 hle => by
    have heq := eq_of_le_of_height_ge hn hle (by have := (hrow l hl0).2; omega)
    exact hNSL l hl0 hl2 ⟨1, by rw [Function.iterate_one]; exact heq.symm, hmin1 l⟩
  have hst := key t ⊤ le_top rfl ht0
  have h0t := hpos t ht0
  rcases (show height H t = 1 ∨ height H t = 2 by omega) with h1 | h2
  · -- `φ(⊤) = t` an atom of `Z`
    have htZ : F ⊥ t = ⊥ := hz0 _ (by have := height_strictMono hn hst; omega)
    obtain ⟨hlt, hl2⟩ := hrow t htZ
    set l := F t ⊤ with hl
    by_cases hfix : F ⊥ l = t
    · exact ⟨t, (mem_one_iff ha).2 htZ, h1, 1, by rw [Function.iterate_one]; exact hl2, hmin1 t,
        by rw [Function.iterate_one]; exact hfix⟩
    · exfalso
      have hφl : F ⊥ l ≤ t := (F ⊥).mono le_top
      have hlZ : F ⊥ l = ⊥ := hz0 _ (by have := height_strictMono hn (lt_of_le_of_ne hφl hfix); omega)
      have hne : t ≠ l := fun e => hTbZ t htZ ⊤ htop (by rw [← hl, ← e])
      have hl2' : height H l = 2 := by have := height_strictMono hn (lt_of_le_of_ne hlt hne); omega
      exact hself l hlZ hl2' ((F.mono hlt) ⊤)
  · -- `φ(⊤) = t` a line; `s = φ(t)` is a μ-fixed atom
    set s := F ⊥ t with hs
    have hs0 : s ≠ ⊥ := fun e => hself t e h2 (hrow t e).1
    have hs1 : height H s = 1 := by have := height_strictMono hn hst; have := hpos s hs0; omega
    have hsZ : F ⊥ s = ⊥ := hz0 _ (by have := height_strictMono hn (key s t hst.le rfl hs0); omega)
    obtain ⟨hlt, hl2⟩ := hrow s hsZ
    have heq : t = F s ⊤ := eq_of_le_of_height_ge hn hlt (by omega)
    exact ⟨s, (mem_one_iff ha).2 hsZ, hs1, 1, by rw [Function.iterate_one]; exact hl2, hmin1 s,
      by rw [Function.iterate_one, ← heq]⟩

/-- **ReduceΦ_A, cut form**: as `ReduceA`, but only when some candidate cut (a high `w ≠ ⊤` above `φ(⊤)`) exists. -/
def ReduceAc {β : Type u} [CompleteLattice β] (G : β →o β →o β) (H : ℕ) : Prop :=
  a G ⊥ = ⊥ → (∀ z ∈ Rk G 2, height H z ≤ 2) → (⊤ : β) ∉ Rk G 2 → ¬ (∀ z ∈ Rk G 1, height H z ≤ 1) →
    (¬ ∃ q ∈ Rk G 1, height H q = 1 ∧ ∃ i, height H ((G q)^[i] (⊤ : β)) ≤ 2 ∧
        (∀ j < i, 2 < height H ((G q)^[j] (⊤ : β))) ∧ G ⊥ ((G q)^[i] (⊤ : β)) = q) →
    (∃ w : β, w ≠ ⊤ ∧ G ⊥ ⊤ ≤ w ∧ 2 < height H w) →
    ∃ w : β, w ≠ ⊤ ∧ G ⊥ ⊤ ≤ w ∧ 2 < height H w ∧
      ∀ c, G ⊥ c = ⊥ → height H c = 1 → c ≤ w → ∀ y, 2 < height H y → y ≤ w → ¬ G c y ⊓ w ≤ c

/-- The candidate-cut hypothesis of `ReduceAc` is free: without a candidate cut, `certAtom_of_noCut`. -/
theorem reduceA_of_reduceAc {H : ℕ} (hn : NoChain α (H + 1)) (h : ReduceAc F H) : ReduceA F H := by
  intro ha hk2 htR hnt hno
  have htop : 2 < height H (⊤ : α) := by
    obtain ⟨z, hzR, hz1⟩ : ∃ z ∈ Rk F 1, 1 < height H z := by
      by_contra hc; push_neg at hc; exact hnt hc
    have hz2 := hk2 z (Rk_mono (F := F) (by norm_num) hzR)
    have hzt : z ≠ ⊤ := fun e => htR (e ▸ Rk_mono (F := F) (by norm_num) hzR)
    have := height_strictMono hn (lt_top_iff_ne_top.2 hzt); omega
  by_cases hc : ∃ w : α, w ≠ ⊤ ∧ F ⊥ ⊤ ≤ w ∧ 2 < height H w
  · exact h ha hk2 htR hnt hno hc
  · exfalso; push_neg at hc
    exact hno (certAtom_of_noCut hn ha hk2 htop fun w hw hφ => hc w hw hφ)

/-- **CertAtom ⟸ ReduceΦ_A (cut form, IH form)** (§34.3z³³⁹). -/
theorem certAtom_of_reduceAc_IH {H : ℕ}
    (hR : ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ G : β →o β →o β,
      (∀ w : β, w ≠ ⊤ → ∀ G' : Set.Iic w →o Set.Iic w →o Set.Iic w, CertAtom G' H) → ReduceAc G H) :
    ∀ (β : Type u) [CompleteLattice β], NoChain β (H + 1) → ∀ G : β →o β →o β, CertAtom G H :=
  certAtom_of_reduceA_IH fun β _ hn G hIH => reduceA_of_reduceAc hn (hR β hn G hIH)

end Mordor.OrbitHeight
