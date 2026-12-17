import Mordor

/-!
# Brief run 48 (brief375): placement lemmas for the stage-entry programmes

* `tight_succ_iff`: tightness of `R_{k+1}` is exactly three clauses on `R_k`: its own heights are `≤ k + 1`,
  `AH_k` (`h (a x) ≤ k + 1` on `R_k`) and `TK_k` (HT on `R_k`). So "the tightness of `R_{k+1}`" is not one more
  HT condition: two of its three clauses are entry clauses (`R_k` and `a(R_k)` stay low).
* `top_mem_succ_iff_of_tk`: under `TK_j` (and `h ⊤ ≥ k + 2`), `⊤` enters `R_{j+1}` only as `a r` for a full row
  `r ∈ R_j` (`F r ⊤ = ⊤`); the `b`-route and `⊤ ∈ R_j` are closed by `top_not_mem_of_tk`.
* `top_mem_two_of_bridge`, `noBridge_of_top_not_mem`: a bridge (`F ⊥ r = ⊥`, `F r ⊤ = ⊤`) puts `⊤` into `R_2`; so
  `⊤ ∉ R_j` for any `j ≥ 2` (in particular the world, `j = k + 1`) excludes every bridge.
* Placement of the new middle rung TopBandK(k) (`HU_{k−1} ∧ ⊤ ∉ R_k` excludes cycles):
  `topBandK_hyp_of_world` (the world gives its hypotheses), `topBand_hyp_of_topBandK_hyp` (TopBand ⟹ TopBandK),
  `topBandK_hyp_of_topBandW_hyp` (TopBandK ⟹ TopBandW), `topBandK_hyp_of_topStageK_hyp` (TopBandK ⟹ TopStageK),
  `topStageK_hyp_of_tk` (TopStageK ⟹ StageC1⁺ = "TK_k excludes cycles"), `noBridge_of_topBandK_hyp`
  (BridgeAny ⟹ TopBandK for k ≥ 2).
Each `_hyp` lemma is an implication between hypothesis packages at one `F`; the corresponding implication between
the cycle bans ("hypothesis ⟹ no cycle") is immediate and stated for an abstract cycle predicate in
`c1World_of_topBandK`.
-/

namespace Mordor.OrbitHeight

open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **Tightness of `R_{k+1}`, decomposed.** -/
theorem tight_succ_iff {H k : ℕ} (hn : NoChain α (H + 1)) :
    (∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) ↔
      (∀ z ∈ Rk F k, height H z ≤ k + 1) ∧ (∀ x ∈ Rk F k, height H (a F x) ≤ k + 1) ∧ TK F H k k := by
  constructor
  · intro h
    exact ⟨fun z hz => h z (Rk_mono (Nat.le_succ k) hz), fun x hx => h _ (mem_succ_of_a hx le_rfl),
      fun x hx y hy => tbK h hx hy⟩
  · rintro ⟨h0, ha, htk⟩ z hz
    rcases mem_succ_iff.1 hz with h | ⟨x, hx, hxa⟩ | hb
    · exact h0 z h
    · exact ((height_strictMono hn).monotone hxa).trans (ha x hx)
    · exact (tk_iff_bstage.1 htk) z hb

/-- **Under `TK_j`, `⊤` enters `R_{j+1}` only through a full row of `R_j`.** -/
theorem top_mem_succ_iff_of_tk {H k j : ℕ} (htk : TK F H k j) (htop : k + 1 < height H (⊤ : α)) :
    (⊤ : α) ∈ Rk F (j + 1) ↔ ∃ r ∈ Rk F j, F r (⊤ : α) = ⊤ := by
  constructor
  · intro h
    rcases mem_succ_iff.1 h with h | ⟨x, hx, hxa⟩ | hb
    · exact absurd h (top_not_mem_of_tk htk htop).1
    · refine ⟨x, hx, ?_⟩
      have hax : a F x = ⊤ := top_le_iff.1 hxa
      have h2 := row_a (F := F) x
      rw [hax] at h2
      exact h2
    · exact absurd hb (top_not_mem_of_tk htk htop).2
  · rintro ⟨r, hr, hF⟩
    exact mem_succ_of_a hr (le_a (le_of_eq hF.symm))

/-- **A bridge puts `⊤` into `R_2`.** -/
theorem top_mem_two_of_bridge {r : α} (hb : F ⊥ r = ⊥) (hfull : F r (⊤ : α) = ⊤) : (⊤ : α) ∈ Rk F 2 :=
  mem_succ_of_a (bridge_mem_one hb) (le_a (le_of_eq hfull.symm))

/-- `⊤ ∉ R_j` with `j ≥ 2` excludes every bridge. In the world (`j = k + 1`, `k ≥ 1`) there is no bridge. -/
theorem noBridge_of_top_not_mem {j : ℕ} (hj : 2 ≤ j) (htop : (⊤ : α) ∉ Rk F j) {r : α} (hb : F ⊥ r = ⊥) :
    F r (⊤ : α) ≠ ⊤ :=
  fun hf => htop (Rk_mono hj (top_mem_two_of_bridge hb hf))

/-- **The world gives TopBandK's hypotheses** (`HU_{k−1}` and `⊤ ∉ R_k`). -/
theorem topBandK_hyp_of_world {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) (htop : (⊤ : α) ∉ Rk F (k + 1)) :
    HU F H k (k - 1) ∧ (⊤ : α) ∉ Rk F k :=
  ⟨hu_of_world IH hn hk hk1, fun h => htop (Rk_mono (Nat.le_succ k) h)⟩

/-- TopBandK's hypotheses give TopBand's (so TopBand ⟹ TopBandK). -/
theorem topBand_hyp_of_topBandK_hyp {H k : ℕ} (h : HU F H k (k - 1) ∧ (⊤ : α) ∉ Rk F k) :
    HU F H k (k - 1) ∧ (⊤ : α) ∉ Rk F (k - 1) :=
  ⟨h.1, fun hm => h.2 (Rk_mono (Nat.sub_le k 1) hm)⟩

/-- TopBandW's hypotheses give TopBandK's (so TopBandK ⟹ TopBandW). -/
theorem topBandK_hyp_of_topBandW_hyp {H k : ℕ} (h : HU F H k (k - 1) ∧ (⊤ : α) ∉ Rk F (k + 1)) :
    HU F H k (k - 1) ∧ (⊤ : α) ∉ Rk F k :=
  ⟨h.1, fun hm => h.2 (Rk_mono (Nat.le_succ k) hm)⟩

/-- TopStageK's hypotheses (`TK_{k−1}`, `⊤ ∉ R_k`) give TopBandK's (so TopBandK ⟹ TopStageK). -/
theorem topBandK_hyp_of_topStageK_hyp {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1))
    (hk : 1 ≤ k) (htk : TK F H k (k - 1)) (htop : (⊤ : α) ∉ Rk F k) :
    HU F H k (k - 1) ∧ (⊤ : α) ∉ Rk F k :=
  ⟨fun _ hs _ hsB hB => htUp_of_tk_ohBelow (fun H' h => IH H' (by omega)) hn htk hs hsB hB, htop⟩

/-- StageC1⁺'s hypothesis `TK_k` gives TopStageK's (so TopStageK ⟹ StageC1⁺ ⟹ C1 in the world). -/
theorem topStageK_hyp_of_tk {H k : ℕ} (htk : TK F H k k) (htop : k + 1 < height H (⊤ : α)) :
    TK F H k (k - 1) ∧ (⊤ : α) ∉ Rk F k :=
  ⟨fun x hx y hy => htk x (Rk_mono (Nat.sub_le k 1) hx) y hy, (top_not_mem_of_tk htk htop).1⟩

/-- Under `TK_{k−1}`, TopStageK's second hypothesis is `TA_{k−1}`: no full row in `R_{k−1}`. -/
theorem top_not_mem_iff_noFull_of_tk {H k : ℕ} (hk : 1 ≤ k) (htk : TK F H k (k - 1))
    (htop : k + 1 < height H (⊤ : α)) :
    (⊤ : α) ∉ Rk F k ↔ ∀ r ∈ Rk F (k - 1), F r (⊤ : α) ≠ ⊤ := by
  have e : k - 1 + 1 = k := by omega
  have h := top_mem_succ_iff_of_tk htk htop
  rw [e] at h
  constructor
  · intro hn r hr hf; exact hn (h.2 ⟨r, hr, hf⟩)
  · rintro hno hm; obtain ⟨r, hr, hf⟩ := h.1 hm; exact hno r hr hf

/-- BridgeAny's hypothesis (no bridge) follows from TopBandK's for `k ≥ 2` (so BridgeAny ⟹ TopBandK). -/
theorem noBridge_of_topBandK_hyp {H k : ℕ} (hk : 2 ≤ k) (h : HU F H k (k - 1) ∧ (⊤ : α) ∉ Rk F k)
    {r : α} (hb : F ⊥ r = ⊥) : F r (⊤ : α) ≠ ⊤ :=
  noBridge_of_top_not_mem hk h.2 hb

/-- **Conditional payoff**, for an abstract cycle predicate `Cyc`: TopBandK at `F` gives C1 in the level-`k`
world at `F`. -/
theorem c1World_of_topBandK {H k : ℕ} (IH : ∀ H' < k, OHAt.{u} H') (hn : NoChain α (H + 1)) (hk : 1 ≤ k)
    (Cyc : Prop) (hTBK : HU F H k (k - 1) → (⊤ : α) ∉ Rk F k → ¬ Cyc)
    (hk1 : ∀ z ∈ Rk F (k + 1), height H z ≤ k + 1) (htop : (⊤ : α) ∉ Rk F (k + 1)) : ¬ Cyc :=
  let h := topBandK_hyp_of_world IH hn hk hk1 htop
  hTBK h.1 h.2

/-- **Meet flat-full entry** (the lead's payoff). Let `S` be a family of rows with prefixed lines `L c`
(`F c (L c) ≤ L c`, e.g. landings, `line_prefixed`), and `t` the meet of the lines, below every row. If some `r` is
flat over `t` (`F t r ≤ t`) and full (`F r ⊤ = ⊤`), then `⊤ ∈ R_{h t + 2}` (given `OHAt` below `h t + 1`).
At `t = ⊥` this is `top_mem_two_of_bridge`; at `h t ≤ k − 2` it puts `⊤` into `R_k`; at `h t ≤ k − 1` into `R_{k+1}`. -/
theorem top_mem_of_meetFlatFull {H : ℕ} (hn : NoChain α (H + 1)) (S : Set α) (L : α → α) {t r : α}
    (IH : ∀ H' < height H t + 1, OHAt.{u} H')
    (hpre : ∀ c ∈ S, F c (L c) ≤ L c) (htc : ∀ c ∈ S, t ≤ c) (htL : ∀ c ∈ S, t ≤ L c)
    (hmeet : ∀ v, (∀ c ∈ S, v ≤ L c) → v ≤ t) (hflat : F t r ≤ t) (hfull : F r (⊤ : α) = ⊤) :
    (⊤ : α) ∈ Rk F (height H t + 2) := by
  have hdp : F t t ≤ t := meet_diagPre S L hpre htc htL hmeet le_rfl
  have hfix : ∀ u, u ≤ t → b F u = u → u ∈ Rk F (height H u) := fun u hu hbu =>
    nb_of_ohBelow IH hn (by omega) u
      (by have := (height_strictMono hn).monotone hu; omega) hbu
  have hr : r ∈ Rk F (height H t + 1) := flatLine_mem hn hdp hfix hflat
  exact mem_succ_of_a hr (le_a (le_of_eq hfull.symm))

/-- A descent point of row `c` is a prefixed line of `c`. -/
theorem line_prefixed (c : α) (i : ℕ) : F c ((F c)^[i] (⊤ : α)) ≤ (F c)^[i] (⊤ : α) := by
  have h := iter_antitone_of_le (F c).monotone (s := (⊤ : α)) le_top (Nat.le_succ i)
  rwa [Function.iterate_succ_apply'] at h

/-- **World form of the payoff**: in a level-`k` world (`⊤ ∉ R_{k+1}`) no family with meet `t` of height `≤ k − 1`
has a flat full point over `t`. So MeetFlatFull(k) (every minimal cycle under `HU_{k−1}` has a flat full point
over its meet) implies C1 in the world. -/
theorem noMeetFlatFull_world {H k : ℕ} (hn : NoChain α (H + 1)) (IH : ∀ H' < k, OHAt.{u} H')
    (htop : (⊤ : α) ∉ Rk F (k + 1)) (S : Set α) (L : α → α) {t r : α}
    (hpre : ∀ c ∈ S, F c (L c) ≤ L c) (htc : ∀ c ∈ S, t ≤ c) (htL : ∀ c ∈ S, t ≤ L c)
    (hmeet : ∀ v, (∀ c ∈ S, v ≤ L c) → v ≤ t) (hs : height H t + 1 ≤ k) (hflat : F t r ≤ t) :
    F r (⊤ : α) ≠ ⊤ := fun hfull =>
  htop (Rk_mono (by omega)
    (top_mem_of_meetFlatFull hn S L (fun H' h => IH H' (by omega)) hpre htc htL hmeet hflat hfull))

/-- **TopBandK form**: with `h t ≤ k − 2` (depth ≥ 2), a flat full point over the meet puts `⊤` into `R_k`. -/
theorem top_mem_k_of_meetFlatFull {H k : ℕ} (hn : NoChain α (H + 1)) (IH : ∀ H' < k, OHAt.{u} H')
    (S : Set α) (L : α → α) {t r : α}
    (hpre : ∀ c ∈ S, F c (L c) ≤ L c) (htc : ∀ c ∈ S, t ≤ c) (htL : ∀ c ∈ S, t ≤ L c)
    (hmeet : ∀ v, (∀ c ∈ S, v ≤ L c) → v ≤ t) (hs : height H t + 2 ≤ k) (hflat : F t r ≤ t)
    (hfull : F r (⊤ : α) = ⊤) : (⊤ : α) ∈ Rk F k :=
  Rk_mono hs (top_mem_of_meetFlatFull hn S L (fun H' h => IH H' (by omega)) hpre htc htL hmeet hflat hfull)

/-- **Cycle form of the payoff.** For a family `S` of height-`k` rows with landings of height `k + 1`, each row below
its own landing and below the landing of a predecessor with a different landing (every row of a cycle has one), and
`t = ⨅ S`: in the world no point flat over `t` is full. So MeetFlatFull(k) ⟹ C1 in the world. -/
theorem noFlatFull_cycle_world {H k : ℕ} (hn : NoChain α (H + 1)) (IH : ∀ H' < k, OHAt.{u} H')
    (htop : (⊤ : α) ∉ Rk F (k + 1)) (idx : α → ℕ) (S : Set α)
    (hland : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) = k + 1) (hk : ∀ c ∈ S, height H c = k)
    (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hpred : ∀ c ∈ S, ∃ p ∈ S, c ≤ (F p)^[idx p] (⊤ : α) ∧ (F c)^[idx c] (⊤ : α) ≠ (F p)^[idx p] (⊤ : α))
    {r : α} (hSne : S.Nonempty) (hflat : F (sInf S) r ≤ sInf S) : F r (⊤ : α) ≠ ⊤ := by
  set L : α → α := fun c => (F c)^[idx c] (⊤ : α) with hLdef
  have hmeet : ∀ v, (∀ c ∈ S, v ≤ L c) → v ≤ sInf S := by
    intro v hv
    refine le_sInf fun c hc => ?_
    obtain ⟨p, hp, hcp, hne⟩ := hpred c hc
    have e : L p ⊓ L c = c := meet_lines hn (hk c hc) (hland p hp) (hland c hc) (Ne.symm hne) hcp (hself c hc)
    rw [← e]; exact le_inf (hv p hp) (hv c hc)
  have hs : height H (sInf S) + 1 ≤ k := by
    obtain ⟨c, hc⟩ := hSne
    obtain ⟨p, hp, hcp, hne⟩ := hpred c hc
    have htc : sInf S ≤ c := sInf_le hc
    have htp : sInf S ≤ p := sInf_le hp
    have h1 := (height_strictMono hn).monotone htc
    by_contra hh
    have e1 : sInf S = c := eq_of_le_of_height_ge hn htc (by rw [hk c hc]; omega)
    have e2 : sInf S = p := eq_of_le_of_height_ge hn htp (by rw [hk p hp]; omega)
    exact hne (by rw [← e1, e2])
  exact noMeetFlatFull_world hn IH htop S L (fun c _ => line_prefixed c (idx c)) (fun c hc => sInf_le hc)
    (fun c hc => (sInf_le hc).trans (hself c hc)) hmeet hs hflat

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.tight_succ_iff
#print axioms Mordor.OrbitHeight.top_mem_succ_iff_of_tk
#print axioms Mordor.OrbitHeight.top_mem_two_of_bridge
#print axioms Mordor.OrbitHeight.noBridge_of_top_not_mem
#print axioms Mordor.OrbitHeight.topBandK_hyp_of_world
#print axioms Mordor.OrbitHeight.topBand_hyp_of_topBandK_hyp
#print axioms Mordor.OrbitHeight.topBandK_hyp_of_topBandW_hyp
#print axioms Mordor.OrbitHeight.topBandK_hyp_of_topStageK_hyp
#print axioms Mordor.OrbitHeight.topStageK_hyp_of_tk
#print axioms Mordor.OrbitHeight.top_not_mem_iff_noFull_of_tk
#print axioms Mordor.OrbitHeight.noBridge_of_topBandK_hyp
#print axioms Mordor.OrbitHeight.c1World_of_topBandK
#print axioms Mordor.OrbitHeight.top_mem_of_meetFlatFull
#print axioms Mordor.OrbitHeight.line_prefixed
#print axioms Mordor.OrbitHeight.noMeetFlatFull_world
#print axioms Mordor.OrbitHeight.top_mem_k_of_meetFlatFull
#print axioms Mordor.OrbitHeight.noFlatFull_cycle_world
