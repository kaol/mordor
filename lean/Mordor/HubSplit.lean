import Mordor.Hub

/-!
# HubSplit: the bridge case split at the hub `u = F(⊥, ⊤)` (§34.3z³⁸³)

BridgeAny(2) splits on whether the hub is flat.
* `u` flat (`F ⊥ u = ⊥`): FullU(2) (`F u ⊤ = ⊤`, exact runs) makes `u` itself a bridge.
* `u` not flat: ResLine(2) (some cycle line is a bridge, exact runs) supplies the bridge.

`topBandA2_of_fullU_resLine`: the two statements together give TopBandA(2), hence C1 in the world at `k = 2`
(`c1World_of_fullU_resLine`). Both hypotheses are conjectures (`docs/frontier.md`).

`edge_le_hubImage` (§34.3z³⁸⁴): under HT at a trace atom `t = c ⊓ e`, the edge target `e` lies below `F t ⊤ ≤ F u ⊤`.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **FullU(2) ∧ ResLine(2) ⟹ TopBandA(2).** `IsCyc` is any cycle predicate and `L` any line map. If under `HU_1` every
cycle forces `F u ⊤ = ⊤` (`u = F ⊥ ⊤`), and, when `u` is not flat, has a row whose line is a bridge, then `HU_1` with no
full row in `R_1` excludes every cycle. -/
theorem topBandA2_of_fullU_resLine {H : ℕ} (IsCyc : Set α → Prop) (L : α → α)
    (hFU : HU F H 2 1 → ∀ S, IsCyc S → F (F ⊥ (⊤ : α)) ⊤ = ⊤)
    (hRL : HU F H 2 1 → ∀ S, IsCyc S → F ⊥ (F ⊥ (⊤ : α)) ≠ ⊥ →
      ∃ c ∈ S, F ⊥ (L c) = ⊥ ∧ F (L c) (⊤ : α) = ⊤) :
    HU F H 2 1 → (∀ r ∈ Rk F 1, F r (⊤ : α) ≠ ⊤) → ¬ ∃ S, IsCyc S := by
  rintro hu hnf ⟨S, hS⟩
  by_cases hp : F ⊥ (F ⊥ (⊤ : α)) = ⊥
  · exact hnf _ (flat_bot_mem_one (le_of_eq hp)) (hFU hu S hS)
  · obtain ⟨c, -, hfl, hfu⟩ := hRL hu S hS hp
    exact hnf _ (flat_bot_mem_one (le_of_eq hfl)) hfu

/-- **C1 in the world at `k = 2` from FullU(2) and ResLine(2)**: C1(world) ⟸ TopBandA(2) ⟸ FullU(2) ∧ ResLine(2). -/
theorem c1World_of_fullU_resLine {H : ℕ} (IH : ∀ H' < 2, OHAt.{u} H') (hn : NoChain α (H + 1))
    (IsCyc : Set α → Prop) (L : α → α)
    (hFU : HU F H 2 1 → ∀ S, IsCyc S → F (F ⊥ (⊤ : α)) ⊤ = ⊤)
    (hRL : HU F H 2 1 → ∀ S, IsCyc S → F ⊥ (F ⊥ (⊤ : α)) ≠ ⊥ →
      ∃ c ∈ S, F ⊥ (L c) = ⊥ ∧ F (L c) (⊤ : α) = ⊤)
    (hk1 : ∀ z ∈ Rk F 3, height H z ≤ 3) (htop : (⊤ : α) ∉ Rk F 3) : ¬ ∃ S, IsCyc S :=
  c1World_of_topBandA (k := 2) IH hn (by norm_num) _ (topBandA2_of_fullU_resLine IsCyc L hFU hRL) hk1 htop

/-- **A trace-meet edge lands below `F(u, ⊤)`** (§34.3z³⁸⁴). At an edge `p → c` (both height `k`, `c` below the line of
`p` and below its own line, the lines different) whose meet contains `t` of height `k − 1` with `t ≤ u = F ⊥ ⊤` and `HT`
at `t` above the line of `p`, the target satisfies `c ≤ F t ⊤ ≤ F u ⊤` (`row_meets_topDesc`: the point `ψ` it gives is `c`
by height). So under HT at the trace atoms, every target of an edge whose meet is a trace atom lies below `F(u, ⊤)`, the
second step of the column-⊤ ascent that FullU(2) asks to reach `⊤`. -/
theorem edge_le_hubImage {H k : ℕ} (hn : NoChain α (H + 1)) {t p c : α} {ip ic : ℕ}
    (hht : ∀ B, k + 1 < height H B → (F p)^[ip] (⊤ : α) ≤ B → ¬ F t B ≤ t)
    (htp : t ≤ p) (htc : t ≤ c) (hp : height H ((F p)^[ip] (⊤ : α)) = k + 1)
    (hcL : height H ((F c)^[ic] (⊤ : α)) ≤ k + 1) (hc : height H c = k)
    (hcp : c ≤ (F p)^[ip] (⊤ : α)) (hcc : c ≤ (F c)^[ic] (⊤ : α))
    (hne : ¬ (F c)^[ic] (⊤ : α) ≤ (F p)^[ip] (⊤ : α))
    (ht : height H t + 1 = k) (htu : t ≤ F ⊥ (⊤ : α)) :
    c ≤ F t (⊤ : α) ∧ c ≤ F (F ⊥ (⊤ : α)) (⊤ : α) := by
  obtain ⟨ψ, htψ, hψc, hψF⟩ := row_meets_topDesc hn hht htp htc hp hcL hc hcp hcc hne
  have hψh : height H c ≤ height H ψ := by
    have := height_strictMono hn htψ; omega
  have hψe : ψ = c := eq_of_le_of_height_ge hn hψc hψh
  have htF : t ≤ F t (⊤ : α) := htu.trans ((F.mono bot_le) ⊤)
  have h1 : c ≤ F t (⊤ : α) := by
    rw [← hψe]; exact hψF.trans (sup_le le_rfl htF)
  exact ⟨h1, h1.trans ((F.mono htu) ⊤)⟩

end Mordor.OrbitHeight
