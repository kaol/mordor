import Mordor

/-!
# Trace385: brief run 52 (k = 2 hub split, HT at the trace atoms)

* `changeLine_flat` (any `k`): at a cycle edge `c → e` (`c` on its own line `L` and on a different closed line `Lp`,
  `e` on `L` and on a different closed line `Le`), `F ⊥ L ≤ c ⊓ e ⊓ F ⊥ ⊤`. So a line whose edge meet misses the hub
  `u = F ⊥ ⊤` (a *change edge*: the traces `c ⊓ u`, `e ⊓ u` share no atom) is flat. `changeLine_flat_land`: the same
  for landings `(F x)^[i] ⊤`.
* `bridgeLine_of_changeLine_full`: a full change line is a bridge line (payoff of TraceResChange ⟹ ResLine).
* `edge_le_hubDesc` (any `k`): `edge_le_hubImage` at any `F u`-prefixed bound `T` of the two lines in place of `⊤`:
  under HT at a trace atom `t ≤ p ⊓ c`, `c ≤ F u T ⊔ u`. So every certified row lies below the gfp of
  `y ↦ F u y ⊔ u` restricted to bounds of the lines (the descending hub iteration).
* `fullU_of_rowsW_hubPrefixTop`: if every row of a cycle set lies below `W = F u ⊤` and the only `F u`-prefixed upper
  bound of its lines is `⊤` (HubPrefixTop), then `F u ⊤ = ⊤` (FullU). `hubPrefixTop_of_joinTop`: JoinTop gives
  HubPrefixTop. `fullU_of_certified`: FullU from HubPrefixTop when every row is below `W` or certified by
  `edge_le_hubImage` (an in-edge whose meet holds a trace atom with HT): rows at change edges must lie below `W`.
-/

namespace Mordor.OrbitHeight
open Mordor Mordor.Ground Mordor.GapPotential

set_option linter.unusedSectionVars false

universe u

variable {α : Type u} [CompleteLattice α] {F : α →o α →o α}

/-- **Change lines are flat.** At a cycle edge `c → e` with `c` on its line `L` and on a second closed line `Lp`, and
`e` on `L` and on a second closed line `Le` (all lines closed for `F ⊥`, of height `k + 1`), the bottom row's image of
`L` lies below the edge meet and below the hub: `F ⊥ L ≤ c ⊓ e ⊓ F ⊥ ⊤`. -/
theorem changeLine_flat {H k : ℕ} (hn : NoChain α (H + 1)) {c e L Lp Le : α}
    (hc : height H c = k) (he : height H e = k)
    (hL : height H L = k + 1) (hLp : height H Lp = k + 1) (hLe : height H Le = k + 1)
    (hcL : c ≤ L) (hcLp : c ≤ Lp) (heL : e ≤ L) (heLe : e ≤ Le) (hpL : Lp ≠ L) (heL' : Le ≠ L)
    (hpre : F ⊥ L ≤ L)
    (hcl : ∀ A, A ≤ F ⊥ A ⊔ L → A ≤ L) (hclp : ∀ A, A ≤ F ⊥ A ⊔ Lp → A ≤ Lp)
    (hcle : ∀ A, A ≤ F ⊥ A ⊔ Le → A ≤ Le) :
    F ⊥ L ≤ c ⊓ e ⊓ F ⊥ (⊤ : α) := by
  have hcc : ∀ A, A ≤ F ⊥ A ⊔ c → A ≤ c :=
    closed_point (φ := F ⊥) hn hc hL hLp (Ne.symm hpL) hcL hcLp hcl hclp
  have hce : ∀ A, A ≤ F ⊥ A ⊔ e → A ≤ e :=
    closed_point (φ := F ⊥) hn he hL hLe (Ne.symm heL') heL heLe hcl hcle
  exact le_inf (line_image_le_edge (φ := F ⊥) hn hc he hL hcL heL hpre hcc hce) ((F ⊥).mono le_top)

/-- **Change lines are flat** (landing form). `c`, `e` height `k`, lines `(F c)^[ic] ⊤` (of `c` and `e`'s line holder),
predecessor line `(F p)^[ip] ⊤` with `c` below it; if the edge meet misses the hub, the line of `c` is flat. -/
theorem changeLine_flat_land {H k : ℕ} (hn : NoChain α (H + 1)) {p c e : α} {ip ic ie : ℕ}
    (hc : height H c = k) (he : height H e = k)
    (hL : height H ((F c)^[ic] (⊤ : α)) = k + 1) (hLp : height H ((F p)^[ip] (⊤ : α)) = k + 1)
    (hLe : height H ((F e)^[ie] (⊤ : α)) = k + 1)
    (hcL : c ≤ (F c)^[ic] (⊤ : α)) (hcLp : c ≤ (F p)^[ip] (⊤ : α)) (heL : e ≤ (F c)^[ic] (⊤ : α))
    (heLe : e ≤ (F e)^[ie] (⊤ : α))
    (hpL : (F p)^[ip] (⊤ : α) ≠ (F c)^[ic] (⊤ : α)) (heL' : (F e)^[ie] (⊤ : α) ≠ (F c)^[ic] (⊤ : α))
    (hmiss : c ⊓ e ⊓ F ⊥ (⊤ : α) = ⊥) :
    F ⊥ ((F c)^[ic] (⊤ : α)) = ⊥ := by
  have hpre : F ⊥ ((F c)^[ic] (⊤ : α)) ≤ (F c)^[ic] (⊤ : α) := by
    have h1 := rowIter_succ_le (F := F) (x := c) (s := ⊤) le_top ic
    rw [Function.iterate_succ_apply'] at h1
    exact ((F.mono bot_le) _).trans h1
  have h := changeLine_flat (F := F) hn hc he hL hLp hLe hcL hcLp heL heLe hpL heL' hpre
    (fun A hA => land_capture_row bot_le le_rfl hA) (fun A hA => land_capture_row bot_le le_rfl hA)
    (fun A hA => land_capture_row bot_le le_rfl hA)
  rw [hmiss] at h
  exact le_bot_iff.1 h

/-- **A full change line is a bridge line** (TraceResChange ⟹ ResLine on that edge). -/
theorem bridgeLine_of_changeLine_full {H k : ℕ} (hn : NoChain α (H + 1)) {p c e : α} {ip ic ie : ℕ}
    (hc : height H c = k) (he : height H e = k)
    (hL : height H ((F c)^[ic] (⊤ : α)) = k + 1) (hLp : height H ((F p)^[ip] (⊤ : α)) = k + 1)
    (hLe : height H ((F e)^[ie] (⊤ : α)) = k + 1)
    (hcL : c ≤ (F c)^[ic] (⊤ : α)) (hcLp : c ≤ (F p)^[ip] (⊤ : α)) (heL : e ≤ (F c)^[ic] (⊤ : α))
    (heLe : e ≤ (F e)^[ie] (⊤ : α))
    (hpL : (F p)^[ip] (⊤ : α) ≠ (F c)^[ic] (⊤ : α)) (heL' : (F e)^[ie] (⊤ : α) ≠ (F c)^[ic] (⊤ : α))
    (hmiss : c ⊓ e ⊓ F ⊥ (⊤ : α) = ⊥) (hfull : F ((F c)^[ic] (⊤ : α)) ⊤ = ⊤) :
    F ⊥ ((F c)^[ic] (⊤ : α)) = ⊥ ∧ F ((F c)^[ic] (⊤ : α)) ⊤ = ⊤ :=
  ⟨changeLine_flat_land hn hc he hL hLp hLe hcL hcLp heL heLe hpL heL' hmiss, hfull⟩

/-- **A trace-meet edge lands below the hub descent at any `F u`-prefixed bound** (`edge_le_hubImage` with `T` for
`⊤`). At an edge `p → c` whose meet contains `t` of height `k − 1` with `t ≤ u = F ⊥ ⊤` and HT at `t` above the line of
`p`, every `F u`-prefixed `T` above both lines has `c ≤ F t T ⊔ t ≤ F u T ⊔ u`. -/
theorem edge_le_hubDesc {H k : ℕ} (hn : NoChain α (H + 1)) {t p c T : α} {ip ic : ℕ}
    (hht : ∀ B, k + 1 < height H B → (F p)^[ip] (⊤ : α) ≤ B → ¬ F t B ≤ t)
    (htp : t ≤ p) (htc : t ≤ c) (hp : height H ((F p)^[ip] (⊤ : α)) = k + 1)
    (hcL : height H ((F c)^[ic] (⊤ : α)) ≤ k + 1) (hc : height H c = k)
    (hcp : c ≤ (F p)^[ip] (⊤ : α)) (hcc : c ≤ (F c)^[ic] (⊤ : α))
    (hne : ¬ (F c)^[ic] (⊤ : α) ≤ (F p)^[ip] (⊤ : α))
    (ht : height H t + 1 = k) (htu : t ≤ F ⊥ (⊤ : α))
    (hTp : (F p)^[ip] (⊤ : α) ≤ T) (hTc : (F c)^[ic] (⊤ : α) ≤ T) (hTu : F (F ⊥ (⊤ : α)) T ≤ T) :
    c ≤ F t T ⊔ t ∧ c ≤ F (F ⊥ (⊤ : α)) T ⊔ F ⊥ (⊤ : α) := by
  have hTt : F t T ≤ T := ((F.mono htu) T).trans hTu
  have h1 : c ≤ F t T ⊔ t :=
    hingeK hn ht hht (fun _ hA => land_capture_row htp le_rfl hA) (fun _ hA => land_capture_row htc le_rfl hA)
      hp hcL hc htc hcp hcc hne hTp hTc hTt
  exact ⟨h1, h1.trans (sup_le_sup ((F.mono htu) T) htu)⟩

/-- **FullU from RowsW and HubPrefixTop.** `S` a set of rows with line map `L`, every line the join of its row and an
`S`-successor (`line_eq_sup`). If every row lies below `W = F u ⊤` (`u = F ⊥ ⊤`) and every `F u`-prefixed upper bound
of the lines is `⊤`, then `F u ⊤ = ⊤`. (`W` is `F u`-prefixed: `F u W ≤ F u ⊤ = W`.) -/
theorem fullU_of_rowsW_hubPrefixTop (S : Set α) (L : α → α)
    (hline : ∀ c ∈ S, ∃ e ∈ S, L c = c ⊔ e)
    (hrow : ∀ c ∈ S, c ≤ F (F ⊥ (⊤ : α)) ⊤)
    (hPT : ∀ T, (∀ c ∈ S, L c ≤ T) → F (F ⊥ (⊤ : α)) T ≤ T → T = ⊤) :
    F (F ⊥ (⊤ : α)) ⊤ = ⊤ := by
  apply hPT
  · intro c hc
    obtain ⟨e, he, hL⟩ := hline c hc
    rw [hL]; exact sup_le (hrow c hc) (hrow e he)
  · exact (F (F ⊥ (⊤ : α))).mono le_top

/-- JoinTop (every upper bound of the lines is `⊤`) gives HubPrefixTop. -/
theorem hubPrefixTop_of_joinTop (S : Set α) (L : α → α) (hJT : ∀ T, (∀ c ∈ S, L c ≤ T) → T = ⊤) :
    ∀ T, (∀ c ∈ S, L c ≤ T) → F (F ⊥ (⊤ : α)) T ≤ T → T = ⊤ :=
  fun T hT _ => hJT T hT

/-- **FullU in the certified case, from HubPrefixTop.** Landings `L c = (F c)^[idx c] ⊤` of height `k + 1`. Every row
of `S` either lies below `W = F u ⊤` (`u = F ⊥ ⊤`) or is *certified*: it has an in-edge from some `p` (any element with a landing of
height `k + 1` above `c`, different from `c`'s) and a trace atom `t ≤ p ⊓ c ⊓ u` of height `k − 1` with HT at `t` above
`p`'s landing. With HubPrefixTop, `F u ⊤ = ⊤`. (Rows at trace changes with no certified in-edge are exactly what this
leaves open: under trace HT an uncertified row has only change in-edges, `c ⊓ p ⊓ u = ⊥`, so the open input is
ChangeRowW, a change-edge target lies below `W`; `changeLine_flat_land` makes the source line of such an edge flat.) -/
theorem fullU_of_certified {H k : ℕ} (hn : NoChain α (H + 1)) (idx : α → ℕ) (S : Set α)
    (hk : ∀ c ∈ S, height H c = k) (hlow : ∀ c ∈ S, height H ((F c)^[idx c] (⊤ : α)) ≤ k + 1)
    (hself : ∀ c ∈ S, c ≤ (F c)^[idx c] (⊤ : α))
    (hline : ∀ c ∈ S, ∃ e ∈ S, (F c)^[idx c] (⊤ : α) = c ⊔ e)
    (hcert : ∀ c ∈ S, c ≤ F (F ⊥ (⊤ : α)) ⊤ ∨ ∃ p : α, ∃ ip : ℕ, ∃ t : α,
      height H ((F p)^[ip] (⊤ : α)) = k + 1 ∧ c ≤ (F p)^[ip] (⊤ : α) ∧
      ¬ (F c)^[idx c] (⊤ : α) ≤ (F p)^[ip] (⊤ : α) ∧ t ≤ p ∧ t ≤ c ∧ t ≤ F ⊥ (⊤ : α) ∧ height H t + 1 = k ∧
      ∀ B, k + 1 < height H B → (F p)^[ip] (⊤ : α) ≤ B → ¬ F t B ≤ t)
    (hPT : ∀ T, (∀ c ∈ S, (F c)^[idx c] (⊤ : α) ≤ T) → F (F ⊥ (⊤ : α)) T ≤ T → T = ⊤) :
    F (F ⊥ (⊤ : α)) ⊤ = ⊤ := by
  refine fullU_of_rowsW_hubPrefixTop S (fun c => (F c)^[idx c] (⊤ : α)) hline ?_ hPT
  intro c hc
  rcases hcert c hc with hcu | ⟨p, ip, t, hp, hcp, hne, htp, htc, htu, ht, hht⟩
  · exact hcu
  · exact (edge_le_hubImage hn hht htp htc hp (hlow c hc) (hk c hc) hcp (hself c hc) hne ht htu).2

end Mordor.OrbitHeight

#print axioms Mordor.OrbitHeight.changeLine_flat
#print axioms Mordor.OrbitHeight.changeLine_flat_land
#print axioms Mordor.OrbitHeight.bridgeLine_of_changeLine_full
#print axioms Mordor.OrbitHeight.edge_le_hubDesc
#print axioms Mordor.OrbitHeight.fullU_of_rowsW_hubPrefixTop
#print axioms Mordor.OrbitHeight.hubPrefixTop_of_joinTop
#print axioms Mordor.OrbitHeight.fullU_of_certified
