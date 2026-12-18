# Brief run 49 (brief377): the cycle acts through fixed points, not places

## 1. Repository and pin

kaol/mordor at `/home/user/mordor`, commit `6983e1e` ("§34.3z³⁷⁶: frontier and experiments README"), confirmed with
`git -C /home/user/mordor log --oneline -1`. No tracked file was edited. Everything written by this brief is under
`experiments/amalgamation/brief377/`:

- `brief.md` (this file)
- `Brief377.lean` (19 theorems, compiles under `lake env lean`; `runs/lean_check.txt`)
- `Brief377Wlog.lean` (6 theorems: the residue may assume b ⊤ = ⊤; `runs/lean_check_wlog.txt`)
- `probes/`: `anat377.py`, `bankreplay377.py`, `pointer377.py`, `vrf377.py` (independent brute force),
  `ej377.py` (copy of `brief375/probes/ej375.py` with five new world flags), and the dumps `ej377_*.json`
- `runs/`: the outputs of every run (r1a–r1d, r2–r5, the mutant checks r2m and r4m, and `lean_check.txt`)
- `cex/`: `b377_chain_gap_k2.json` (hand-built model, statement below), plus the calibrated-mutant models
  `b377_mutant_BCN_k2_c7_18.json`, `b377_mutant_BCN_k2_c718_14.json` and `b377_mutant_BCN_k3_o11.json`, each re-checked
  by `vrf377.py`

## 2. Mission

Stop naming where the bridge sits. Use the cycle only through the two global fixed-point identities on the derived
maps, μa = ⊥ (a ⊥ = ⊥) and νb = ⊤ (b ⊤ = ⊤). The first is forced at k = 2 and automatic in the residue; the second is
proved here to be free in the residue, and conjectured (and probed) to be forced by every cycle. Under both identities,
⊤ ∈ R_2 is exactly "some bridge exists", so the forced bridge becomes an existence statement about the set
Φ_⊥ ∩ a⁻¹(⊤), not a place.

## 3. Frontier

### 3.1 Definitions (restated; checked against `docs/frontier.md` §1 and Lean source)

- L is a complete lattice with `NoChain α (H+1)`; h = `height H`, h ⊥ = 0. F : α →o α →o α. a x = gfp of row x
  (`row_a`, `le_a`), b y = lfp of column y (`col_b`, `b_le`) (Derived.lean).
- Stages: R_0 = ↓⊥, R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j)) (`Rk`). `mem_succ_iff` (SideEntry.lean) gives three ways into
  R_{j+1}: lying in R_j, lying below a x for some x ∈ R_j, or having b w ∈ R_j.
- Level k ≥ 2. A column B is high when h B ≥ k + 2. The landing λ_q is the first point of height ≤ k + 1 on the descent
  (F q)^i ⊤.
- Cycle: a directed cycle among height-k rows q < λ_q (any stage), with an edge c → e iff e ≠ c, e ≤ λ_c and
  λ_e ≠ λ_c. Tester columns are NCCr (ej lineage) and CY (cc lineage).
- HT at s: no high B with F(s, B) ≤ s. HU_j (`HU F H k j`, StageNB.lean): HT at every s with h s ≤ j, but only at
  high B ≥ s. TK_j (`TK`, StageHinge.lean): HT on R_j at every high column.
- Bridge: r with F(⊥, r) = ⊥ and F(r, ⊤) = ⊤. A point r is flat over t when F(t, r) ≤ t, and full when F(r, ⊤) = ⊤.
  Φ_t is the set of points flat over t.
- New names used in this brief:
  - **DualAB(k)**: under HU_{k−1}, every cycle forces b ⊤ = ⊤. Equivalently, no x < ⊤ has F(x, ⊤) ≤ x.
  - **TopBandA(k)**: HU_{k−1} together with "no full row in R_{k−1}" excludes cycles.
  - **BridgeAny(2)**: HU_1 together with "no bridge" excludes cycles (the frontier's name).
  - **p**: the last nonzero point of row ⊥'s descent, i.e. the p with F(⊥, p) = ⊥ on (F ⊥)^i ⊤.

### 3.2 Established results used (each checked at source)

- TopEntry.lean:
  - `tight_succ_iff`
  - `top_mem_succ_iff_of_tk`: under TK_j, ⊤ enters R_{j+1} only through a full row of R_j. TK_j is used there only
    to rule out the R_j route and the b-route.
  - `top_mem_two_of_bridge`, `noBridge_of_top_not_mem`, `noBridge_of_topBandK_hyp`
  - `topBandK_hyp_of_world`, `topBandK_hyp_of_topBandW_hyp`, `top_not_mem_iff_noFull_of_tk`
  - `top_mem_of_meetFlatFull`, `top_mem_k_of_meetFlatFull`, `noFlatFull_cycle_world`, `line_prefixed`
  - `c1World_of_topBandK`
- HUCycle.lean: `hu_of_world`, `noCycleK_cover_hu`, `noTriangleK_hu`, `cycle_above`, `cycle_above_aBot`,
  `edgeTarget_above`, `aBot_le_desc`, `top_mem_of_flatFull`, `land_eq_sup_of_not_le`, `botDesc_lowStep`,
  `cycle_above_botDesc`.
- StageHinge.lean: `top_not_mem_of_tk`, `meet_diagPre`, `flatLine_mem`, `tk_iff_bstage`, `htUp_of_tk`.
- TightCycle.lean: `hingeK_gen` and `noCycleK_world`. `hingeK_gen` takes any T above both lines whose two
  T-capture hypotheses hold; it is applied at T = ⊤ below.
- StageNB.lean:
  - `HU`, `nb_of_ohBelow`
  - `ohAt_of_nbTop`: given OHAt below H, OHAt H needs only lattices with b ⊤ = ⊤.
- HeightInduction.lean:
  - `top_mem_of_b_top`: b ⊤ ≠ ⊤ gives ⊤ ∈ R_H, from OHAt below H.
  - `top_mem_reduction`, `diagGood_of_lower`
- DiagBackGood.lean: `backGood1At_all_of_diagFree`, `cutMaps_all_of_diagFree`, `backGood1At_of_diag`,
  `topGood_of_backGood1_below`, `backGood1At_zero`, `DiagFree`, `BackGood1At`; EnvViolProof.lean: `backGood1_one_all`.
- IntervalOrbit.lean: `restr`, `restr_a_le`, `b_le_restr`, `diagPreInv`, `diagPostInv`, `diag_pre_mem`.
- HeightInduction.lean: `noChain_Icc_bot`, `noChain_Icc_top`, `height_lt_of_ne_top`, `noChain_mono`.
- LateParent.lean: `cutMaps_of_restartGood`, `restartGood_of_backGood1`. Cut.lean: `CutMaps`, `IsDown`.
- TightPoly.lean: `land_capture_row`.

### 3.3 Exact open targets

- **BridgeExtraction** (frontier §8). From a minimal cycle under HU_{k−1} with meet t, produce r with F(t, r) ≤ t and
  F(r, ⊤) = ⊤.
- At k = 2 the meet is ⊥ (depth 1 is excluded by `noCycleK_cover_hu`), and the target is BridgeAny(2). On #18,
  TopBandK(2) holds with power in two encodings (§34.3z³⁷⁵). Every named place for the bridge is refuted
  (§34.3z³⁷⁶, s376_*).
- New (this brief, proved): the residue hypothesis of `cutMaps_all_of_diagFree` is needed only for maps with
  b ⊤ = ⊤ (`cutMaps_all_of_diagFree_bTop`). In the residue a ⊥ = ⊥ is automatic (`a_bot_of_diagFree`). So every C1
  statement may be proved in the **bi-fixed world** (a ⊥ = ⊥, b ⊤ = ⊤). There, ⊤ ∈ R_k ⟺ some full row in R_{k−1}
  (`top_mem_iff_full_of_bTop`), and at k = 2, ⊤ ∈ R_2 ⟺ ∃ bridge (`top_mem_two_iff_bridge`). BridgeExtraction at
  k = 2 is exactly: in the bi-fixed world, a cycle under HU_1 makes Φ_⊥ ∩ a⁻¹(⊤) nonempty.

## 4. Failure signature (recomputed from frontier §4)

**Every refuted route names one witness and argues from it.** The witness has been:

- a lower element where HT holds (the meet, the edge meets, one triple, one join), §34.3z³⁵³–³⁷⁴;
- a column set the hinge sees (LineGap, FlatLineGap), §34.3z³⁷⁴;
- a place relative to the cycle where the bridge must sit (a line; below a line; above a row), §34.3z³⁷⁶.

The samples below add one more instance, which the brief uses as its control. Even a witness produced by an
operator, if it is one named point, is not uniform in k:

- D = F(t, T) ⊔ t, with T the least F_t-prefixed element above all lines, equals F(⊥, ⊤) on all 19 banked HU cycle
  models.
- It is a bridge in 10/10 models at k = 2, but in only 5/9 at k = 3 (`runs/r1c_pointer_samples.txt`).
- p is likewise full in 10/10 at k = 2 and 5/9 at k = 3 (`runs/r1b_bankreplay.txt`).

These are samples, not evidence. The exact run r3 then settled the question at k = 2 itself. On #18 it found a cycle
under HU_1 (shortest cycle of length 7) in which row ⊥ descends in three steps, ⊤ → 38 → 6 → ⊥
(`cex/b377_limitwitness_k2_c7_18.json`, checked by `vrf377.py`). In that model both canonical limit points fail:
- p = 6 is flat but not full;
- the last non-top point of column ⊤'s ascent (⊥ → 38 → ⊤) is u = 38, which is full but not flat;
- F(⊥, ⊤) = 38 is not a bridge.
Bridges exist there (`runs/r3p_anatomy.txt`), at heights 2 and 3, but none is a canonical point. So a witness fails as
soon as the descent length has room, even one produced by an operator. What survives is existence.

**Inversion.** Use the cycle only through identities about the whole maps a and b. A cycle forces a ⊥ = ⊥ at k = 2
(proved below). The residue may assume b ⊤ = ⊤ outright (proved below), and the lead conjectures that a cycle
forces it anyway.

Under both identities, the a-route is the only way for ⊤ to enter. ⊤ ∈ R_2 ⟺ ∃ bridge, so the bridge becomes the
nonemptiness of one set, Φ_⊥ ∩ a⁻¹(⊤). The bridge condition is self-dual under the transpose: (x, y) ↦ F(y, x) on
L^op swaps a ↔ b and ⊥ ↔ ⊤. The two identities are the dual pair that makes the reduction symmetric.

## 5. Ladder audit

Each surviving rung is re-derived below from the lemmas it cites. New lemmas are in `Brief377.lean`
(namespace `Mordor.OrbitHeight`). The compile exits 0, and every theorem prints axioms ⊆ {propext, Classical.choice,
Quot.sound} (`runs/lean_check.txt`).

1. **AB is not a MaxDepth consequence at k = 2; it is forced directly** (frontier §3 lists "AB(k): a cycle forces
   a ⊥ = ⊥" under MaxDepth).
   - `rows_above_aBot`: every row of a cycle lies above a ⊥, via `edgeTarget_above` and `aBot_le_desc`.
   - `aBot_height_of_cycle_hu`: under HU_{k−1}, a cycle forces h(a ⊥) + 2 ≤ k. If h(a ⊥) ≥ k − 1, pick s ≤ a ⊥ of
     height k − 1 (`exists_le_height_eq`); then `noCycleK_cover_hu` applies.
   - `aBot_eq_bot_of_cycle_hu2`: at k = 2, a ⊥ = ⊥ with no MaxDepth hypothesis.
   - AB at k = 2 is therefore a theorem, not a rung.
2. **The §8 reduction, made exact.**
   - `mem_one_iff_flat_of_aBot`: with a ⊥ = ⊥, R_1 = Φ_⊥.
   - `top_mem_two_iff_of_aBot`: ⊤ ∈ R_2 ⟺ F(⊥, ⊤) = ⊥ ∨ (∃ bridge) ∨ F(⊥, b ⊤) = ⊥.
   - The frontier's "⊤ ∈ R_2 ⟺ Φ_⊥ has a full point or b ⊤ ∈ Φ_⊥" omits the first disjunct (⊤ ∈ R_1). That
     disjunct is excluded by HT at ⊥ (h ⊤ ≥ k + 2), so the frontier statement is right in the world but not as
     written.
3. **"TopBandK(2) = BridgeAny(2)" needs a hypothesis the frontier does not state.**
   - Proved: BridgeAny(2) ⟹ TopBandK(2) (`noBridge_of_topBandK_hyp`).
   - The converse needs ⊤ ∈ R_2 ⟹ ∃ bridge. That is false in general: the third disjunct above (the b-route,
     b ⊤ ∈ Φ_⊥) is the gap.
   - `top_mem_two_iff_bridge` (a ⊥ = ⊥, b ⊤ = ⊤, F ⊥ ⊤ ≠ ⊥ ⟹ (⊤ ∈ R_2 ⟺ ∃ bridge)) and `topBandK2_iff_bridge` close
     the gap exactly under DualAB(2). So the frontier's "=" is "=, modulo DualAB(2)", which is the lead.
4. **TK in `top_mem_succ_iff_of_tk` is used only to close two routes.** The lemma's proof uses TK_j only to exclude
   ⊤ ∈ R_j and b ⊤ ∈ R_j (`top_not_mem_of_tk`).
   - `top_mem_succ_iff_of_bTop` replaces TK_j by b ⊤ = ⊤ for the b-route: ⊤ ∈ R_{j+1} ⟺ ⊤ ∈ R_j ∨ some full row of R_j.
   - `top_mem_iff_full_of_bTop`: ⊤ ∈ R_{j+1} ⟺ some full row in R_j.
   - So under b ⊤ = ⊤, TopBandK(k) is TopBandA(k). The ladder lacks the rung TopBandA(k), with TopBandA ⟹ TopBandK
     unconditional (a full row r ∈ R_{k−1} gives ⊤ ≤ a r, so ⊤ ∈ R_k) and the converse under DualAB(k).
5. **b ⊤ = ⊤ is free in the residue (proved, `Brief377Wlog.lean`, compile exit 0, standard axioms,
   `runs/lean_check_wlog.txt`).**
   - `ohAt_of_nbTop` already proves, for the OHAt target, that only lattices with b ⊤ = ⊤ need treatment. The case
     b ⊤ ≠ ⊤ is `top_mem_of_b_top`.
   - The programme's chain to CutMaps is `cutMaps_all_of_diagFree`. There, `backGood1At_all_of_diagFree` applies the
     residue hypothesis `hres` only to (i) the same G (DiagBackGood.lean line 161) and (ii) maps `restr (diagPostInv hd)`
     on [r, ⊤] with r ≤ F r r (line 166).
   - `restr_post_bTop`: the maps in (ii) inherit b ⊤ = ⊤ (from `b_le_restr`).
   - `backGood1At_all_of_diagFree_bTop`: the same induction, with `hres` needed only when b G ⊤ = ⊤.
   - `mem_of_cut_diagPre`: a nonempty down-set closed under a and b-preimages contains every diagonal pre-fixed c
     whose interval map on [⊥, c] satisfies Cut (from `restr_a_le`, `b_le_restr`).
   - `cutMaps_of_bTop_restr`: Cut on [⊥, b ⊤] gives Cut for F (b ⊤ ∈ D, then ⊤ ∈ D by b-preimage).
   - `cutMaps_all_of_diagFree_bTop`:
     ```
     (∀ H β G k, NoChain β (H+1) → 2 ≤ k → b G ⊤ = ⊤ → DiagFree G H k → ¬ (R_k tight) → BackGood1At G H k)
       → ∀ H β [WellFoundedLT β], NoChain β (H+1) → ∀ G, CutMaps G
     ```
     By induction on H: if b ⊤ ≠ ⊤, then [⊥, b ⊤] has edge-height h(b ⊤) < H (`noChain_Icc_bot`,
     `height_lt_of_ne_top`).
   - Consequence: ResGood(k), C2, C1(world) and every rung below them may assume b ⊤ = ⊤. DualAB is a free world
     hypothesis, not a lemma owed. The b-route for ⊤ is closed in the world, and TopBandK(k) may be replaced by
     TopBandA(k) there (`top_mem_iff_full_of_bTop`).
   - This reverses part of a set-aside choice. "NB as a separate rung" was set aside because NB below k is OHAt below
     k (`nb_of_ohBelow`). NB at ⊤ is a different statement: it is this WLOG, and it is now available on the CutMaps
     chain too.
   - Not threaded: a ⊥ = ⊥ and "no diagonal fixed point except ⊥, ⊤" are WLOG for OHAt (`top_mem_reduction`) and, on
     paper, for CutMaps at the top level. They are not inherited by the restr maps of (ii), so they cannot be added
     to `hres` the same way. a ⊥ = ⊥ is automatic in the residue anyway (`a_bot_of_diagFree`).
6. **Pointless or dead proved rungs (for this frontier).**
   - `hu_topOut_of_tk` and `th_of_topOut` place TopBand(2) and TopBandH(2), both refuted at k = 2 (s374_edgegap_hu1).
     They matter only at k ≥ 3.
   - `noBridgeK_of_th` is untestable at k ≥ 4 (frontier §3).
   - `c1World_of_topBandK` is `topBandK_hyp_of_world` plus application, i.e. a wrapper.
   - The PointerCycle route (least prefixed T, D = F(t, T) ⊔ t) survives only as `hingeK_gen` at T = ⊤:
     `row_meets_topDesc` shows every cycle row c has ψ with t < ψ ≤ c and ψ ≤ F(t, ⊤) ⊔ t. At k = 2, every cycle row
     shares a nonzero point with F(⊥, ⊤). In all 19 banked models T = ⊤, so nothing smaller than ⊤ is ever available.
7. **Surviving rungs re-derived.** TopBandK ⟹ TopBandW (`topBandK_hyp_of_topBandW_hyp`) ⟹ C1(world) (`hu_of_world`)
   checks out at source.
   - MeetFlatFull(k) ⟹ TopBandK: `top_mem_k_of_meetFlatFull`, depth ≥ 2 from `noCycleK_cover_hu`.
   - MeetFlatFull(k) ⟹ C1(world) directly: `noFlatFull_cycle_world`.
   - At k = 2, MeetFlatFull(2) ⟺ BridgeAny(2) restricted to cycles, because the meet is ⊥.

## 6. Reuse

- `Brief377.lean` (this brief):
  - `exists_le_height_eq`, `eq_bot_of_height_zero`
  - `rows_above_aBot`, `aBot_height_of_cycle_hu`, `aBot_eq_bot_of_cycle_hu2`
  - `b_eq_bot_iff`, `a_eq_top_iff`
  - `mem_one_iff_flat_of_aBot`, `top_mem_two_iff_of_aBot`
  - `top_mem_succ_iff_of_bTop`, `top_mem_iff_full_of_bTop`
  - `top_mem_two_iff_bridge`, `topBandK2_iff_bridge`
  - `desc_le_bTop`, `edge_below_bTop`
  - `top_mem_two_of_botDescFull`, `row_meets_topDesc`
  - `prefixed_bTop`, `prefixed_topDesc_sup`
- `Brief377Wlog.lean` (this brief): `mem_of_cut_diagPre`, `bTop_diagPre`, `cutMaps_of_bTop_restr`, `restr_post_bTop`,
  `backGood1At_all_of_diagFree_bTop`, `cutMaps_all_of_diagFree_bTop`.
- TopEntry.lean: `top_mem_succ_iff_of_tk`, `top_mem_two_of_bridge`, `noBridge_of_topBandK_hyp`,
  `topBandK_hyp_of_world`, `top_mem_k_of_meetFlatFull`, `noFlatFull_cycle_world`, `line_prefixed`.
- HUCycle.lean: `noCycleK_cover_hu`, `edgeTarget_above`, `aBot_le_desc`, `botDesc_lowStep`, `cycle_above_aBot`.
- TightCycle.lean: `hingeK_gen`. TightPoly.lean: `land_capture_row`.
- StageNB.lean: `ohAt_of_nbTop`, `nb_of_ohBelow`. HeightInduction.lean: `top_mem_of_b_top`, `diagGood_of_lower`.
- DiagBackGood.lean: `backGood1At_all_of_diagFree`, `cutMaps_all_of_diagFree`, `backGood1At_of_diag`.
- Derived.lean: `row_a`, `col_b`, `le_a`, `b_le`. SideEntry.lean: `mem_succ_iff`.

## 7. Lead programme: the bi-fixed world (νb = ⊤ free, and forced by the cycle)

The lead has a proved half and a conjectural half. Both remove the b-route, so the bridge becomes the only entry for ⊤.

**(A) Proved normal form.** `cutMaps_all_of_diagFree_bTop` (audit item 5): the residue may assume b ⊤ = ⊤. With
`a_bot_of_diagFree`, every C1 statement may be proved in the bi-fixed world W(k) ∧ DiagFree(k) ∧ a ⊥ = ⊥ ∧ b ⊤ = ⊤.

**(B) Candidate lemma DualAB(k) (conjectural).** For k ≥ 2 and every L, F with OHAt below k: if HU_{k−1} holds and
there is a cycle of height-k rows (q < λ_q, edges as in 3.1), then b ⊤ = ⊤. Equivalently, no x < ⊤ satisfies
F(x, ⊤) ≤ x. (B) says that the bi-fixed world loses no cycle model: adding b ⊤ = ⊤ to a world changes nothing about
which cycles exist. So every exact result on file about cycles under HU (TopBandK(2) on #18 and #14, §34.3z³⁷⁵) holds
verbatim in the bi-fixed world.

**Conditional payoff (proved in Lean).**
- `top_mem_iff_full_of_bTop`: with b ⊤ = ⊤ (free by (A), or forced by (B)), ⊤ ∈ R_k ⟺ some full row lies in
  R_{k−1}. So TopBandK(k) ⟺ TopBandA(k), and the b-route of `mem_succ_iff` is closed for ⊤ at every stage.
- At k = 2, `aBot_eq_bot_of_cycle_hu2`, HT at ⊥ (F ⊥ ⊤ ≠ ⊥) and `topBandK2_iff_bridge` give TopBandK(2) ⟺
  BridgeAny(2). The frontier's "TopBandK(2) = BridgeAny(2)" becomes a theorem in the bi-fixed world.
- The forced bridge is exactly the nonemptiness of Φ_⊥ ∩ a⁻¹(⊤) = R_1 ∩ a⁻¹(⊤) (`mem_one_iff_flat_of_aBot`). No
  place for it is asserted.

**Placement.**
- (A) sits above C1(world). C1(world) ⟸ C1(bi-fixed world) via `cutMaps_all_of_diagFree_bTop`, on the CutMaps chain.
- (B) implies TopBandA(k) ⟺ TopBandK(k) without the WLOG, and TopBandA ⟹ TopBandK holds unconditionally.
- (B) is a statement about a cycle under HU only, and neither implies nor is implied by MeetFlatFull.

**Proof route for (B).** Let v = b ⊤ and suppose v < ⊤.
- HU at column ⊤ forces h v ≥ k: for h s ≤ k − 1, F(s, ⊤) ≰ s.
- `edge_below_bTop`: a cycle row c ≤ v has its landing ≤ v (`desc_le_bTop`, landing index ≥ 1), so all its
  successors are ≤ v. Hence a cycle lies wholly inside ↓v or wholly outside it.
- *Inside case.* v is F_t-prefixed above every line (`prefixed_bTop`). So v < ⊤ is a proper prefixed upper bound of
  the lines, which programme C (PrefixTop) forbids, and `hingeK_gen` applies at T = v. This case reduces to
  PrefixTop.
- *Disjoint case* (open): no cycle row is ≤ v. By (A) this case no longer matters for the main line. It matters only
  for (B) as a standalone statement.

**Decisive open step (for the programme).** BridgeExtraction in the bi-fixed world, i.e. TopBandA(k) under
a ⊥ = ⊥ ∧ b ⊤ = ⊤. At k = 2 it reads: HU_1 ∧ a ⊥ = ⊥ ∧ b ⊤ = ⊤ ∧ a cycle ⟹ some r with F(⊥, r) = ⊥ and F(r, ⊤) = ⊤.

The inversion suggests an operator form. Both Kleene chains start at F(⊥, ⊤):
- row ⊥'s descent ⊤ → F(⊥, ⊤) → … → ⊥ ends at a flat point p (the last nonzero term);
- column ⊤'s ascent ⊥ → F(⊥, ⊤) → … → ⊤ ends at a full point u (the last non-top term).

A bridge exists iff the down-set Φ_⊥ meets the up-set a⁻¹(⊤). The two canonical sufficient conditions are dual to
each other under the transpose: "p is full" and "u is flat". **Both fail at k = 2** in one exact model, r3
(`cex/b377_limitwitness_k2_c7_18.json`): p = 6 is not full, and u = 38 is not flat. So the open step has to be an
existence argument for Φ_⊥ ∩ a⁻¹(⊤). Two forms remain on file:
- a closure contrapositive: if Φ_⊥ has no full point, then Φ_⊥ ∪ {non-full points} closes up to a set that excludes
  the cycle's lines;
- a counting argument over the down-set and the up-set.
Neither is probed here.

**Testability class.** (A) is proved. (B) is finitely refutable: a cycle model with b ⊤ < ⊤.

**Hypothesis world.** HU_{k−1} plus a cycle: inhabited on #18 (10 banked k = 2 models) and at k = 3 on #11 and #18
(9 banked models). It is not vacuous, so no relaxation is needed.

**Counterexample anatomy for (B).**
- A cycle under HU_{k−1} with v = b ⊤ < ⊤ of height ≥ k, so v lies below some coatom, and the cycle disjoint from ↓v.
- Room dimensions: the number of coatoms of ⊤ (more coatoms give more candidates for v; #18 has 6, #11 has 6); width
  (#18 w 18, closure 7 18 10 20 #14 w 21); level k (2 and 3).
- Calibrated mutant BCN, "every coatom w has b w = ⊤": the coatom relative of DualAB (b ⊤ = ⊤ is "b w = ⊤ at w = ⊤";
  the mutant moves the column one cover down). It fails by exact search on #18, #14 and #11 (r2, r5, r4), each failing
  model verified by `vrf377.py` (`runs/r2m_mutant_check.txt`, `runs/r5m_mutant_check.txt`, `runs/r4m_mutant_check.txt`).

**Mode.** Signature inversion (a global fixed point in place of a named element), plus a set-aside reversal (NB at ⊤).

**Limit.** Neither (A) nor (B) produces a bridge.
- `cex/b377_chain_gap_k2.json` is a 6-element chain, k = 2. `vrf377.py` checks it (`runs/r1d_chain_gap_check.txt`):
  HU_1, TK_0..2, a ⊥ = ⊥, b ⊤ = ⊤, st(⊤) = 3, no bridge, no cycle.
- So "HU_1 ∧ μa = ⊥ ∧ νb = ⊤ ⟹ bridge" is false without a cycle. The cycle must still be used for the bridge
  itself.

**Probes (lead: r2, r4, r5).** See §9 for the report lines.

## 8. Other programmes

### 8.1 Programme B: LimitWitness(2), the canonical-witness control (REFUTED)

**Candidate.** k = 2, HU_1 and a cycle ⟹ p is full. Here p is the last nonzero point of row ⊥'s descent; it exists
because a cycle forces a ⊥ = ⊥ and row ⊥ reaches ⊥ (`botDesc_lowStep`).

**Payoff (proved).** `top_mem_two_of_botDescFull`: if every nonzero descent point p of row ⊥ with F ⊥ p = ⊥ is full,
then ⊤ ∈ R_2. Such a p is itself a bridge.

**Placement.** LimitWitness(2) ⟹ BridgeAny(2) on cycles ⟹ TopBandK(2). The bridge it names comes from an operator
limit (row ⊥'s Kleene descent from ⊤), not from a place relative to the cycle.

**Verdict: refuted at k = 2 by exact search (r3).**
- Closure 7 14 10 20 #18, variant HU1+AB0+PNF, NCCr: SAT in 3751 s.
- The model is `cex/b377_limitwitness_k2_c7_18.json` (NCCr entry). `vrf377.py` re-checks it independently
  (`runs/r3p_refutation_check.txt`): HU_1, a ⊥ = ⊥, b ⊤ = ⊤, a core of 9 rows, shortest cycle of length 7, meet ⊥,
  row ⊥ descent [62, 38, 6, 0] with heights [7, 3, 1, 0], p = 6 not full, st(⊤) = 2.
- Anatomy (`runs/r3p_anatomy.txt`): the descent has length 3, the room dimension no banked model reached. The dual
  candidate (u = 38, the end of column ⊤'s ascent, is flat) fails in the same model, and F(⊥, ⊤) is not a bridge.
- The k = 3 analogue was already refuted by the bank (s362_upband_k3_h6, s362_upband_k3_h7, s364_hutk_k3_h7,
  s365_hutl_k3_h6, and `cex/b377_mutant_BCN_k3_o11.json`).
- Mutant Q (PNR) was stopped unrun once P was refuted; it is not needed for a refutation.
- Mode: signature inversion, limit form. It reverts to a single witness, and that is what refutes it.

### 8.2 Programme C: PrefixTop(k), operator from the whole cycle

**Candidate (conjectural).** For a cycle under HU_{k−1} with meet t, the least F_t-prefixed element above all lines
is ⊤. Equivalently, no x < ⊤ with x ≥ every line satisfies F(t, x) ≤ x.

**Payoff.**
- PrefixTop kills the inside case of DualAB (`prefixed_bTop`).
- With `hingeK_gen` at T = ⊤ it gives `row_meets_topDesc`, which is proved outright: every row meets F(t, ⊤) ⊔ t
  above t.
- `prefixed_topDesc_sup` gives T ≤ F(t, ⊤) ⊔ ⋁ lines, so PrefixTop says F(t, ⊤) ⊔ ⋁ lines = ⊤.

**Placement.** PrefixTop ∧ (disjoint case) ⟹ DualAB.

**Testability.** Finitely refutable.

**Status.** samples only (19/19 T = ⊤, `runs/r1c_pointer_samples.txt`). No calibrated mutant found: the per-edge
relative ("each edge's two lines have a proper common prefixed upper bound") would be the forall-form mutant, and
must be written as forbid-for-all to avoid the §34.3z³⁷⁶ trap. Not run exactly; the budget went to the lead.
**Silent.**

### 8.3 Programme D: the audit lemmas as normal forms

Items 1–5 of §5. Verdict class: `normal form` (proved).
- At k = 2, a ⊥ = ⊥ is a theorem.
- R_1 = Φ_⊥, and the exact §8 trichotomy holds.
- Under b ⊤ = ⊤, TopBandK = TopBandA; at k = 2, = BridgeAny.
- The residue may assume b ⊤ = ⊤ (`cutMaps_all_of_diagFree_bTop`).

Remaining formalization: carry b ⊤ = ⊤ into the statements of the world lemmas (`topBandK_hyp_of_world`,
`noFlatFull_cycle_world`) as an extra hypothesis, so the ladder below C1 reads in the bi-fixed world.

## 9. Probe scripts and report lines

**Encodings in words.**
- `ej377.py` is `ej375.py` (order lineage, rank-certified NCCr cycle column, explicit world flags) plus five flags.
  `check_spec` replays every flag on every SAT model, and the run aborts on a mismatch.
  - **AB0**: a ⊥ = ⊥, as ¬Q(0, u) for u ≠ 0.
  - **BTN** (the lead's negation): ∨_{x ≠ ⊤} pre(x, ⊤), i.e. some x < ⊤ with F(x, ⊤) ≤ x, i.e. b ⊤ ≠ ⊤.
  - **BCN** (the lead's mutant): ∨_{coatom w, x ≠ ⊤} pre(x, w), i.e. some coatom w has b w ≠ ⊤.
  - **PNF** (programme B's negation): for every descent step i and every u ≠ 0, ¬[d_i = u ∧ d_{i+1} = 0 ∧ F(u, ⊤) = ⊤],
    i.e. p is not full.
  - **PNR** (programme B's mutant, the RowBridge relative refuted in s376_rowbridge): p lies above no row of the
    NCCr set S. S is checked successor-closed in the replay, so the trap of §34.3z³⁷⁶ does not apply: S is the
    rank-certified cycle set itself.
- Columns are `vac` (no cycle asserted: shows the negated conclusion is satisfiable without a cycle) and `NCCr` (some
  cycle).
- SAT on V/P means the candidate is refuted on that instance. SAT on M/Q means the mutant fails as it should.
- `vrf377.py` is an independent brute force written from the statements. It recomputes monotonicity, a, b, R_j, HU_j,
  TK_j, st(⊤), bridges, b ⊤, b of coatoms, row ⊥'s descent, p, whether p is full, whether p lies above a core row,
  the core (largest successor-closed set), the shortest cycle, the meet and the lines.
- `bankreplay377.py`, `anat377.py` and `pointer377.py` are sample and bank tools. Their output is not evidence except
  for the exact bank replay, which is a replay on fixed models.

**Budget.** Five runs were used:
- r1: bank replay, samples, and the hand model, counted as one run;
- r2, r4, r5: the lead;
- r3: programme B.
r3 was stopped after its candidate was refuted. No background process is left.

**Run 1 (bank replay, samples, hand model).** Room: the bank's own coordinates (k 2–3, H 6–7, w ≤ 18, cores of 6–11
rows, row ⊥ descent of length 2 in every model). So the bank replay cannot see the descent-length dimension.
```
DualAB (b ⊤ = ⊤)     | bank replay, 19 banked HU cycle models (exact replay) | ∀ model: b ⊤ = ⊤
  k=2: 10/10 hold; k=3: 9/9 hold (the mutant BCN was not replayed on the bank; its failures are from r2/r4)
LimitWitness (p full)| bank replay (exact replay)                           | ∀ model: p full
  k=2: 10/10 hold; k=3: 5/9 hold -> k=3 analogue REFUTED by s362_upband_k3_h6/_h7, s364_hutk_k3_h7, s365_hutl_k3_h6
G3 (F ⊥ ⊤ bridge)    | bank replay | k=2 10/10, k=3 5/9 (same four models fail)
BYY (b y = y ∀ high y)| bank replay | 0/10, 0/9 (the per-column dual is false: DualAB is about ⊤ only)
Chain gap            | cex/b377_chain_gap_k2.json, vrf377 | HU_1 ∧ a⊥=⊥ ∧ b⊤=⊤ ∧ no cycle ∧ no bridge: model exists
```

**Run 2 (lead, k = 2, the frontier's room corpus).**
```
DualAB(2) | closure 7 14 10 20 #18 (exact) | V = HU1+BTN: SAT = a cycle under HU_1 with b ⊤ ≠ ⊤
  room: k 2, n 63, H 7, w 18, coatoms 6, cycle length unbounded | anatomy needs: cycle disjoint from ↓b⊤, b⊤ of height ≥ 2 below a coatom
  NCCr: hypothesis models: 10 banked (HU_1 + cycle) | candidate failures: 0 (unsat, 5380 s) | mutant (BCN) failures: SAT 1006 s (verified, cex/b377_mutant_BCN_k2_c7_18.json) -> holds with power (provisional)
  vac : V vac SAT (vrf377: b ⊤ = 58 ≠ ⊤ under HU_1 with no cycle, runs/r2_dump_check.txt), M vac SAT
```

**Run 3 (programme B, k = 2).**
```
LimitWitness(2) | closure 7 14 10 20 #18 (exact) | P = HU1+AB0+PNF: SAT = a cycle under HU_1 whose p is not full
  room: as r2; descent length of row ⊥ unconstrained (reached 3) | anatomy needs: p not full (row ⊥ dies late, or F(⊥,⊤) not full)
  NCCr: hypothesis models: 10 banked | candidate failures: SAT 3751 s (cex/b377_limitwitness_k2_c7_18.json, vrf377-verified) | mutant Q: stopped (not needed) -> REFUTED
  vac : P vac SAT (no cycle, row ⊥ descent of length 5, st(⊤) = 3, no bridge)
```

**Run 4 (lead, pushed one level: k = 3).**
```
DualAB(3) | closure 7 14 13 20 #11 (exact) | V = HU2+BTN: SAT = a cycle under HU_2 with b ⊤ ≠ ⊤
  room: k 3, n 61, H 6, w 17, coatoms 6, length unbounded
  NCCr: hypothesis models: 9 banked k=3 HU_2 cycles (#11, #18) | candidate failures: 0 (unsat, 384 s) | mutant (BCN) failures: SAT 133 s (verified, cex/b377_mutant_BCN_k3_o11.json) -> holds with power (provisional)
  vac : V vac SAT (vrf377: b ⊤ = 36 ≠ ⊤ under HU_2, no cycle, runs/r4_dump_check.txt), M vac SAT. So b ⊤ ≠ ⊤ is satisfiable under HU without a cycle: the cycle is what forbids it
```

**Run 5 (lead, pushed in width).**
```
DualAB(2) | closure 7 18 10 20 #14 (exact) | V = HU1+BTN: SAT = a cycle under HU_1 with b ⊤ ≠ ⊤
  room: k 2, w 21 (TopBand(2) mutant SAT there in §34.3z³⁷⁵)
  NCCr: hypothesis models: the TopBand(2) mutant run of §34.3z³⁷⁵ found HU_1 cycles here; this run's M model is one more (HU_1 + cycle, verified) | candidate failures: 0 (unsat, 6699 s) | mutant (BCN) failures: SAT 2072 s (verified, cex/b377_mutant_BCN_k2_c718_14.json: core of 14 rows, coatom 62 has b = 7) -> holds with power (pushed in width)
  vac : V vac SAT (vrf377: b ⊤ = 8 ≠ ⊤, no cycle, runs/r5_dump_check.txt), M vac SAT
```

## 10. Pushes owed

- DualAB: it held where proposed (k = 2, #18), and was pushed one step in level (k = 3, #11) and in width (w 21,
  #14). Cycle length and descent length were left free in every run; r3 shows descent length 3 is reachable on #18.
  Still owed:
  - height (all three corpora have H ≤ 7);
  - k = 3 on #18;
  - a second encoding (the cc lineage) on #18.
  For the main line DualAB is not needed (lead part A), so these pushes are low priority.
- LimitWitness(2): none (refuted). The worker should replay the banked model in the cc lineage as a second check.
- PrefixTop: everything (silent).

## 11. Already failed (do not repeat)

- Named places for the bridge at k = 2 (§34.3z³⁷⁶, s376_*): a line is a bridge, flat, or full; every line is flat or
  full; a bridge below a line; a bridge above a cycle row. Also CycleBridgeK(2) (s375_cyclebridgek_k2_c7_18).
- HT-at-one-element routes (§34.3z³⁵³–³⁷⁴): WideBase, MeetCycle, MCc, LMCc, EdgeGap, TripleGap and TripleExists,
  JoinGap, SingleJoin, LineGap2, LineGap and FlatLineGap, PeakSink, OnePeak.
- HU forms that allow ⊤ ∈ R_k at k = 2 (s374_edgegap_hu1): UpBandC1(2), GapTwo(2), TopBandH(2), TopBand(2). Full-HT
  StageC1(2), EdgeMCcK(2), LMCcK(2) (s374_stagec1).
- k = 3 bands: HT_3, HT_4, AH_3 alone; UpBandC1(3) (s362); HTK(3), TopStage(3) (s364); HU ∧ TB/TL (s365).
- Cuts and restriction (§34.3z³⁴⁸–³⁵⁰); choosing the certifying row (§34.3z³⁴⁶); extremal landings (§34.3z³⁵²).
- From this brief:
  - LimitWitness at k = 3 (four banked models; p of height 2, not full), and **at k = 2**
    (`cex/b377_limitwitness_k2_c7_18.json`: row ⊥ descent of length 3, p an atom that is not full).
  - The dual canonical point (the end of column ⊤'s ascent is flat) and "F(⊥, ⊤) is a bridge" at k = 2 (same model).
  - A single operator-produced point D = F(t, T) ⊔ t as the bridge at k = 3 (same four models; samples).
  - "μa = ⊥ ∧ νb = ⊤ under HU_1 gives a bridge" without the cycle (`cex/b377_chain_gap_k2.json`).

## 12. Hard constraints

- Sharpness boundary at k = 2 (§34.3z³⁷⁵): HU_1 ∧ ⊤ ∉ R_2 excludes cycles on #18 (two encodings), while
  HU_1 ∧ ⊤ ∉ R_1 does not. A statement that cannot tell R_1 from R_2 cannot succeed.
- Design rules (frontier §4):
  - a C1 proof must use an entry clause of `tight_succ_iff`;
  - a mutant of C1(world) must let ⊤ into R_k;
  - do not anchor at a top;
  - residue statements do not lift along the stage lift.
- Evidence: two encodings, a calibrated mutant, exact runs; samples are never evidence.

## 13. Formalization order

1. Audit lemmas (done, `Brief377.lean`, 19 theorems, standard axioms).
2. The WLOG (audit item 5): done, `Brief377Wlog.lean` (6 theorems, standard axioms). The worker should re-check it
   and move it next to `cutMaps_all_of_diagFree`.
3. Restate C1(world) and TopBandK in the bi-fixed world, i.e. add b ⊤ = ⊤ to `c1World_of_topBandK` and
   `noFlatFull_cycle_world`. Then the k = 2 target is BridgeAny(2) in the bi-fixed world
   (`topBandK2_iff_bridge` with `hbT` supplied by the world).
4. (LimitWitness(2) is refuted; `top_mem_two_of_botDescFull` stays as a conditional lemma.)
5. DualAB (B) only if wanted as a standalone statement: its inside case from PrefixTop (`prefixed_bTop` plus
   `hingeK_gen` at T = b ⊤).

No sorry, no new axioms, no native_decide or bv_decide.

## 14. Expected report

One verdict per programme:

| programme | expected verdict |
|---|---|
| Lead (A) bi-fixed world | `normal form` (proved: `cutMaps_all_of_diagFree_bTop`, `top_mem_iff_full_of_bTop`, `topBandK2_iff_bridge`) |
| Lead (B) DualAB(k) | `provisional`: held with power in one encoding on #18 (k = 2), #14 (w 21) and #11 (k = 3); height and the second encoding owed (§10). For the main line it `collapses onto (A)`, since (A) makes b ⊤ = ⊤ free |
| B LimitWitness(2) | `refuted` (k = 2, exact r3; k = 3 by the bank). Bank `cex/b377_limitwitness_k2_c7_18.json` |
| C PrefixTop | `untestable here` until a calibrated mutant exists; samples only |
| D audit | `normal form` (proved) |

## 15. Frontier corrections

1. **§8, the k = 2 reduction.** "⊤ ∈ R_2 ⟺ Φ_⊥ has a full point or b ⊤ ∈ Φ_⊥" holds only given F(⊥, ⊤) ≠ ⊥. The
   exact form (`top_mem_two_iff_of_aBot`) has a third disjunct, F(⊥, ⊤) = ⊥ (⊤ ∈ R_1). It also needs a ⊥ = ⊥, which a
   cycle under HU_1 forces (`aBot_eq_bot_of_cycle_hu2`).
2. **§3, the AB line.** AB is placed under MaxDepth. At k = 2 it holds under HU_1 for every cycle with no MaxDepth
   (`aBot_eq_bot_of_cycle_hu2`). In general h(a ⊥) ≤ k − 2 (`aBot_height_of_cycle_hu`). "vacuous in the residue"
   should read "automatic in the residue" (`a_bot_of_diagFree`).
3. **§3, "k=2: = BridgeAny(2)".** Only BridgeAny(2) ⟹ TopBandK(2) is proved. Equality holds under DualAB(2)
   (`topBandK2_iff_bridge`); without b ⊤ = ⊤ the b-route (b ⊤ ∈ Φ_⊥) is a gap.
4. **§3, missing rungs.**
   - TopBandA(k): HU_{k−1} ∧ no full row in R_{k−1} excludes cycles. TopBandA ⟹ TopBandK is unconditional; ⟸ holds
     under b ⊤ = ⊤ (`top_mem_iff_full_of_bTop`).
   - DualAB(k), with its probe status.
5. **§5 and §6, NB at ⊤.** The set-aside "NB as a separate rung" covers NB below k. NB at ⊤ is the WLOG b ⊤ = ⊤ of
   `ohAt_of_nbTop`, and it now also holds on the CutMaps chain (`cutMaps_all_of_diagFree_bTop`, brief377). Add to
   §2a and §3: the residue (hres, ResGood, C2, C1 in the world) may assume b ⊤ = ⊤.
6. **§2d, samples.** Add the sample anatomy of the 19 banked HU cycle models (samples only):
   - b ⊤ = ⊤ everywhere; row ⊥ dies in 2 steps;
   - the least F_t-prefixed element above the lines is ⊤; the meet is ⊥;
   - at k = 3, F(⊥, ⊤) is not full in 4/9 models;
   - (exact, not a sample) b of some coatom ≠ ⊤ in cycle models under HU_1 on #18 and under HU_2 on #11
     (`cex/b377_mutant_BCN_k2_c7_18.json`, `cex/b377_mutant_BCN_k3_o11.json`).
7. **§7, room vector.** Add "length of row ⊥'s descent" and "number of lower covers of ⊤".
   - Row ⊥'s descent never exceeds length 2 in any banked HU cycle model. #18 reaches 3 under exact search (r3).
   - #18 has 6 coatoms of heights 5 and 6, though its rank-6 width is 1.
   - Every statement naming a point on row ⊥'s descent must be run with that dimension free.
8. **§2c and the bank.** New refutation: LimitWitness(2), the dual endpoint, and "F(⊥, ⊤) is a bridge", all at k = 2
   in `cex/b377_limitwitness_k2_c7_18.json` (closure 7 14 10 20 #18; length 7; descent length 3). Bank it as
   s377_limitwitness_k2_c7_18. Its shortest cycle has length 7. The frontier's HU_1 counterexamples at k = 2 are
   length 6 (§34.3z³⁷⁴); the shortest-cycle lengths of the other banked models were not recomputed here. Also bank `cex/b377_chain_gap_k2.json`, which refutes "HU_1 ∧ a ⊥ = ⊥ ∧ b ⊤ = ⊤ ⟹ bridge" without a
   cycle.
9. Bank count 235 (`bank/index.json`) confirmed.
