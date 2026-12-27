# Brief run 58 (brief401): the generic triangle, and the edge-join stage rung

Outside briefer's brief for kaol/mordor. Every claim below names its source file, run or model. "Exact" means a SAT/UNSAT
run over all monotone F on the named lattice. "Own lattice" means a lattice built here (not in the corpus). Samples are
marked as samples and are never used as evidence.

## Repository and pin

- Repository: `/home/user/mordor`. Pin: `721ad22` ("§34.3z⁴⁰⁰ direct round: QE at an atom uses a neighbour's region HT").
- Nothing outside `experiments/amalgamation/brief401/` was written. Nothing was committed or pushed.
- Lean: `brief401/EdgeJoinStage.lean`, compiled with
  `cd /home/user/mordor/lean && lake env lean /home/user/mordor/experiments/amalgamation/brief401/EdgeJoinStage.lean`.
  It uses no sorry, no new axioms, and no native_decide or bv_decide. `#print axioms` gives `[propext, Classical.choice,
  Quot.sound]` for eight theorems and `[propext, Quot.sound]` for `mem_two_of_flatLine_gfp`.

## Mission (one sentence)

Both targets fail, and so does every rung from SomeFull/QE up to TopBandW. All of them fall on one 28-element
distributive lattice (and TopBandW on a 48-element one). So the brief replaces the triangle programme with the one
clause those lattices never break while HU_1 holds: a cycle puts the line join of one of its own edges into the stage
R_2. That clause gives C1 in the level-2 world by a proof that is now in Lean.

## Frontier

### Established results used (all [P], names grepped in `lean/Mordor/*.lean`)

- `tight_succ_iff` (TopEntry.lean). R_{k+1} is tight ⟺ (R_k has height ≤ k+1) ∧ AH_k ∧ TK_k.
- `hu_of_world` (HUCycle.lean). A tight R_{k+1} and OHAt below k give HU_{k−1}.
- `topBandK_hyp_of_world`, `c1World_of_topBandK`, `topBandK_hyp_of_topBandW_hyp`, `topStageK_hyp_of_tk`,
  `topBandK_hyp_of_topStageK_hyp`, `top_mem_succ_iff_of_tk`, `noBridge_of_topBandK_hyp` (TopEntry.lean).
- `tk_iff_bstage` (StageHinge.lean): TK_j ⟺ the b-preimage of R_j has height ≤ k+1.
- `Rk_mono` (Stable.lean), `Rk_down` (Orbit.lean), `height_strictMono` (GapPotential.lean).
- `noCycleK_cover_hu` (HUCycle.lean). At k = 2, under HU_1 a minimal cycle has meet ⊥.
- Triangle-level lemmas: `hingeK_U` (HingeRegion.lean), `output_of_hingeTop_le`, `nextOutQ_of_prefixedJoin` (QDom.lean),
  `jointPrefixTop_of_nextOutQ` (ExitCapture.lean), `junction_eq_sup` (TwoAtom.lean), `line_eq_sup` (ExitUp.lean).
  These were used only to check that the refuting models agree with the proved implications.
- New in this run (brief401/EdgeJoinStage.lean, axioms standard):
  - `height_lt_sup_of_ne`: two distinct points of one height have a strictly higher join.
  - `sup_not_mem_world`: in the level-k world, no join of two distinct height-(k+1) points lies in R_{k+1}.
  - `c1World_of_edgeJoinStage`: EdgeJoinStage_{k+1}(k) ⟹ C1 in the level-k world (abstract cycle predicate).
  - `c1World_of_edgeJoinStage_k`: the same from the R_k form.
  - `sup_not_mem_of_entry`, `entryC1_of_edgeJoinStage`: EdgeJoinStage_k ⟹ EntryC1.
  - `c1World_of_entryC1`, `c1World_of_ahc1`: the payoffs of Programmes B and C.
  - `mem_two_of_flatLine_gfp`: F ⊥ λ = ⊥ and w ≤ a λ give w ∈ R_2 (the lead's a-route step).

### Exact open targets as handed in, and their status now

- SomeFull(2): in W_PC on the 6-cycle triangle, some edge atom has J_t = J. **Refuted** (see Frontier corrections).
- QE(2): in W_PC every edge atom's J_t is F_t-prefixed. **Refuted**.
- The open target that remains at level 2 is **C1 in the world W(2)**: no cycle of height-2 rows when
  ⊤ ∉ R_3, R_3 is tight and R_2 is not tight. No model here breaks it: every cycle model here has a non-tight R_3.

### Definitions restated (frontier §1; k = 2)

- h is the edge-height rank. A column B is high when h B ≥ 4.
- a(x) is the gfp of row x. b(y) is the lfp of column y.
- R_0 = ↓⊥ and R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j)). R_j is tight when every element has h ≤ j.
- HT at s: F(s,B) ≰ s at every high B.
  - HU_j: HT at every s with h s ≤ j, only at high B ≥ s.
  - TK_j: HT on R_j at every high column.
  - AH_j: h(a x) ≤ 3 for x ∈ R_j.
  - EH_j (this brief): every element of R_j has h ≤ 3.
- Rows of L: height-2 q < λ_q, where λ_q is the first point of height ≤ 3 on (F q)^i ⊤, at any stage.
- Edge c → e: e ≠ c, e ≤ λ_c and λ_e ≠ λ_c. Then λ_c = c ⊔ e (`line_eq_sup`).
- A cycle set is a nonempty successor-closed set of rows.
- Bridge: F(⊥,r) = ⊥ and F(r,⊤) = ⊤. u = F(⊥,⊤).
- Triangle notation (J, J_t, Q_t, W_PC, region HT, carried edge, head) is as in frontier §2b and brief397/brief.md.

## Ladder audit

Each placement is re-derived from the lemmas cited. "Refuted" means refuted here (Frontier corrections has the models).

1. C1(world) ⟸ StageTight(2) ("R_3 tight ⟹ no cycle"). Trivial: W(2) contains "R_3 tight". **Live.**
   Exact on gen28: HY SAT, CY unsat (runs/glat/r_RT3_U7R0.txt).
2. StageTight(2) ⟺ "EH_2 ∧ AH_2 ∧ TK_2 ⟹ no cycle", by `tight_succ_iff`. Below it are three one-clause-dropped rungs:
   - **EntryC1(2)** (new): EH_2 ⟹ no cycle. It implies StageTight because tight R_3 gives EH_2 (first component of
     `tight_succ_iff`, or `Rk_mono`). **Live** (Programme B).
   - **AHC1(2)** (new): TK_2 ∧ AH_2 ⟹ no cycle. It implies StageTight. **Live** (Programme C).
   - StageC1⁺(2): TK_2 ⟹ no cycle (frontier [O], 2 enc on #18). **Refuted on gen28.** Its dependants TopStageK(2) and
     TopBandK(2) are refuted with it; they are placed above StageC1⁺ by `topStageK_hyp_of_tk` and
     `topBandK_hyp_of_topStageK_hyp`.
3. C1(world) ⟸ **EdgeJoinStage_3(2)** (new), by `c1World_of_edgeJoinStage`: HU_1 comes from `hu_of_world`, and
   `sup_not_mem_world` closes it. EdgeJoinStage_3 ⟸ **EdgeJoinStage_2(2)** (`Rk_mono`;
   `c1World_of_edgeJoinStage_k`). EdgeJoinStage_2 (HU_1 form) ⟹ "HU_1 ∧ EH_2 ⟹ no cycle": an edge join has h ≥ 4
   (`height_lt_sup_of_ne`, `entryC1_of_edgeJoinStage`), so it is not in an R_2 of height ≤ 3. EdgeJoinStage_3 ⟹ StageTight: tight R_3 gives TK_2, hence HU_1, and
   `sup_not_mem_world` applies. **Live** (lead).
4. TopBandW(2) (HU_1 ∧ ⊤ ∉ R_3 ⟹ no cycle) ⟹ EdgeJoinStage_3(2) under HU_1, because ⊤ ∈ R_3 puts every element there.
   It also implies C1(world) by `hu_of_world`. **Refuted** on the 48-element own lattice gl_U8_R4_s3.
5. Everything the frontier hangs below TopBandK(2) has a false top or is false itself:
   - TopBandA(2), BridgeAny(2) = MeetFlatFull(2), Bridge(2) at height 3, EdgeJoinBridge(2), UJB(2), FullU(2),
     TraceFullU, TraceJoinTop(2), TraceLineJoinTop(2), TraceHingeJoinTop(2), RegionJoinTop(2) (JTMU), RHP, JTMUB(2),
     JDO(2) and JoinTop(2) are all refuted, all by one model: cex/b401_stagec1p_bifixed_gen28.json.
   - The same holds for TriangleRegion(2), JointPrefixTop in TriangleRegion's world, and the triangle chain below RHP:
     SomeHeadGapQ, SomeNextOutQ, QDom, SomeHigh, QMax, SomeFull and QE.
6. **Pointless rungs.**
   - ResLine(2) is not refuted here: every model has u flat. But its only payoff is `topBandA2_of_fullU_resLine` /
     `c1World_of_fullU_resLine`, and both FullU(2) and TopBandA(2) are false.
   - TraceFull(2) holds on every model here, but its payoff (UJoin = VJoin) feeds only UJB, which is refuted.
   - HighDom(2) holds on gen401_wpc (cc421 HD unsat in FIX). It feeds only QDom, which is refuted.
   - DualAB(2) is refuted by cex/b401_hu1cycle_dualab_gen28.json, and it was already pointless (§34.3z³⁸⁰ audit).
   - CycCover(2) under HT at ⊥ is refuted (cex/b401_cyccover_ht0_gen28.json), so the "C1 ⟸ CycCover + noCycleK_world"
     route is closed at k = 2 too.
   - The triangle sub-programme (§34.3z³⁹¹–⁴⁰⁰) as a whole is now pointless. Its top rungs, TriangleRegion(2) and
     RegionJoinTop(2), are false on a 28-element lattice. A proof of SomeFull ∧ QE could only have fed a refuted rung.

## Reuse

- Lean, exact names:
  - Stage decomposition: `tight_succ_iff`, `top_mem_succ_iff_of_tk`, `top_not_mem_iff_noFull_of_tk`, `c1World_of_topBandK`
    (TopEntry.lean); `tk_iff_bstage` (StageHinge.lean).
  - Stages: `Rk`, `Rk_down` (Orbit.lean); `Rk_mono` (Stable.lean); `mem_succ_of_a` (SideEntry.lean).
  - World: `hu_of_world`, `noCycleK_cover_hu` (HUCycle.lean); `noCycleK_world` (TightCycle.lean); `noTriangleK_world`
    (TightPoly.lean); `topBandA_hyp_of_world`, `noFull_of_top_not_mem` (BiFixed.lean).
  - Residue: `a_bot_of_diagFree` (DiagBackGood.lean), `cutMaps_all_of_diagFree_bTop` (BTopWlog.lean).
  - Heights: `height_strictMono` (GapPotential.lean).
  - New: `height_lt_sup_of_ne`, `sup_not_mem_world`, `c1World_of_edgeJoinStage`, `c1World_of_edgeJoinStage_k`,
    `sup_not_mem_of_entry`, `entryC1_of_edgeJoinStage`, `c1World_of_entryC1`, `c1World_of_ahc1`, `mem_two_of_flatLine_gfp`
    (brief401/EdgeJoinStage.lean).
  - Used by the new file: `flat_bot_mem_one` (EdgePolygon.lean), `mem_succ_of_a`, `tight_succ_iff`, `hu_of_world`,
    `Rk_mono`, `height_strictMono`.
  - For the b-route of LineRoute(2): `b_eq_bot_iff` (BiFixed.lean), `mem_succ_of_b` (SingletonLowerTransfer.lean), `b_le`
    (Derived.lean).
- Testers:
  - verdict375/cc8.py (worker, one-hot; columns CY and CC; world flags TOj, TKj, HUj, HTj, BRm, BJ0, AB0).
  - brief401/probes/cc8b.py = cc8 + flags BY0 (b ⊤ = ⊤), AZ0 (a ⊥ = ⊥), RTj (R_j tight), EHj, AHj, STj (stage variables
    only) + columns HY (world only, no cycle) and JE1/JE2/JE3.
  - verdict375/vrf375.py: the worker's brute force for stages, HU, TK, bridges and cycles.
  - brief397/probes/cexcheck397.py: brute force for the triangle statements.
  - Worker FIX replays: direct400 cc422/cc423/cc424, direct399 cc421, ej414/ej415 and earlier, as in runs/fix/.
- Data: bank/ (292 entries) for sample sweeps only.

## Lead programme: EdgeJoinStage_2(2)

**Candidate lemma (fully quantified).** Let L be a finite lattice and F : L →o L →o L with HU_1 (no s of height ≤ 1
has F(s,B) ≤ s at a high B ≥ s). Let S be a nonempty set of height-2 rows (q < λ_q, any stage) that is
successor-closed for the edge relation. Then there are c, e ∈ S with c → e and λ_c ⊔ λ_e ∈ R_2.

The HT-free form, with no HU_1, is **refuted**. On gl_U8_R4_s3, cc8b JE2 with no world is SAT (1064 s), with S = [5,6,9,10]
and HU_0 failing (cex/b401_edgejoinstage2_noworld_U8R4.json; replayed by jebank401.py and vrf375.py). The HU_0 form is
refuted as well (cex/b401_edgejoinstage2_hu0_U8R4.json: HU_0 holds, HU_1 fails at atom 1). So HU_1 is exactly the
hypothesis the lemma needs among HU_0 ⊂ HU_1, and HU_1 is what the world gives.

**Conditional payoff (proved, Lean).** `c1World_of_edgeJoinStage_k` with k = 2. In W(2):
- `hu_of_world` gives HU_1.
- The lemma gives an edge join x ⊔ y ∈ R_2 ⊆ R_3, with h x = h y = 3 and y ≠ x.
- `height_lt_sup_of_ne` gives h(x ⊔ y) ≥ 4, which contradicts R_3 tight (`sup_not_mem_world`).

So the lemma gives C1 in the world. The cycle predicate stays abstract, as in `c1World_of_topBandK`. Instantiating it with
the exit-up cycles of frontier §1 needs only that those are successor-closed sets of height-2 rows.

**Placement.** C1(world) ⟸ EdgeJoinStage_3(2) ⟸ EdgeJoinStage_2(2). It also implies "HU_1 ∧ EH_2 ⟹ no cycle" and
hence StageTight(2).
It sits beside TopBandW(2), which implies EdgeJoinStage_3 but is false. EdgeJoinStage_2 is not implied by any surviving
frontier rung.

**Normal form (definition of R_2, `mem_succ_iff`).** λ_c ⊔ λ_e ∈ R_2 holds iff one of the following holds:
- (o) the join is in R_1;
- (a) the join is ≤ a(x) for some x ∈ R_1, i.e. row x has a post-fixed point above the join;
- (b) F(x, λ_c ⊔ λ_e) ≤ x for some x ∈ R_1 (then b(join) ≤ x).

Under TK_1, (b) is impossible at a high column (`tk_iff_bstage`), so in the HU_1/TK_1 world the lemma is the a-route.

**Testability class.** Exact SAT on fixed lattices. Column JE2 of cc8b: SAT = a cycle set S all of whose internal
edges have their line joins outside R_2. This refutes the lemma, and the replay recomputes the exact stages. The
one-directional stage variables make UNSAT sound.

**Hypothesis world.** HU_1, which W(2) supplies through `hu_of_world`; rows are at any stage. The HU_0 and HT-free forms
are both refuted on gl_U8_R4_s3. Fallback if the HU_1 form falls: HU_1 + bi-fixed (BY0+AZ0), then TK_1. Each
keeps the payoff: the world gives TK_2 ⊇ TK_1, and a ⊥ = ⊥ and b ⊤ = ⊤ are free in the residue.

**Relaxation if vacuous.** The HU_1 form is vacuous on the 72 small lattices: they have no HU_1 cycle (run 3). It is
not vacuous on gen28, gl_U8_R4_s3 or #18. So run it on #18 and on the generic lattices from probes/gl401.py, not on the 72.

**Mode.** Search for a proof in the a-route, with SAT for the side conditions.

**Limit.** k = 2 only. The k-general statement "edge join in R_k" is what the Lean payoff takes. At k = 3 the bank model
s364_topstage_k3_h6 has an HU_1 cycle whose edge joins lie in R_3 but not in R_2: the R_k form holds there and the R_{k−1}
form fails. That is a sample, not evidence.

**Decisive open step (named).** *LineRoute(2)*: in a cycle set S, some internal edge c → e has
- either (b) a lower cell F(x, λ_c ⊔ λ_e) ≤ x with x ∈ R_1,
- or a flat line (F(⊥, λ_c) = ⊥, so λ_c ∈ b⁻¹(⊥) ⊆ R_1) with λ_c ⊔ λ_e ≤ a(λ_c).

LineRoute ⟹ EdgeJoinStage_2 directly: λ_c ∈ R_1 gives a(λ_c) ∈ a(R_1) ⊆ R_2, and R_2 is a down-set.

What the models show:
- In the three non-trivial cycle models (⊤ ∉ R_2) the route is visible.
  - gen28 and gl_U8_R4: every edge goes through route (a). There x ranges over the flat height-3 points of R_1 (the lines
    and u = Π), and a(x) = J.
  - bank s353_polygon_tight1: route (b), at an atom with b(join) = atom 1.
- Over the 94 stored k = 2 cycle models (bank + 2 here), a(λ_c) ≥ λ_c ⊔ λ_e on 770 of 771 edges, and on every edge of a
  flat line except one (s395_fjoutj, edge 11 → 18).
- These counts are samples, not evidence. They only choose the route to try.

The proof step to find is why a flat line's row has a post-fixed point above λ_c ⊔ λ_e. In gen28 and gl_U8_R4 that point
is J = ⋁ λ itself: J = a(λ_c) is the gfp of the line's row, so F(λ_c, J) = J.

### Lead probe report lines

```
EdgeJoinStage_2(2), HT-free form | 72 small (exact) | ∀F ∀S ∃ internal edge, SAT(JE2) = a cycle set with every edge join ∉ R_2
  no world: hypothesis models >= 30 lattices (JE1 SAT witnesses a cycle) | candidate failures 0/72 | mutant (JE1: join in R_1) failures 30/72 -> holds with power on the 72, but see the next line
EdgeJoinStage_2(2), HT-free form | gl_U8_R4_s3, own lattice (exact) | same column, no world
  no world: candidate failures 1/1 (JE2 SAT 1064 s; S = [5,6,9,10], HU_0 fails) -> refuted (cex/b401_edgejoinstage2_noworld_U8R4.json)
EdgeJoinStage_2(2) | closure 7 14 10 20 #18 (exact) | same column, world HU1
  HU_1: hypothesis models: HU_1 cycles exist on #18 (the JE1 model below is one; §34.3z³⁷⁵ TopBand mutant SAT) | candidate failures 0 (JE2 unsat) | mutant JE1 SAT (8279 s for both; S = [8,15,17,19,21,23], replayed by jebank401.py) -> holds with power
EdgeJoinStage_2(2) | gen28, own lattice (exact) | same column
  HU_1: hypothesis models yes (TopBandK/StageC1⁺ cycle models with ⊤ ∉ R_2) | 0 | JE1 SAT -> holds with power (non-trivial: ⊤ ∉ R_2 models exist)
  HU_0: 0 failures (JE2 unsat 57 s);  no world: 0 failures (JE2 unsat), mutant JE1 SAT 70 s -> holds with power
EdgeJoinStage_3(2) | gen28 (exact) | world HU1, column JE3 | 0 failures (unsat 63 s) -> holds (implied by JE2)
EdgeJoinStage_2(2) | gl_U8_R4_s3, own lattice (exact) | world HU1, columns JE2, JE1
  HU_1: hypothesis models yes (the TopBandW counterexample: HU_1 cycle with ⊤ ∉ R_3) | 0 (JE2 unsat) | JE1 SAT (3699 s for both) -> holds with power
EdgeJoinStage_2(2), HU_0 form | gl_U8_R4_s3 (exact) | world HU0, column JE2
  HU_0: candidate failures 1/1 (JE2 SAT 1105 s; S = [5,7,8,10]; HU_1 fails only at atom 1) -> refuted (cex/b401_edgejoinstage2_hu0_U8R4.json)
EdgeJoinStage_2(2) | gl_U8_R2_s1, own lattice, 53 elements (exact) | world HU1, columns JE2, JE1
  HU_1: hypothesis models yes (the JE1 model is an HU_1 cycle model) | 0 (JE2 unsat) | JE1 SAT (7476 s for both; replayed by jebank401.py) -> holds with power
EdgeJoinStage_2(2) | bank, 94 cycle models with k forced to 2 (samples only) | brute force (probes/jebank401.py) | 0 failures; ⊤ ∈ R_2 in 90 of 94, so mostly trivial
```

Caveat on power: on the stored models, ⊤ ∈ R_2 in 90 of the 94 cycle models (samples), which makes the lemma trivial
there. The power that counts is on gen28 and gl_U8_R4_s3. There, HU_1 cycle models with ⊤ ∉ R_2 exist (with TK_2 on gen28,
with ⊤ ∉ R_3 on gl_U8_R4_s3), and the mutant fails.

## Other programmes

### Programme B: EntryC1(2)

**Statement.** Every element of R_2 has height ≤ 3 ⟹ the height-2 rows (any stage) carry no cycle. No HT hypothesis.

**Payoff.** EntryC1(2) ⟹ StageTight(2) ⟹ C1(world). The proof is `tight_succ_iff` (tight R_3 gives EH_2).

**Placement.** Above StageTight. It is HT-free, so it does not follow from the lead's HU_1 form. The lead implies only its
HU_1-restricted form, "HU_1 ∧ EH_2 ⟹ no cycle". The HT-free EdgeJoinStage_2 would imply it, but that form is refuted.
The refuting model has R_2 of height 7, so it is not a counterexample to EntryC1.

**Why it is the fallback.** It carries the lead's payoff without naming the join and without any HT hypothesis.

**Probe lines.**

```
EntryC1(2) | gen28, own lattice (exact) | ∀F, SAT(CY under EH2) = a cycle with R_2 of height <= 3
  no world: hypothesis models: HY SAT | candidate failures 0 (CY unsat 100 s) | mutant (EH1: R_1 of height <= 3) SAT 11 s -> holds with power
EntryC1(2) | gl_U8_R4_s3 (exact) | same
  no world: hypothesis models HY SAT 6 s | candidate failures 0 (CY unsat 3186 s) | mutant EH1: fails on the stored model cex/b401_topbandw_U8R4.json (R_1 of height 3, a cycle; brute force) -> holds with power
EntryC1(2) | 72 small (exact, derived) | implied by run 4 (EdgeJoinStage_2 holds on all 72) | 0 failures
```

**Decisive open step.** Same as the lead's. If EntryC1 is true and EdgeJoinStage_2 false, the high element that enters
R_2 is not an edge join. Then ask which: J, a(t), or b⁻¹ of an atom.

### Programme C: AHC1(2)

**Statement.** TK_2 ∧ AH_2 ⟹ no cycle.

**Payoff.** AHC1 ⟹ StageTight(2) ⟹ C1(world), by `tight_succ_iff`.

**Placement.** TK_2 ∧ AH_2 gives HU_1 (via `hu_of_world`'s argument, `htUp_of_tk_ohBelow`) and ⊤ ∉ R_3. Proof of the
second: ⊤ ∈ R_3 needs either a(x) = ⊤ for some x ∈ R_2, which AH_2 forbids, or b(⊤) ∈ R_2, which TK_2 forbids via
`tk_iff_bstage`. And ⊤ ∉ R_2 for the same reasons one stage down. So TopBandW(2) ⟹ AHC1(2). TopBandW is refuted on
gl_U8_R4_s3, but that model has TK_2 false, so AHC1 survives it.

**Probe lines.**

```
AHC1(2) | gen28, own lattice (exact) | ∀F, SAT(CY under TK2+AH2) = a cycle with TK_2 and AH_2
  hypothesis models HY SAT (1 s) | candidate failures 0 (unsat 93 s) | mutant (TK2 alone = StageC1⁺) SAT 47 s -> holds with power
AHC1(2) | gl_U8_R4_s3 (exact) | same
  hypothesis models HY SAT 6 s | candidate failures 0 (unsat 3279 s) | mutant (TK2 alone) SAT 1154 s (cex/b401_stagec1p_U8R4.json, a second StageC1⁺ counterexample; vrf375 HU [T,T], TK [T,T,T]) -> holds with power
```

**Decisive open step.** Under TK_2, a cycle forces a row x ∈ R_2 with h(a x) ≥ 4. In the TK_2 cycle models here (gen28),
x is a flat line and a(x) = J. This is the same a-route as the lead, read one stage later.

## Probe scripts

All are in brief401/probes/. Each was copied from or written beside a worker tester. None edits a tracked file.

- **cc8b.py** (from verdict375/cc8.py). One-hot F on a fixed lattice. Monotonicity is imposed on covers. Descents are
  one-hot, and the landing is the first point of height ≤ 3.
  - Stage variables R(i, w) are forced upward only: R_{i+1} ⊇ R_i ∪ a(R_i) ∪ b⁻¹(R_i), down-closed. Asserting ¬R is
    therefore sound for UNSAT, and SAT models are replayed with exact stages.
  - New world flags: BY0, AZ0, RTj, EHj, AHj (through the a-route variable Q(x,u), forced by u ≤ y ≤ F(x,y)), and STj.
  - New columns:
    - HY: the hypothesis alone (hypothesis-model count).
    - JEj: a cycle set S, given by the variables S(q), in which every internal edge c → e has
      ¬R(j, λ_c ⊔ λ_e). The join is a fixed lattice element per landing pair.
  - The replay re-checks the flags, the cycle, S's successor-closure, and every internal edge join against exact R_j.
  - Report line: `#idx n H COL:SAT(rows, S)` or `COL:unsat`.
- **rungs401.py** (mine, independent of the testers; uses lat401.analyse). Evaluates about 35 rungs of frontier §2b/§3
  on one model and prints `REFUTED` where the hypothesis holds and the conclusion fails. It includes the JE_j checks
  by subset enumeration.
- **stages401.py**: R_0..R_5, tightness, TK_1/TK_2, HU_1, bridges, W(2) clauses.
- **extra401.py**: T_joint, T_u, F(u,⊤), HU_0/HU_1 failures, descents.
- **lat401.py**: base brute force (lattice, F, landings, edges, triangle data, J_t, Q_t, W_PC, QE variants).
- **jebank401.py**: an independent brute force of EdgeJoinStage_j (own height, stage and landing code) over files or the
  bank. With FORCEK=2 it reads every model at k = 2.
- **gl401.py**: generic-triangle lattices. The closure, inside B_U, of the triangle skeleton plus R random subsets.
  Heights are checked to equal cardinalities on the named points.
- **gen401.py**: the hand-built 28-element triangle model (gen401_wpc / gen401_noht).
- **abs401.py**: abstract/fixed-lattice SAT search for the triangle rungs (modes sf, qe, tr, hgq_every, jpt, rhp, …;
  groups rht_*, hu0, htup, htline, htsrc). With `LAT=model.json` the lattice is fixed. Size bound = that lattice.
  SAT = an F with the named 6-cycle, the hypothesis groups, and the conclusion failing. UNSAT = none on that lattice
  only.

Corpus budget (the five exact corpus runs; runs/runs401.txt §A):
1. TopBandK on 72.
2. TopBandW (with HY) on 72.
3. Their mutant, HU_1 alone, on 72.
4. EdgeJoinStage_2 + mutant, no world, on 72.
5. EdgeJoinStage_2 + mutant, HU_1, on closure 7 14 10 20 #18. This one is reserved for the lead.

```
TopBandK(2) | 72 small (exact) | ∀F, SAT = HU_1 ∧ ⊤ ∉ R_2 ∧ cycle
  HU_1+TO2: hypothesis models 72 (every HY model of run 2, HU_1 ∧ ⊤ ∉ R_3, is one) | candidate failures 0 | mutant (HU_1 alone) failures 0 -> silent
TopBandW(2) | 72 small (exact) | ∀F, SAT = HU_1 ∧ ⊤ ∉ R_3 ∧ cycle
  HU_1+TO3: hypothesis models HY SAT 72 | candidate failures 0 | mutant failures 0 -> silent (no HU_1 cycle exists on the 72)
```

The 72 small lattices carry **no HU_1 cycle at all**. Run 3 is unsat on all 72. So every HU_1-world rung is silent
there, and the generic lattices are the only test bed for those rungs.

## Already failed

Do not resubmit these. The models are in brief401/cex/, unless a bank name is given.

- Targets:
  - SomeFull(2): cex/gen401_wpc.json = b401_somefull_wpc_gen28.json.
  - QE(2), QEoth, QE-own, QE-next, QE-prev: cex/b401_qe_wpc_gen28.json.
- Triangle chain: SomeNextOutQ, QDom, SomeHigh, QMax (gen401_wpc), SomeHeadGapQ (b401_someheadgapq_wpc_gen28.json).
- Triangle tops: TriangleRegion(2), RegionJoinTop(2)/JTMU, RHP, JointPrefixTop in TriangleRegion's world
  (b401_trianglereg_hu0_gen28.json, b401_stagec1p_bifixed_gen28.json).
- The HU_1 hub/trace rungs: JoinTop, FullU, TraceJoinTop, TraceLineJoinTop, TraceHingeJoinTop, JTMUB, JDO, EJB, UJB,
  BridgeAny = MeetFlatFull, Bridge(2) at height 3, TopBandA (b401_stagec1p_bifixed_gen28.json), and DualAB
  (b401_hu1cycle_dualab_gen28.json).
- Stage rungs: StageC1⁺(2) (b401_stagec1p_gen28.json, b401_stagec1p_bifixed_gen28.json, b401_stagec1p_U8R4.json); TopStageK(2), TopBandK(2)
  (b401_topbandk_gen28.json, b401_topbandk_bifixed_gen28.json); TopBandW(2) (cex/b401_topbandw_U8R4.json).
- CycCover(2) under HT at ⊥: b401_cyccover_ht0_gen28.json.
- This brief's own HT-free and HU_0 forms of EdgeJoinStage_2(2): b401_edgejoinstage2_noworld_U8R4.json,
  b401_edgejoinstage2_hu0_U8R4.json.
- Routes already closed before this run (frontier §2c) stay closed.

## Hard constraints

- Never invent file paths, theorem names or results. Never report samples as evidence. No time estimates.
- Every SAT model must be replayed by brute force: rungs401.py or jebank401.py, plus vrf375.py for stage/HU/TK claims
  and cexcheck397.py for triangle claims.
- **Run every HU_1-world statement on a generic lattice (gl401.py) as well as on #18/#14.** The 72 small lattices have no
  HU_1 cycle. #18 and #14 confirmed TopBandK and StageC1⁺, which gen28 refutes.
- Stage flags must stay one-directional (assert only ¬R, ¬Q). The replay must recompute exact stages.
- No more than four long runs at once. Use nohup and poll at 590 s or less.

## Formalization order

1. Done (brief401/EdgeJoinStage.lean, axioms standard): `height_lt_sup_of_ne`, `sup_not_mem_world`,
   `c1World_of_edgeJoinStage`, `c1World_of_edgeJoinStage_k`, `sup_not_mem_of_entry`, `entryC1_of_edgeJoinStage`,
   `c1World_of_entryC1`, `c1World_of_ahc1`, `mem_two_of_flatLine_gfp` (from `mem_succ_of_a` and `flat_bot_mem_one`).
2. Next, cheap: `ahc1_hyp_topBandW` (TK_k ∧ AH_k ⟹ HU_{k−1} ∧ ⊤ ∉ R_{k+1}), via `htUp_of_tk_ohBelow` and
   `top_mem_succ_iff_of_tk`. This records TopBandW ⟹ AHC1.
3. Move the file into lean/Mordor/ as a module, if the worker keeps it.
4. Then the open step: a post-fixed point of the flat line's row above the edge join (LineRoute(2)).
5. Instantiate the abstract cycle predicate with the frontier's exit-up cycles (`noCycleK_world` has the shape).

## Expected report

For each programme, give one verdict from: proves / conditional lemma / normal form / new conjecture / collapses onto X /
restatement / refuted / untestable here / vacuous here.

- **Lead (EdgeJoinStage_2(2))**:
  - Status now: the HU_1 form holds with power in one encoding (cc8b JE2/JE1) on #18, gen28, gl_U8_R4_s3 and gl_U8_R2_s1.
  - "new conjecture" once a second encoding (an order-lineage JE column, e.g. a copy of the ej375 lineage) agrees on #18
    and on gl_U8_R4_s3;
  - "proves" if LineRoute(2) is proved;
  - "refuted" with a replayed model otherwise, and then fall back to HU_1 + bi-fixed, then TK_1.
  - The HU_0 and HT-free forms are already refuted. Do not retry them.
- **B (EntryC1(2))**: "new conjecture" or "refuted". If refuted, StageTight/C1(world) needs AH_2 or TK_2.
- **C (AHC1(2))**: "new conjecture" or "refuted", or "collapses onto EntryC1" if every TK_2 ∧ AH_2 model has R_2 of
  height ≤ 3.
- Report the second encoding of every refutation listed under Frontier corrections. Each is currently found by one SAT
  encoding (cc8/cc8b or abs401) and replayed by two brute forces.

## Frontier corrections

All models are replayed by brute force: mine (rungs401.py, stages401.py, lat401.py) and a second, independent one
(vrf375.py for stages/HU/TK/bridges/cycles, cexcheck397.py for triangle statements). Found by an exact search: worker
cc8 (unmodified), cc8b, or abs401 on a fixed lattice.

Each refutation rests on one SAT encoding and two brute-force replays. A second SAT encoding is still owed (see Expected
report). Calibration means another statement on the same lattice that comes out UNSAT, which shows the lattice
discriminates; a refutation needs no mutant.

```
SomeFull(2) | gen28, own lattice (exact: abs401 LAT, mode sf; and the hand model) | ∃F, SAT = W_PC ∧ every J_t ≠ J
  W_PC: hypothesis models SAT | candidate failures SAT | calibration: HighDom unsat (cc421 FIX), cc422 QE unsat on gen401_wpc -> refuted
QE(2) | gen28 (exact: abs401 LAT, mode qe) | ∃F, SAT = W_PC ∧ some J_t not F_t-prefixed
  W_PC: hypothesis models SAT | candidate failures SAT (0.5 s) | calibration: cc414 SNQ unsat on that model -> refuted
StageC1⁺(2) | gen28 (exact: worker cc8 CY TK2) and gl_U8_R4_s3 (cc8b CY TK2) | ∃F, SAT = TK_2 ∧ cycle
  TK_2: hypothesis models SAT | candidate failures SAT 47 s / SAT 1154 s | calibration: TK2+TO3 unsat 51 s, TK2+AH2 unsat on both -> refuted
TopStageK(2) | gen28 (exact: cc8 CY TK1+TO2) | SAT 46 s | calibration as above -> refuted
TopBandK(2) | gen28 (exact: cc8 CY HU1+TO2) | SAT 40 s | calibration: HU1+TO3 unsat 49 s -> refuted
TopBandW(2) | gl_U8_R4_s3 (exact: cc8b HY,CY HU1+TO3) | HY SAT, CY SAT 2007 s | calibration: EH2 unsat, TK2+AH2 unsat, JE2 (HU1) unsat -> refuted
CycCover(2) under HT_0 | gen28 (exact: cc8 CC HT0) | SAT 61 s | calibration: RT3 unsat -> refuted
TriangleRegion(2), RegionJoinTop(2), RHP | gen28 (exact: abs401 LAT, modes tr, trhu0, rhphu0) | SAT each | -> refuted
SomeHeadGapQ(2) | gen28 (exact: abs401 LAT, mode hgq_every) | SAT | -> refuted
```

1. **SomeFull(2) refuted** (frontier §2b "new conjecture", §34.3z³⁹⁹).
   - Model: gen401_wpc, 28 elements. W_PC holds and J_t = (23, 25, 24) are pairwise incomparable, each of height 5, all
     ≠ J = 26.
   - Worker FIX: cc422 SF SAT, ej414 NCSF SAT (runs/fix/fix_gen401_cc.txt, fix_gen401_ej.txt).
2. **QE(2), QEoth, QE-own/next/prev refuted.**
   - Model: b401_qe_wpc_gen28.json. W_PC holds, and J_1 = 23 is not F_1-prefixed (Q_1 = 26).
   - Worker FIX: cc422 QE SAT, cc423 QEo/QEx SAT, cc424 QEn1/QEp1 SAT, ej414 NCQE, ej415 NCQEx/NCQEo SAT
     (runs/fix/fix_b401_qe.txt).
3. **SomeNextOutQ, QDom, SomeHigh, QMax refuted** (gen401_wpc; cc414 SNQ, cc419 QD, cc415 SH, cc421 QM all SAT in FIX).
   **SomeHeadGapQ(2) refuted** (b401_someheadgapq_wpc_gen28.json).
4. **TriangleRegion(2), RegionJoinTop(2) (JTMU), RHP, JTMUB(2), JDO(2) refuted.** The frontier had them [O] with two
   encodings with power on #18/#14.
   - Model b401_trianglereg_hu0_gen28.json: HU_0, region HT at all six edges, J = T_u = T_joint = 26 ≠ ⊤.
   - Model b401_stagec1p_bifixed_gen28.json does the same and also has HB, HO and JDu.
5. **The HU_1 rungs are refuted by one model, b401_stagec1p_bifixed_gen28.json:**
   - JoinTop(2), FullU(2) (F(u,⊤) = 26), TraceFullU (TK_1 holds, so there is HT at the trace atoms at every high column),
     TraceJoinTop(2), TraceLineJoinTop(2), TraceHingeJoinTop(2), EdgeJoinBridge(2),
     UJB(2), BridgeAny(2) = MeetFlatFull(2), Bridge(2) at height 3, TopBandA(2).
   - The model has HU_1, TK_2, a ⊥ = ⊥, b ⊤ = ⊤, no bridge, no full row in R_1, a 6-cycle with meet ⊥, and no cycle above
     an atom.
   - **DualAB(2) refuted** by b401_hu1cycle_dualab_gen28.json (HU_1, a cycle, b ⊤ = 26 ≠ ⊤).
6. **StageC1⁺(2), TopStageK(2), TopBandK(2) refuted** on gen28. They were found by the worker's own cc8 (unmodified):
   CY TK2 SAT 47 s, CY TK1+TO2 SAT 46 s, CY HU1+TO2 SAT 40 s.
   - vrf375 on the models: HU = [True, True], TK = [True, True, True] for StageC1⁺, st(⊤) = 3, no bridges, core 6-cycle.
   - The frontier's evidence was two encodings with power on closure 7 14 10 20 #18 (and #14). Those runs stay correct as
     statements about #18 and #14, but those lattices have no room for these counterexamples. The bi-fixed versions
     (BY0+AZ0) are SAT too, and StageC1⁺ fails again on gl_U8_R4_s3 (cex/b401_stagec1p_U8R4.json).
7. **TopBandW(2) refuted** on gl_U8_R4_s3 (48 elements, height 8): cc8b CY HU1+TO3 SAT 2007 s. Model
   cex/b401_topbandw_U8R4.json (= runs/glat/m_topbandw_U8R4.json). vrf375: HU [True, True], ⊤ ∉ R_3 (stage sizes 1, 22, 36, 44), core of 8 rows with a
   6-cycle. TopBandW holds on gen28 (cc8 unsat 49 s).
8. **CycCover(2) under HT at ⊥ refuted** (frontier §2b line "CycCover at k = 2 … two encodings under HT at ⊥"). Worker
   cc8 column CC, world HT0, on gen28: SAT 61 s; model b401_cyccover_ht0_gen28.json; vrf375 HU_0 True, core 6-cycle.
   rungs401: no cycle above any atom.
9. **The 72 small lattices carry no HU_1 cycle** (cc8b CY HU1 unsat on all 72, run 3). Every HU_1-world statement is
   silent there. Frontier §6/§7 should say so.
10. **Ladder (frontier §3).**
    - The line "C1 (world) [O; … follows from TopBandK(2) (2 enc)]" loses its support.
    - The live rungs under C1(world) are StageTight(2) and the new EntryC1(2), AHC1(2) and EdgeJoinStage_{2,3}(2).
    - Everything from TopBandK down, and the whole triangle chain, is refuted or pointless (Ladder audit items 5–6).
11. Source note: the frontier's TopBandW entry says "the k=2 counterexample has ⊤ ∈ R_2". The counterexample here
    (gl_U8_R4_s3) has ⊤ ∉ R_3.

## Files written (all under experiments/amalgamation/brief401/)

- brief.md (this file); EdgeJoinStage.lean (9 theorems, axioms standard).
- probes/: cc8b.py, rungs401.py, stages401.py, extra401.py, lat401.py, jebank401.py, gl401.py, gen401.py, abs401.py.
- cex/:
  - b401_topbandw_U8R4.json;
  - gen401_wpc.json, gen401_noht.json;
  - b401_somefull_wpc_gen28.json, b401_qe_wpc_gen28.json, b401_someheadgapq_wpc_gen28.json;
  - b401_trianglereg_hu0_gen28.json, b401_hu1cycle_dualab_gen28.json;
  - b401_stagec1p_gen28.json, b401_stagec1p_bifixed_gen28.json, b401_topbandk_gen28.json,
    b401_topbandk_bifixed_gen28.json;
  - b401_cyccover_ht0_gen28.json;
  - b401_stagec1p_U8R4.json, b401_edgejoinstage2_noworld_U8R4.json, b401_edgejoinstage2_hu0_U8R4.json.
- runs/:
  - runs401.txt (run log);
  - corpus/ (five corpus runs, run_cc8b.sh, corpus72.txt);
  - c7/ (#18 lead run, stopped #14 run);
  - gen/ (cc8/cc8b runs on gen28 with models);
  - glat/ (generic lattices gl_*.json, runs, the TopBandW model m_topbandw_U8R4.json);
  - abs/ (fixed-lattice abs401 dumps and models);
  - fix/ (worker FIX replays);
  - jebank_all.txt, jebank_all_k2.txt (bank sweep, samples).
