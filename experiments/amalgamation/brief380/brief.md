# Brief run 50 (brief380): no local rule picks the edge

## Repository and pin

- Repository `/home/user/mordor`, commit `bf2a37e` (`git log --oneline -1`: "§34.3z³⁷⁹: EdgeJoinBridge(2) holds on the
  width-21 lattice in two encodings; EdgeJoinFull(k) placed above TopBandA"). Nothing tracked was edited; every file
  written is under `experiments/amalgamation/brief380/`.
- Sources checked for this brief: `docs/frontier.md` (all sections), `docs/rounds/26-v3.7.md` §34.3z³⁷⁵–§34.3z³⁷⁹,
  `experiments/amalgamation/brief377/brief.md`, `lean/Mordor/{BiFixed,BTopWlog,TopEntry,HUCycle,PointerCycle,
  TightCycle,TightPoly,SideEntry,StageNB,ExitUp,LateParent}.lean`, `bank/index.json` and the s374–s379 bank entries,
  the testers `direct378/{cc17,cc18,ej377e,vrf378,anat378}.py` and `direct379/cc19.py`.

## Outcome in three lines

1. Both inversions this briefer probed are **refuted exactly on #14 (width 21)**: BareIsolation(2), a positional rule,
   and TallJoinBridge(2), a rule selecting edges by join height. A third statement on file, HighFull(2), is refuted on
   #18. All three models are in `cex/` and were re-checked by an independent brute force.
2. **What the refutations show.** Bare edges occur in clusters, at tall joins, at non-prefixed joins and between two
   full lines. No rule that reads local data off an edge (its position, its join height, its prefixedness, its line
   types) picks an edge that carries a bridge. Yet EJB holds in every refuting model.
3. The lead handed over is therefore in **contradiction mode** (AtomPin(2)), with a proved payoff (`atomPin_contra`).
   Its first probe, a replay on the banked HU_0 all-bare cycle, is **owed**: this briefer's five exact runs are spent
   (R1, R3, R4, R5, R6; R2 was stopped without a result). The lead is unprobed, and is labelled `needs direct proof`
   and silent.

## Mission

Stop selecting the edge by local data. Move the selection into the world where every edge is bare (empty under HU_1,
populated under HU_0), and derive there, from the whole all-bare cycle, the pinned atom that HT at the atoms forbids.

## Failure signature (recomputed from frontier §4 and §34.3z³⁷⁵–³⁷⁹, widened by this run)

Every refuted route places the certificate at **one object chosen in advance by local data**:

- one lower element where HT holds (§34.3z³⁵³–³⁷⁴: AllFlat, PenultTriple, EndJoin, StartJoin, EitherJoin, LMCcK,
  EdgeMCcK, StageC1(2), TopBand(2), …);
- one named place for the bridge relative to the cycle (§34.3z³⁷⁶, `s376_*`: a line is a bridge / flat / full, every
  line flat or full, a bridge below a line, above a cycle row; CycleBridgeK(2), `s375_cyclebridgek_k2_c7_18`);
- one canonical witness (§34.3z³⁷⁷: LimitWitness(2), its dual, "F(⊥,⊤) is a bridge", `s377_limitwitness_k2_c7_18`);
- one edge whose join carries the bridge (§34.3z³⁷⁸–³⁷⁹: EJB is existential over edges; every-edge EJB is refuted);
- **this run:** a positional rule on edges (BareIsolation(2): no two consecutive bare edges) and an invariant rule on
  edges (TallJoinBridge(2): every tall join carries a bridge). Both are refuted the first time width had room.

Each refuting model has EJB true. The bridge is always under *some* edge join, but no local datum predicts which.
The negation is to argue about a cycle all of whose edges are bare, as one object, and get the contradiction from HT at
the atoms.

## Frontier used

### Definitions (restated)

Level k ≥ 2, finite bounded lattice of edge-height ≤ H, F monotone in both arguments. `a x` = gfp of row x, `b y` =
lfp of column y. Stages R_0 = ↓⊥, R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j)). λ_q = first element of height ≤ k+1 on the
descent (F q)^i ⊤. **Rows**: height-k elements q < λ_q. **Edge** c → e iff e ≠ c, e ≤ λ_c, λ_e ≠ λ_c; then
λ_c ⊓ λ_e = e (`meet_lines`, TightPoly.lean) and λ_c = c ⊔ e (`line_eq_sup`, ExitUp.lean). **Cycle** = directed cycle
of rows. **HT at s**: ∀ B with h B ≥ k+2, ¬ F(s,B) ≤ s. **HU_j** (`HU F H k j`, StageNB.lean): HT at every s with
h s ≤ j, at columns B ≥ s. **Flat** over t: F(t,r) ≤ t. **Full**: F(r,⊤) = ⊤. **Bridge**: F(⊥,r) = ⊥ ∧ F(r,⊤) = ⊤.
At k = 2 an edge c → e is **bare** when no bridge lies below its join J = λ_c ⊔ λ_e. **Tall** edge: h J ≥ k+3.
**Tight** join: h J = k+2 and F(⊥,J) ≤ J. **All-bare** cycle: every edge bare.

### Established results used (checked at source)

- Bi-fixed world. b ⊤ = ⊤ may be assumed in the residue (`cutMaps_all_of_diagFree_bTop`, BTopWlog.lean). a ⊥ = ⊥ is
  forced at k = 2 by HU_1 and a cycle (`aBot_eq_bot_of_cycle_hu2`, BiFixed.lean). Then R_1 = Φ_⊥
  (`mem_one_iff_flat_of_aBot`), ⊤ ∈ R_2 ⟺ some flat point is full (`top_mem_two_iff_of_aBot`,
  `top_mem_iff_full_of_bTop`), and TopBandK(2) ⟺ BridgeAny(2) (`topBandK2_iff_bridge`). A bridge gives ⊤ ∈ R_2
  (`top_mem_two_of_bridge`, TopEntry.lean).
- EdgeJoinFull(k) ⟹ TopBandA(k) and C1(world) (`topBandA_of_edgeJoinFull`, `c1World_of_edgeJoinFull`). At k = 2 under
  a ⊥ = ⊥ it is EJB.
- Depth 1 under HU_{k−1}: no cycle lies above an atom (`noCycleK_cover_hu`, HUCycle.lean). So the HU_1 world sits inside
  the relaxation "HU_0 and no depth-1 cycle".
- Hinge (`hingeK_gen_w`, PointerCycle.lean): for an F_s-prefixed T above two lines L₀, L₁ sharing the height-k point
  b ≥ s (with HT at s above L₀ and the two closure conditions), there is w with L₀ ≤ w ≤ T, h w ≥ k+2, F s w ≤ L₀ and
  s < F s w ⊔ s ≤ b.
- **New, this brief (Brief380.lean, compiles at the pin; `#print axioms` ⊆ {propext, Classical.choice, Quot.sound}):**
  - `join_height_ge`: distinct height-(k+1) lines join at height ≥ k+2.
  - `tightJoin_hinge`: if h J ≤ k+2 and J is F_s-prefixed, the hinge column is J itself.
  - `tightJoin_le_edge`: F s J ≤ b and ¬ F s J ≤ s; at k = 2, s = ⊥ this reads ⊥ < F(⊥,J) ≤ e.
  - `middle_le_edgeMeet`: two consecutive tight joins at c → e → f give F s λ_e ≤ e ⊓ f.
  - `atomPin_contra`: the lead's payoff.
  - `edgeJoinFull_top_iff`: audit item 1.
  - Conditional lemmas with refuted hypotheses: `bridge_of_bareIsolation`, `top_mem_two_of_bareIsolation`,
    `edgeJoinBridge_or_rigid`, `joinFull_of_highFull`.

### Exact open targets

- **TopBandK(2)** ⟺ (bi-fixed world) **BridgeAny(2)**: HU_1 ∧ a cycle ⟹ a bridge exists. Open; two encodings on #18.
- **EdgeJoinBridge(2)** (EJB): under HU_1 no cycle is all-bare. Open. It is exact in two encodings on #18 and #14
  (§34.3z³⁷⁸–³⁷⁹) and holds in the three new refuting models. It needs HT at the atoms
  (`s378_edgejoinbridge_hu0_k2_c7_18`).
- **EdgeJoinFull(3)**: silent; no corpus separates it from its single-line form (programme B).

## Ladder audit

Each surviving rung near the target, re-derived from the lemmas it cites:

1. **EdgeJoinFull(k) ⟹ TopBandA(k) uses nothing of J.** `topBandA_of_edgeJoinFull` only discards the localisation
   `r ≤ λ_c ⊔ λ_e`. `edgeJoinFull_top_iff` proves that EdgeJoinFull with J replaced by ⊤ is *exactly* TopBandA's
   contrapositive, given that every cycle has an edge. The placement is correct but is pure weakening: the join location
   is information only a proof can use. At k = 2 under HU_1 and a cycle, EJF(2) = EJB(2) (`aBot_eq_bot_of_cycle_hu2` +
   `mem_one_iff_flat_of_aBot`), as the frontier says.
2. **JoinTop(k) has no live payoff.** Its only proved consequence, `bTop_eq_top_of_joinTop` (b ⊤ = ⊤, DualAB's inside
   case), is free in the residue (`cutMaps_all_of_diagFree_bTop`). JoinTop itself is open, so "contradicting JoinTop"
   is not yet a contradiction. Pointless as a rung.
3. **LimitWitness(2)** (`top_mem_two_of_botDescFull`): payoff proved, hypothesis refuted (`s377_limitwitness_k2_c7_18`).
   Pointless rung.
4. **TopBand(k), TopBandH(k)** (`hu_topOut_of_tk`, `th_of_topOut`): both refuted at k = 2 (`s374_edgegap_hu1_k2_c7_18`),
   and `th_zero` makes TopBandH(2) = UpBandC1(2). Their placements matter only at k = 3.
5. **C1(world) "1 enc" is stale.** C1(world) follows from TopBandK(k) by `c1World_of_topBandK` (TopEntry.lean), and
   TopBandK(2) holds in two encodings on #18 (§34.3z³⁷⁵).
6. **EJB is the only surviving rung between the refuted edge rules and BridgeAny(2).** The four edge-selection
   strengthenings on file all imply EJB and are all refuted: every-edge, BareIsolation(2), TallJoinBridge(2), and
   single-line (which selects the line). EJB is not equivalent to BridgeAny(2): a bridge need not lie below any edge
   join of a given cycle. But it has no proved strengthening left. Any proof of EJB must be global in the cycle.
7. **Tight-join normal form covers less than the bank suggested.** Bank samples had every bare edge tight. The R5 model
   has a bare non-prefixed height-4 join (9 → 14: F(⊥,J) = 11 ≰ J = 52), and the R6 model has a bare tall join
   (22 → 11: h J = 5). `tightJoin_hinge` and its corollaries reach only the tight bare edges.

## Reuse (real names)

- BiFixed.lean: `aBot_eq_bot_of_cycle_hu2`, `mem_one_iff_flat_of_aBot`, `top_mem_two_iff_of_aBot`,
  `top_mem_iff_full_of_bTop`, `topBandK2_iff_bridge`, `noFull_of_top_not_mem`, `c1World_of_topBandA`,
  `bTop_eq_top_of_joinTop`, `row_meets_topDesc`, `topBandA_of_edgeJoinFull`, `c1World_of_edgeJoinFull`,
  `topBandA_hyp_of_world`, `top_mem_two_of_botDescFull`.
- BTopWlog.lean: `cutMaps_all_of_diagFree_bTop`.
- TopEntry.lean: `tight_succ_iff`, `noFlatFull_cycle_world`, `top_mem_two_of_bridge`, `topBandK_hyp_of_world`,
  `c1World_of_topBandK`.
- HUCycle.lean: `hu_of_world`, `cycle_above`, `land_eq_sup_of_not_le`, `noCycleK_cover_hu`.
- PointerCycle.lean: `hingeK_gen_w`. TightCycle.lean: `hingeK_gen`. TightPoly.lean: `meet_lines`. ExitUp.lean:
  `line_eq_sup`. SideEntry.lean: `mem_succ_iff`. LateParent.lean: `eq_of_le_of_height_ge`. GapPotential:
  `height_strictMono`.
- StageNB.lean: `HU`, `hu_topOut_of_tk`, `th_of_topOut`, `th_zero`.
- Brief380.lean: everything listed under "New, this brief".

## Lead programme: AtomPin(2), contradiction mode (unprobed: needs direct proof)

**Candidate lemma (conjectural).** For every finite bounded lattice and monotone F at k = 2, assume HU_0 (HT at ⊥) and
no cycle above an atom. Then every all-bare cycle has an edge c → e and a point a of height ≤ 1 with
a ≤ J = λ_c ⊔ λ_e and F(a, J) ≤ a. The natural choice is a = F(⊥,J) when that is an atom, since F(a,J) ≥ F(⊥,J) ≥ a
by monotonicity, so the condition reads F(a,J) = a.

**Conditional payoff (proved: `atomPin_contra`, Brief380.lean).** Under HU_1 (`HU F H k 1`), no point a of height ≤ 1
below an edge join satisfies F(a,J) ≤ a. HT at a applies with column J, which has height ≥ k+2 by `join_height_ge`.
HU_1 implies HU_0, and it implies "no cycle above an atom" (`noCycleK_cover_hu`). Hence:

  AtomPin(2) ⟹ (HU_1 ⟹ no all-bare cycle) = EJB(2) ⟹ BridgeAny(2) ⟺ TopBandK(2) (bi-fixed world).

**Placement.** AtomPin(2) ⟹ EJB(2). AtomPin localises the HT failure that HU_1 forbids at an edge join and at an atom
below that join. Its weakest form ("an all-bare cycle under HU_0 forces HT to fail at some atom, at some column") is
EJB's contrapositive, a `restatement`. Its strength lies entirely in the localisation (column = an edge join).

**Why this is the inversion.** The certificate is no longer a predicted edge in the HU_1 world. It is an HT failure
forced by the cycle being all-bare *as a whole*, in a world (HU_0) where all-bare cycles exist and can be examined.
The selection question moves to where it can be tested.

**Testability class.** In the HU_1 world AtomPin's hypothesis is vacuous: no all-bare cycle exists wherever EJB holds,
which includes every corpus (two encodings). So it is `vacuous here` under HU_1.

**Relaxation (named).** Drop HT at the atoms and keep HU_0 plus no depth-1 cycle. This is the world of
`s378_edgejoinbridge_hu0_k2_c7_18`, which has an all-bare simple 5-cycle (R1 replay: maximal bare run 5). AtomPin is
finitely refutable there.

**First probe owed.** A bank replay on `s378_edgejoinbridge_hu0_k2_c7_18`: for each edge of each all-bare cycle,
list the points a of height ≤ 1 below J with F(a,J) ≤ a.
- If every all-bare cycle has one: no refutation yet.
- If some all-bare cycle has none: AtomPin is refuted in this form, and the weaker localisation "column B with
  λ_c ≤ B ≤ J" (the hinge's interval) is next.

Then an exact run in the relaxation: cc380 with world HU0 plus a "no cycle above an atom" clause (direct376/cc12-style
CYd forbid) and a rank-certified all-bare cycle. "No pinned atom at any edge join" can be encoded forbid-for-all over the
cycle's edges. Calibrated mutant: the same statement with a restricted to atoms below the *source* row c, or with a
required to equal F(⊥,J) exactly. One of these is likely false on s378; the worker should pick whichever the replay
refutes.

**Counterexample anatomy and room.** An HU_0 model with no depth-1 cycle, an all-bare cycle, and at every edge join J
no atom a ≤ J with F(a,J) ≤ a. Room vector:
- H = 7 (#18, where s378 lives);
- width 18 → 21 (#14);
- cycle length: s378 has 5, and the push is to 6+ (the HU_1 cycles on file have length 6–7);
- descent length: free.

**Mode.** Signature inversion (whole-cycle argument in contradiction mode) with a named relaxation.

**Limit.** It repeats the existential "some edge" inside the relaxation. If the replay shows HT failing at atoms only
away from the edge joins, the lead `collapses onto` EJB's contrapositive. It does not touch fullness directly: it
replaces "find a flat full point" with "find a pinned atom".

**Decisive open step.** In an all-bare cycle with tight prefixed joins, `tightJoin_le_edge` gives ⊥ < F(⊥,J) ≤ e at
every edge, and `middle_le_edgeMeet` gives F(⊥,λ_e) ≤ e ⊓ f. The missing step is to show that some edge's
a = F(⊥,J) is an atom fixed by its own row at J (F(a,J) = a), using that **no** point below J is both flat and full.
That bareness condition is used at every edge, which no previous route did. Non-tight bare joins (R5 and R6 types)
need a separate case.

## Other programmes

### B. k = 3 separation corpus for EdgeJoinFull(3) (set-aside reversal: leave #11 and #18)

- **Candidate.** At k = 3 under HU_2, a corpus on which EdgeJoinFull(3) and its single-line form (EJFl: a full row of
  R_2 below some cycle line) can be told apart.
- **Payoff.** Without one, every k = 3 probe of EJF is silent.
- **Structural reason (scan380, structure only).** At H = 6 every element of height ≥ k+2 = 5 is ⊤ or a coatom. Every
  k = 3 edge join (height ≥ k+2 by `join_height_ge`) is therefore a coatom or ⊤, so #11 cannot separate.
- **R4 (this run).** EJFl(3) under HU_2 on closure 7 14 10 20 #18 is **unsat in 5567 s**: the single-line form holds
  there too. #18 has only one non-coatom height-5 element.
- **Candidates with room** (runs/s1_scan380_k3_corpus.txt, s1b):
  - closure 8 12 10 20 #16 (n 59, eight non-coatom height-5 elements);
  - closure 8 14 10 20 #18 (n 81, width 24);
  - closure 8 14 10 20 #12 (H = 8, n 49);
  - closure 7 18 10 20 #15 and #16;
  - closure 7 20 10 20 #13.

  First owed run: EJFl(3) under HU_2 on closure 8 12 10 20 #16. SAT gives EJF(3) a mutant with power; then EJF(3) on
  the same lattice.
- **Mode.** Set-aside reversal (corpus choice). **Limit.** It delivers a corpus, not a lemma.
- **Verdict now:** `untestable here` on #11 and #18.

### C. Tight-join normal form (proved; normal form)

`tightJoin_hinge`, `tightJoin_le_edge`, `middle_le_edgeMeet` (Brief380.lean): at a join of height k+2 that is
F_s-prefixed, the hinge column is the join itself, and two consecutive such joins pin the middle line below e ⊓ f.
- **Verdict sought:** `normal form`.
- **Limit:** bare edges also occur at non-prefixed joins (R5) and at tall joins (R6), so this covers only the tight
  bare edges. It is the toolkit for the lead's decisive step.

## Probed and refuted this run (banked in cex/; do not carry forward as programmes)

### BareIsolation(2), the first lead: REFUTED (R5)

- **Statement:** under HU_1 (k = 2), no simple cycle has two consecutive bare edges. Payoff proved
  (`top_mem_two_of_bareIsolation`). It held on all 14 banked k = 2 HU_1 cycle models (R1).
- **Refuting model:** `cex/b380_bareisolation_k2_c718_14.json` (closure 7 18 10 20 #14; n 68, H 7, width 21). HU_1
  holds, a ⊥ = ⊥, b ⊤ = ⊤, ⊤ ∈ R_2, 15 bridges.
- **Cycle:** simple 6-cycle [9, 14, 15, 24, 18, 13], with bare edges
  - 9 → 14: J = 52, height 4, F(⊥,J) = 11 ≰ J;
  - 14 → 15: J = 59, height 4, prefixed.

  The other four edges are bridged, so EJB holds.
- **Check:** independent vrf380 (runs/r5v_bareisolation_cex_check.txt).
- **Coordinates:** k 2, H 7, width 21, length 6, bare run 2.

### TallJoinBridge(2), the second lead: REFUTED (R6)

- **Statement:** under HU_1, every cycle edge whose join has height ≥ k+3 has a bridge below the join. Payoff
  (reduction to rigid cycles) proved (`edgeJoinBridge_or_rigid`).
- **Refuting model:** `cex/b380_talljoin_k2_c718_14.json` (closure 7 18 10 20 #14; n 68, H 7). HU_1, a ⊥ = ⊥,
  b ⊤ = ⊤, ⊤ ∈ R_2, 13 bridges.
- **Cycle:** simple 6-cycle [11, 14, 15, 17, 13, 22]. Edge 22 → 11 has J = 63 of height 5, prefixed, F(⊥,J) = 11
  (height 2), and no bridge below.
  - Below J: six full non-flat height-3 points (26, 29, 31, 37, 38, 39) and one flat non-full point (41).
  - Both lines are full and not flat (λ_22 = 38, λ_11 = 31).
  - It is the only bare edge (maximal bare run 1), and EJB holds.
- **Check:** vrf380 (runs/r6v_talljoin_cex_check.txt).
- **Coordinates:** k 2, H 7, width 21, length 6, tall height 5.

### HighFull(2), from frontier §2d: REFUTED (R3)

- **Statement:** in an HU_1 cycle model every x < ⊤ of height ≥ k+2 is full (frontier §2d: "likely incidental to #18;
  unprobed").
- **Refuting model:** `cex/b380_highfull_k2_c7_18.json` (closure 7 14 10 20 #18; n 63, H 7). HU_1, a cycle (shortest
  6), element 43 of height 4 with F(43,⊤) = 61 (height 6). Every edge join is full there, and EJB holds.
- **Check:** vrf380 (runs/r3v_highfull_cex_check.txt).
- **Note:** the bank replay had held on every HU cycle model; this is a case of samples misleading. The weaker
  JoinFull (every edge join full) survives on everything examined, but that is samples only and it has no conditional
  payoff.

## Probe scripts

Common: run from `brief380/runs` with
`PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation`.

- **`probes/cc380.py`**: copy of `direct379/cc19.py` (one-hot lineage; same world flags and stage variables) plus five
  columns.
  - **BP2**: a *simple* cycle certified by a rank function rooted at one row (exactly one root; every row of S has an
    S-edge into the root or to a row of strictly smaller rank, as `direct376/cc12.py` CYQ), with bare edges root → e
    and e → g, where rank g < rank e. So root → e → g → (decreasing) → root is simple, and the §34.3z³⁷⁶ trap is
    avoided. Bare: each bridge r ≤ z forces `Bz(z)`, and the edge forbids `Bz(λ_c ⊔ λ_e)`. SAT refutes
    BareIsolation(2).
  - **BP1** (mutant): one bare edge root → e on a certified simple cycle. SAT refutes every-edge EJB.
  - **TJ**: BP1, plus the root edge's landing pair must join at height ≥ k+3. SAT refutes TallJoinBridge(2).
  - **HF / HF1**: some x < ⊤ of height ≥ k+2 (HF), or ≥ k+1 (HF1, mutant), with F(x,⊤) ≠ ⊤, alongside the
    successor-closed cycle set every column carries.

  Every SAT model is replayed by brute force inside cc380 (simple-cycle DFS, or the non-full list) and dumped to
  `cc380_<cols>_<k>_<world>_<corpus>.json`.
- **`probes/vrf380.py`**: independent brute force written from the statements. It rebuilds the lattice from bitmasks
  and recomputes:
  - monotonicity, a, b, the stages, HU_j, λ, rows, edges and every simple cycle;
  - bridges and bare runs;
  - the failures of BareIsolation, EJB, every-edge, TallJoinBridge and HighFull, and EJF/EJFl at any k.
- **`probes/bankreplay380.py`**: R1, runs vrf380 on every banked model with a cycle.
- **`probes/scan380.py`**: k = 3 corpus scan (structure only).
- **Anatomy, samples only, never evidence:** `probes/anat380*.py` (outputs runs/s0*.txt). These scripts were run on
  fixed models (bank and cex), with no search.

### Runs (budget: five exact runs, all spent)

```
R1 bank replay (vrf380 on bank/index.json) | 61 banked models with a cycle, exact replay on fixed models (a holding
   statement is NOT supported by it) | ∀ models; a failing line refutes exactly
   BareIsolation(2), k=2 HU_1: hypothesis models 14 | candidate failures 0 | mutant (every-edge EJB) failures 4
        (s374_stagec1, s376_linebridge, s376_linefull, s379_edgejoinline) -> silent (bank only); refuted by R5
   HighFull(k), HU_{k-1} cycle models: hypothesis models 24 (14 k=2, 10 k=3) | candidate failures 0 |
        mutant HF1 failures 11 (7 k=2, 4 k=3) -> silent (bank only); refuted by R3
   EJF(k): candidate failures 0 | mutant EJFl failures 3 (s376_lineflat, s376_linefull, s379_edgejoinline; all k=2),
        0 at k=3 -> silent at k=3

R3 HighFull(2) | closure 7 14 10 20 #18 (exact) | ∃ HU_1 model with a cycle and a non-full x<⊤ of height ≥ 4; SAT refutes
   room: H 7, w 18 | anatomy: one non-full element of height ≥ k+2
   HU1: hypothesis models: 1 lattice with models | candidate failures: SAT 2080 s | mutant (HF1): fails on banked
        #18 models -> REFUTED (cex/b380_highfull_k2_c7_18.json, vrf380-checked)

R5 BareIsolation(2) | closure 7 18 10 20 #14 (exact) | ∃ certified simple HU_1 cycle with two consecutive bare edges;
   SAT refutes
   room: H 7, w 21, length free, bare-run constant 2 (one above the isolation bound)
   HU1: hypothesis models: 1 lattice with models | candidate failures: SAT 2368 s | mutant (BP1, every-edge EJB):
        fails on the same model (BP2 ⊂ BP1) -> REFUTED (cex/b380_bareisolation_k2_c718_14.json, vrf380-checked)

R2 BareIsolation(2) on closure 7 14 10 20 #18 (BP2): stopped by the briefer after about 2700 s without a result, once R5
   had settled the question. No verdict on #18. Its slot was used for R6.

R6 TallJoinBridge(2) | closure 7 18 10 20 #14 (exact) | ∃ certified simple HU_1 cycle with an edge whose join has
   height ≥ 5 and no bridge below; SAT refutes
   room: H 7 (tall heights 5, 6), w 21, length free | anatomy: one tall bare edge on a simple cycle
   HU1: hypothesis models: 1 lattice with models | candidate failures: SAT 5394 s | mutant (BP1, threshold k+2):
        fails by search on #14 (R5) -> REFUTED (cex/b380_talljoin_k2_c718_14.json, vrf380-checked)

R4 EJFl(3), the single-line form of EdgeJoinFull(3) | closure 7 14 10 20 #18 at k=3 (exact) | ∃ HU_2 succ-closed S with
   no full row of R_2 below any line; SAT refutes
   room: H 7, w 18 at k=3 | anatomy: a k=3 cycle whose lines avoid every full row of R_2
   HU2: hypothesis models: the HU_2 world with a cycle on #18 at k=3 is satisfiable (frontier §2a TopBandH row: "on
        #18 power comes from HU2-alone SAT"; not re-run here) | EJFl failures: 0 (unsat 5567 s) -> the single-line
        form holds on #18 at k=3. A full row below a line lies below every join containing that line, so EJFl ⟹ EJF:
        EJF(3)'s nearest mutant cannot fail on #18, and every EJF(3) run on #18 is SILENT.

Lead AtomPin(2) | not run (budget spent) | first probe owed: bank replay on s378_edgejoinbridge_hu0_k2_c7_18
   -> silent (needs direct proof)
```

Smoke tests (correctness only, not counted): `runs/cc380_BP2_BP1_HF_HF1_2_none_closure_6_12_9_8.json` and
`runs/smoke_TJ_BP1_none_c6_12.txt`. cc380's replay and vrf380 agree on every model (runs/smoke_TJ_vrf380.txt).

## Pushes owed

- **AtomPin(2):** the s378 replay, then an exact run in the HU_0 + no-depth-1-cycle relaxation on #18 and #14, then a
  second encoding.
- **EJF(3) separation:** EJFl(3) and then EJF(3) on closure 8 12 10 20 #16 (and the other listed lattices).
- **BareIsolation on #18:** open (R2 stopped). Of no consequence for the verdict, but it would say whether width 18
  already lets bare edges cluster.
- The three new models into `bank/` with index entries (worker), and their refutations re-checked in a second encoding.

## Already failed (do not repeat)

- Every single-witness form at one lower element (§34.3z³⁵³–³⁷⁴).
- Every named place for the bridge (§34.3z³⁷⁶, `s376_*`), including "every line flat or full" (`s376_flatorfull`).
- LimitWitness, its dual, and "F(⊥,⊤) a bridge" (`s377_limitwitness_k2_c7_18`).
- Every-edge EJB (bank, §34.3z³⁷⁸); EJB under HU_0 (`s378_edgejoinbridge_hu0_k2_c7_18`); single-line EJB (§34.3z³⁷⁶).
- **New:**
  - BareIsolation(2) (`cex/b380_bareisolation_k2_c718_14.json`): bare edges cluster;
  - TallJoinBridge(2) (`cex/b380_talljoin_k2_c718_14.json`): tall joins can be bare, so the rigid reduction is dead;
  - HighFull(2) (`cex/b380_highfull_k2_c7_18.json`);
  - "bare edges are tight": false (R5, R6);
  - "bare edges never join two full lines": false (R6, 22 → 11).

  Any rule that picks an edge from its own local data is on this list.

## Hard constraints

- **Sharpness.**
  - EJB fails under HU_0 with no depth-1 cycle (`s378_edgejoinbridge_hu0_k2_c7_18`), so HT at the atoms must be used.
    That is exactly where AtomPin's contradiction comes from.
  - TopBand(2) fails (`s374_edgegap_hu1_k2_c7_18`).
  - "HU_1 ∧ a ⊥ = ⊥ ∧ b ⊤ = ⊤ ⟹ bridge" fails without a cycle (`s377_chaingap_k2`), so the cycle must be used.
- **Design rules** (frontier §4, plus checks made here):
  - Full points never lie below a cycle row (§34.3z³⁷⁸).
  - Under HU_0, flat points (F(⊥,r) = ⊥) have height ≤ k+1, because HT at ⊥ gives F(⊥,B) ≠ ⊥ for h B ≥ k+2; so
    bridges have height ≤ k+1.
- **Evidence:** exact runs, a calibrated mutant, bank replay first, room in every dimension. Samples never count.

## Formalization order

1. Audit and payoff lemmas, done in Brief380.lean:
   - `edgeJoinFull_top_iff`, `join_height_ge`;
   - `atomPin_contra`;
   - the conditional lemmas `top_mem_two_of_bareIsolation` and `edgeJoinBridge_or_rigid` (hypotheses refuted; do not
     import them into `lean/Mordor`).
2. Normal form, done: `tightJoin_hinge`, `tightJoin_le_edge`, `middle_le_edgeMeet`.
3. Next, the lead's decisive step in its smallest case: an all-bare cycle of length 4 (triangles are excluded in the
   world, `noTriangleK_world`) with all joins tight. Chain `middle_le_edgeMeet` around the cycle and show some
   F(⊥,J) is an atom pinned at J. The hypothesis "no point below J is both flat and full" must enter here.
4. Then non-tight bare joins (the R5 and R6 types) as a separate case.

No sorry, no new axioms, no native_decide or bv_decide.

## Expected report (one verdict per programme)

- Lead **AtomPin(2)**: `vacuous here` under HU_1 (by EJB on every corpus). Relaxation result owed (s378 replay, then an
  exact run). Payoff `atomPin_contra`: proved. Possible outcomes: `refuted` in the relaxation, then
  `collapses onto` EJB's contrapositive; or `conditional lemma` plus `new conjecture` after pushes. A `proves` in the
  tight length-4 case is the most valuable outcome.
- B (k = 3 corpus): `untestable here` on #11 and #18 (R4). Open on the listed H = 7 and H = 8 lattices.
- C (tight-join normal form): `normal form`.
- BareIsolation(2), TallJoinBridge(2), HighFull(2): `refuted`. Their payoff lemmas are `conditional lemma` with
  refuted hypotheses.

## Frontier corrections

1. §0 line 25: "The next brief is run 48" is stale. Runs 48 and 49 were §34.3z³⁷⁵ and §34.3z³⁷⁷; this is run 50.
2. Ladder line 336: "C1 (world) … 1 enc" is stale. On #18 at k = 2, C1(world) follows from TopBandK(2) (two encodings,
   §34.3z³⁷⁵) by `c1World_of_topBandK`.
3. §2d line 282: "every element of height ≥ k+2 is full … (likely incidental to #18; unprobed)" is **refuted exactly on
   #18** (`cex/b380_highfull_k2_c7_18.json`). Move it to §4.
4. §2b and ladder, EJB on #14: the single-line mutant on #14 was run only in cc17 (ej377e's NCCl on #14 was not run).
   On #14 the candidate rests on two encodings, but the mutant on one.
5. Line 613, §34.3z³⁷⁹ samples: "edges without a join-bridge have a height-4 join with exactly three height-3 points
   below it" fails in `s379_edgejoinline_hu1_k2_c718_14` itself (bare edge 13 → 17 has four). In R6's model the bare
   edge has a height-5 join with seven height-3 points below it.
6. §2d: banked k = 2 HU_1 cycle models number 14, not 13 (s379 added). With the three new models there are 17.
7. Corpora: closure 7 14 10 20 #18 has k = 3 room per the frontier corpora table, but it cannot separate EJF(3) from
   EJFl(3) (R4: EJFl unsat 5567 s), and at H = 6 every k = 3 edge join is a coatom or ⊤. Both #11 and #18 belong under
   "cannot reach" for EJF(3).
8. New refuted routes for §4:
   - BareIsolation(2): #14, width 21, length 6, bare run 2;
   - TallJoinBridge(2): #14, width 21, length 6, join height 5;
   - HighFull(2): #18.

   Unverified anatomy, samples only: over the bank plus the new models, the bare-edge line-type pairs include flat/flat,
   flat/full and full/flat (runs/s0f_anat380f_linetypes.txt), and R6 adds full/full. Bare edges show no line-type
   pattern.
9. Ladder: EJB has no surviving strengthening (audit item 6). Any further EJB rung must be global in the cycle; say so
   beside the EJB entry.
10. "F(⊥,⊤) is a bridge" holds in 13 of 14 banked HU_1 models and in the three new ones. The exception is
    `s377_limitwitness_k2_c7_18`, consistent with §4. Samples only.
