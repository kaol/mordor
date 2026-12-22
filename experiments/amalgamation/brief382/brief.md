# Brief run 51 (brief382): the hub of a cycle, not the place of a pin

## Repository and pin

- Repository `/home/user/mordor`, commit `5b720a7` (`git log --oneline -1`: "§34.3z³⁸¹ corrections: ...").
- No tracked file was edited. Everything written is under `experiments/amalgamation/brief382/`.
- Checked at source for this brief:
  - `docs/frontier.md` (all sections);
  - `docs/rounds/26-v3.7.md` §34.3z³⁷⁷–§34.3z³⁸¹;
  - `experiments/amalgamation/brief380/brief.md` and `brief377/brief.md` (programme C, audit item 6);
  - `lean/Mordor/{HingeSide,EdgeJoin,PointerCycle,BiFixed,HUCycle,TightPoly,StageNB}.lean`;
  - `bank/index.json` and the bank entries s353–s381;
  - `direct381/{cc25,vrf381}.py` and `direct381/runs.txt`.

## Outcome in brief

- **The lead I opened with, HubBridge(2), is refuted.** It said a bridge lies below u = F(⊥,⊤).
  - The refutation is R1, on closure 7 14 10 20 #18: a 7-cycle where row ⊥ descends ⊤ → u → 6 → ⊥ (descent length 3).
  - It failed the way LimitWitness failed. It named one place (↓u), and the descent had room.
  - The model is banked as `cex/b382_hubbridge_hu1_k2_c7_18.json`.
- **The geometric half I proposed, UJoin(2), is refuted in the relaxed world.** It said some edge join lies above u.
  - The refutation is R4, at width 23: a 5-cycle whose traces c ⊓ u use only two of u's three atoms.
  - The model is banked as `cex/b382_ujoin_hu0_k2_c722_18.json`.
  - Its repair, VJoin (some edge join lies above the trace hull v_C = ⋁ c ⊓ u), is **proved whenever h(v_C) ≤ 2**
    (`traceHull_line`). It does not fail on any stored model or on either new model.
- **Lead now: UJB(2), "under HU_1, some edge of every cycle carries u and is not bare".**
  - UJB ⟹ EJB.
  - **It holds with power on #18 (R5, unsat 5786 s).** Its mutant HubBridge is SAT on the same corpus (R1), and its
    strengthening ULine-bridge fails on the stored #18 models.
  - Status: provisional (one encoding, one lattice).
- **Normal forms (proved in Lean):**
  - Every pin atom is F(⊥,B) ≤ u (`pin_eq_botImage`, `pin_le_hub`). So HingeSide's clause a = F(⊥,w) is automatic.
  - A join above u is F_⊥-prefixed, and its hinge column lies in the target interval [λ_e, J] (`hub_edge_hinge`).
  - EJB holds outright when u is a bridge of height 2 (`ejb_of_hubBridge2`).
- **Lean:** `brief382/Hub382.lean`, 10 theorems, no sorry, axioms ⊆ {propext, Classical.choice, Quot.sound}.

## Mission

Replace "where does one edge's pin sit" by the one point that every edge of a cycle is forced to meet, u = F(⊥,⊤).
Let a pigeonhole over all the edges select the edges that pass through u, and ask for fullness only at those edges.

## Failure signature (recomputed from frontier §4, §2c and §34.3z³⁷⁶–³⁸¹)

**The shared assumption.** Every refuted route since §34.3z³⁷⁶ fixes the place of the certificate **per edge, from
that edge's own data**. The places tried were: a line, below a line, above a row, the join J, [λ_c, J], [λ_e, J], and
one hinge orientation. After each counterexample the place is widened:

- AtomPin fell at width 18.
- IntervalPin fell at width 21.
- TargetPin and HingePin fell at width 23, length 6.
- SidePin and HingeSide are the union of the last two places.

**Why the chain is suspect.**
1. Each widening is a union of refuted places. The chain therefore converges to "some pin at some high column". That
   is EJB's contrapositive, a restatement, and the localisation carries no mechanism.
2. A pin statement is vacuous wherever EJB holds (frontier §6). It is tested only in the relaxation, and its truth there
   says nothing about why HU_1 produces fullness.

**Inversion.** Use an object fixed by all edges at once, and test fullness in the HU_1 world itself, where the test is
not vacuous. That object is the hub u = F(⊥,⊤).
- Every row of every cycle meets u (`row_meets_topDesc`, BiFixed.lean). It was proved in §34.3z³⁷⁷ and has been
  unused since.
- Every pin atom lies below u (`pin_le_hub`, new).

**What the runs taught.**
- **R1.** Asking for the bridge *at* u repeats the signature with a global place. HubBridge widens "F(⊥,⊤) is a
  bridge" and LimitWitness, and it fell on the same room dimension (row-⊥ descent length 3). In both #18 models with
  descent 3, the bridges sit at cycle lines and joins, not below u.
- **R4.** Even the selection of edges must not trust u blindly. A cycle can use fewer atoms of u than u has. The
  selector that survives is the cycle's own trace hull.
- **What remains.** u survives as a **selector of edges**, the edges whose join contains it. Fullness is asked only
  there, by UJB.

## Frontier used

### Definitions (restated, k = 2)

- **Setting.** A finite lattice of edge-height ≤ H, and F monotone in both arguments. a x is the gfp of row x; b y is
  the lfp of column y.
- **Stages.** R_0 = ↓⊥ and R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j)).
- **Landing.** λ_q is the first point of height ≤ 3 on the descent (F q)^i ⊤.
- **Rows.** Height-2 elements q < λ_q.
- **Edge c → e.** e ≠ c, e ≤ λ_c and λ_e ≠ λ_c. Then λ_c ⊓ λ_e = e (`meet_lines`).
- **Cycles are taken in S-form**, as in every cc and ej tester of the lineage.
  - S is a nonempty set of rows in which every member has a successor in S (frontier §2: "successor-closed").
  - An S-edge is an edge c → e with c, e ∈ S.
  - "Every such S has an S-edge with P" is equivalent to "every simple cycle has an edge or chord with P".
- **HT and HU.** HT at s: no high B (h B ≥ 4) with F(s,B) ≤ s. HU_j: HT at every s of height ≤ j, above s (`HU`,
  StageNB.lean).
- **Flat, full, bridge.**
  - Flat: F(⊥,r) = ⊥, equivalently b r = ⊥ (`b_eq_bot_iff`).
  - Full: F(r,⊤) = ⊤, equivalently a r = ⊤ (`a_eq_top_iff`).
  - A bridge is both flat and full.
- **Bare.** At an edge, J = λ_c ⊔ λ_e. The edge is bare when no bridge lies below J. A cycle is all-bare when every
  S-edge is bare.
- **Pin.** An atom a and a high B with a ≤ B and F(a,B) ≤ a.
- **Relaxed world.** HU_0 and no cycle above an atom.
- **New names in this brief.**
  - **Hub** u = F(⊥,⊤): the first step of both Kleene chains (row ⊥ down from ⊤, column ⊤ up from ⊥).
  - **Trace** of a row c: c ⊓ u.
  - **Trace hull** of a cycle C: v_C = ⋁_{c∈C} (c ⊓ u), which lies below u.
  - **Hub edge**: an S-edge with u ≤ J.

### Established results used (checked at source)

- **Bi-fixed world.**
  - b ⊤ = ⊤ holds for free on the CutMaps chain (`cutMaps_all_of_diagFree_bTop`, BTopWlog.lean).
  - HU_1 and a cycle force a ⊥ = ⊥ (`aBot_eq_bot_of_cycle_hu2`).
  - Then ⊤ ∈ R_2 ⟺ a bridge exists (`top_mem_two_iff_bridge`), and TopBandK(2) ⟺ BridgeAny(2) (`topBandK2_iff_bridge`),
    both in BiFixed.lean.
- **No cycle above an atom under HU_1** (`noCycleK_cover_hu`, HUCycle.lean).
- **Hinge lemmas.**
  - `hingeK_gen_w` (PointerCycle.lean).
  - `hinge_both` and `sidePin_contra` (HingeSide.lean).
  - `atomPin_contra`, `join_height_ge`, `tightJoin_hinge` and `tightJoin_le_edge` (EdgeJoin.lean).
- **The hub, `row_meets_topDesc`** (BiFixed.lean). Rows p → c above t, with HT at t above λ_p, give some ψ with
  t < ψ ≤ c and ψ ≤ F(t,⊤) ⊔ t. At t = ⊥ this says every row of a cycle meets u.
- **`land_capture_row`** (TightPoly.lean): A ≤ F(⊥,A) ⊔ λ_c ⟹ A ≤ λ_c.
- **New this brief** (`brief382/Hub382.lean`). It compiles with `lake env lean` against `import Mordor` at the pin.
  `#print axioms` gives {propext, Classical.choice, Quot.sound} or a subset, and there is no sorry.
  - `hub_meet`: e ⊓ F(⊥,⊤) ≠ ⊥ at every edge target, for any k. It is `row_meets_topDesc` at t = ⊥ with abstract
    closed lines, so it is a duplicate in content.
  - `pin_eq_botImage`, `pin_le_hub`: under HT at ⊥, a pin (a, B) has F(⊥,B) = a, hence a ≤ u.
  - `hub_line`: the k = 2 pigeonhole. If every row of S meets an element w of height 2 and no sub-cycle lies above an
    atom, some line of S lies above w.
  - `traceHull_line`: `hub_line` for any height-2 v above every trace. In particular VLine holds whenever h(v_C) = 2.
  - `hub_line_hu`: under HU_1, if h(u) = 2, some landing lies above u.
  - `ejb_of_hubBridge2`: **under HU_1, if u is a bridge of height 2, every cycle has an S-edge with a bridge below its
    join.**
  - `prefixed_of_hub_le`: u ≤ J ⟹ F(⊥,J) ≤ J.
  - `hub_edge_hinge`: at a hub edge, the hinge of `hingeK_gen_w` can be taken with T = J. This gives a high w with
    L₀ ≤ w ≤ J and ⊥ ≠ F(⊥,w) ≤ e.
  - `ejb_of_ujoin_hubBridge`: the payoff of the refuted lead. It is now moot.

### Exact open targets

- **BridgeAny(2)**, equivalent to TopBandK(2) in the bi-fixed world: HU_1 and a cycle ⟹ some bridge.
- **EJB(2)**: under HU_1 no cycle is all-bare.
  - It holds with power in two encodings on #18 and #14.
  - It is silent on closure 7 22 11 20 #18.
- **SidePin(2) and HingeSide(2)**: in the relaxed world, every all-bare cycle has an edge with a pin at a column B ≤ J
  above λ_c or λ_e. HingeSide puts it at a hinge column w with F(⊥,w) ≤ λ_c ⊓ λ_e.
  - Both are unsat in two encodings on three lattices.
  - HingeSide's mutant is weak on #18 and #14 (see audit item 8).

## Ladder audit

Each rung near the target was re-derived from the lemmas it cites.

1. **SidePin(2) ⟹ EJB(2) is correct.**
   - HU_1 gives HU_0, and `noCycleK_cover_hu` gives no cycle above an atom.
   - So an all-bare HU_1 cycle would carry a pin, which `sidePin_contra` forbids.
   - **HingeSide(2) ⟹ SidePin(2)** is also correct.
2. **HingeSide's clause a = F(⊥,w) is automatic.**
   - Under HU_0 every pin (a, B) has F(⊥,B) = a (`pin_eq_botImage`): F(⊥,B) ≤ F(a,B) ≤ a and F(⊥,B) ≠ ⊥.
   - So HingeSide(2) is SidePin(2) plus the single clause F(⊥,B) ≤ λ_c ⊓ λ_e = e.
   - The sample in frontier §2d ("every pin found has a = F(⊥,B)") is a theorem.
3. **Every pin atom lies below u** (`pin_le_hub`).
   - Hence HU_1 ⟺ HU_0 ∧ HT-up at the atoms below u.
   - Every pin localisation on file says which high columns have their b-value at an atom of u.
4. **The relaxed world's two hypotheses are exactly the hub's.**
   - HT at ⊥ is the hypothesis of `hub_meet`.
   - "No cycle above an atom" is the hypothesis `hNA` of `hub_line`.
   - This explains on paper why the ablation `s381_targetpin_cc_hu0_k2_c7_18` kills the pin statements: in a cycle
     above an atom t, every trace is at least t.
5. **Placements.**
   - EJB ⟹ BridgeAny(2) ⟺ TopBandK(2) (`topBandK2_iff_bridge`).
   - New: **UJB(2) ⟹ EJB(2)** (the selected edge is non-bare).
   - New: **UJoin ∧ HEB ⟹ UJB** and **VJoin ∧ VEB ⟹ VJB** (trivial; programme A).
   - HubBridge(2) would have implied BridgeAny without edges, but it is refuted (R1).
6. **Pointless proved rungs** (the hypothesis is refuted or the payoff is free):
   - `atomPin_contra`: AtomPin is refuted.
   - `top_mem_two_of_botDescFull`: LimitWitness is refuted.
   - `ejb_of_ujoin_hubBridge`: HubBridge is refuted (this brief).
   - `bTop_eq_top_of_joinTop`: b ⊤ = ⊤ is free.
   - `topBandA_of_edgeJoinFull`: it uses nothing of J (`edgeJoinFull_top_iff`).
   - `sidePin_contra` and `atomPin_contra` are only the definition of HU_1, applied once.
7. **Vacuity.**
   - Pin statements are vacuous under HU_1 wherever EJB holds.
   - UJB is not vacuous: its hypothesis is "HU_1 and a cycle", which has models on #18 and #14.
   - UJoin and VJoin are not vacuous either: they are geometric and have models in both worlds.
8. **HingeSide's mutants are weaker than "holds with power" suggests** (frontier §2b row HingeSide).
   - On #18 the mutant is "pin at J" (`s380_atompin`). A pin at J is a hinge-side pin only if F(⊥,J) ≤ e, which fails
     at non-prefixed joins. So it is a refuted relative, not a refuted strengthening.
   - The same holds on #14 (IntervalPin).
   - Only on closure 7 22 11 20 #18 does the mutant (HingePin) imply HingeSide.
9. **The tight-join normal form reaches the hub edges.**
   - Brief380's programme C (`tightJoin_hinge`, `tightJoin_le_edge`) needs a join that is F_⊥-prefixed and of
     height 4. Hub edges are prefixed (`prefixed_of_hub_le`).
   - In all 7 stored relaxed all-bare models, some bare hub edge has height 4 (`runs/s0c_hubedge_samples.txt`, samples
     only).
   - So the tight prefixed setting that brief380 called restrictive is where the hub puts an edge on those models.

## Reuse (real names)

- **BiFixed.lean:** `row_meets_topDesc`, `aBot_eq_bot_of_cycle_hu2`, `mem_one_iff_flat_of_aBot`,
  `top_mem_two_iff_bridge`, `topBandK2_iff_bridge`, `a_eq_top_iff`, `b_eq_bot_iff`, `prefixed_topDesc_sup`,
  `eq_bot_of_height_zero`.
- **BTopWlog.lean:** `cutMaps_all_of_diagFree_bTop`.
- **TopEntry.lean:** `top_mem_two_of_bridge`.
- **HUCycle.lean:** `noCycleK_cover_hu`, `edgeTarget_above`, `land_eq_sup_of_not_le`, `cycle_above`.
- **PointerCycle.lean:** `hingeK_gen_w`.
- **HingeSide.lean:** `hinge_both`, `sidePin_contra`.
- **EdgeJoin.lean:** `join_height_ge`, `tightJoin_hinge`, `tightJoin_le_edge`, `middle_le_edgeMeet`, `atomPin_contra`.
- **TightPoly.lean:** `land_capture_row`, `meet_lines`.
- **LateParent.lean:** `eq_of_le_of_height_ge`, `height_bot_eq_zero`.
- **StageNB.lean:** `HU`.
- **brief382/Hub382.lean:** `hub_meet`, `pin_eq_botImage`, `pin_le_hub`, `hub_line`, `traceHull_line`, `hub_line_hu`,
  `ejb_of_hubBridge2`, `ejb_of_ujoin_hubBridge`, `prefixed_of_hub_le`, `hub_edge_hinge`.

## Lead programme A: UJB(2), fullness asked only at the edges the hub selects

**Candidate lemma (conjectural).** UJB(2) is the following statement, for every finite lattice and monotone F at
k = 2.
- Assume HU_1.
- Let S be a nonempty set of height-2 rows in which each member has an S-successor.
- Then S has an S-edge c → e with u = F(⊥,⊤) ≤ J = λ_c ⊔ λ_e and some bridge below J.

**Its halves** (each conjectural; UJoin ∧ HEB ⟹ UJB):
- **UJoin(2) under HU_1**: every such S has a hub edge. The relaxed-world form is refuted (R4); the HU_1 form is open.
- **HEB(2)**: under HU_1, every hub edge has a bridge below its join.

**Trace-hull version (the robust form).** Use v_C for u. Since v_C ≤ u, UJB ⟹ VJB.
- **VJB**: under HU_1, every cycle has an edge with v_C ≤ J and a bridge below J.
- **VJoin**: every cycle has an edge with v_C ≤ J. It holds in the relaxed world wherever h(v_C) ≤ 2; see programme B.
- **VEB**: under HU_1, edges with v_C ≤ J have a bridge below J.
- In every stored HU_1 model, and in the R1 model, v_C = u (h v_C = 3 = h u; `runs/s0d_tracehull_bank.txt`), so the
  two versions coincide there.

**Conditional payoff (proved; trivial).**
- UJB(2) ⟹ EJB(2), and likewise VJB(2) ⟹ EJB(2): the selected edge is not bare.
- Hence BridgeAny(2) and TopBandK(2) follow in the bi-fixed world.
- When h(u) = 2 under HU_1, UJoin is a theorem (`hub_line_hu`), so HEB alone gives EJB on those cycles.

**Placement** (UJoin ∧ HEB ⟹ UJB ⟹ VJB ⟹ EJB ⟹ BridgeAny). Its stronger relatives, all refuted:
- **HubBridge(2).** With UJoin it implies UJB. Refuted on #18 by R1.
- **ULine-bridge** (some row c with u ≤ λ_c and a bridge below λ_c). It implies UJB, and it fails wherever ULine
  fails: in all 17 stored HU_1 models, for example `s374_edgegap_hu1_k2_c7_18` on #18.
- **PrefixedJoinBridge** (every S-edge with a prefixed join is non-bare). It implies HEB because hub edges are
  prefixed. It is refuted under HU_1 by six stored models that have bare prefixed S-edges with u ≰ J
  (`runs/s0c_hubedge_samples.txt`, fixed models):
  - on #18: `s374_stagec1_k2_c7_18`, `s376_linebridge_k2_c7_18`, `s376_linefull_k2_c7_18`;
  - on #14: `s379_edgejoinline_hu1_k2_c718_14`, `s380_bareisolation_k2_c718_14`, `s380_talljoin_k2_c718_14`.
- **Every-edge EJB.** Refuted by the same six models.
- So on the stored models, "contains u" is exactly what separates HEB from its refuted prefixed relative.

**Why this inverts the signature.**
- No edge is named in advance. The edge is wherever the traces change, and a cycle cannot avoid a change (`hub_line`).
- No place for the bridge is named either: any bridge below J will do.

**Relaxed reading** (same statement, contradiction mode).
- In the relaxed world, a cycle whose hub edges are all bare carries a pin, and the pin's atom lies below u
  (`pin_le_hub`).
- That hypothesis is weaker than SidePin's all-bare.
- At such an edge J is prefixed, so `hub_edge_hinge` puts high hinge columns in [λ_e, J], and in the other
  orientation in [λ_c, J], with ⊥ ≠ F(⊥,w) ≤ e.
- The R4 model is consistent with this reading: it has no hub edge, and it has pins at all three atoms of u.

**Testability and world.** UJB is finitely refutable in the HU_1 world, and not vacuous there.

**Bank replay** (fixed models, independent brute force; `runs/s0b_vrf382_bank.txt`, `runs/s0c_hubedge_samples.txt`).
- UJB and HEB hold in all 17 stored k = 2 HU_1 cycle models and in the R1 model. No HU_1 model has a bare hub edge.
- Both fail in every stored relaxed all-bare model, as they must.

**Probe report line.**
```
UJB(2) | closure 7 14 10 20 #18, n 63, width 18 (exact; R5, cc382 UJB, unsat 5786 s) | forbid-for-all over S-edges:
  no S-edge has both u ≤ J and a bridge ≤ J; SAT = an HU_1 successor-closed S whose u-carrying edges are all bare
  room reached: width 18, cycle length 7, row-⊥ descent 3, h(u) 3, column-⊤ ascent 2 | anatomy needs: a bare join
  containing u under HU_1 (height ≥ 4)
  HU_1: hypothesis models yes (R1 model; 13 stored on #18) | candidate failures 0 | mutants: HubBridge SAT (R1, same
  corpus, exact search), ULine-bridge fails (stored #18 HU_1 models) -> holds with power; provisional
```

**Counterexample anatomy.** An HU_1 cycle whose every hub edge has a bare join. Such a join contains u (h 3), so it
has height ≥ 4 and is prefixed and bare.
- Bare prefixed joins do occur under HU_1, at heights 4 and 5 in the six models above, but none of them contained u.
- Room vector:
  - width: 18, 21, 23;
  - cycle length: 5–8 reached;
  - row-⊥ descent: 3 reached on #18;
  - h(u): 3 in HU_1;
  - column-⊤ ascent: 2 in every HU_1 model, never pushed;
  - h(v_C): 3 in HU_1.

**Mode.** Signature inversion: a global selector of edges in place of a per-edge place.

**Limit.**
- UJB is a localisation of EJB. It says *at which edges* the bridge is, not *why* HU_1 forces fullness. HEB carries
  the "why".
- HEB is a statement about single edges, and the stored models separate it from the refuted PrefixedJoinBridge only by
  u ≤ J.
- The evidence is one encoding on one lattice.

**Decisive open step (named): HEB at a tight hub edge, in contradiction mode.**
- *Statement.* In the relaxed world, take an S-edge c → e with u ≤ J, h(J) = 4 and J bare. Show that some atom t ≤ u
  has a high column B with b(B) = t.
- *Available.*
  - `tightJoin_le_edge` gives ⊥ ≠ F(⊥,J) ≤ e.
  - `hub_edge_hinge` gives hinge columns in [λ_e, J] and [λ_c, J].
  - F(⊥,J) ≤ u, since J is below ⊤.
- *Missing: the fullness side.* A bare J has F(r,⊤) ≠ ⊤ for every flat r ≤ J. The point u ≤ J is such an r exactly
  when u is flat.
- *Descent-length-2 subcase.* Here u is flat, and HEB needs: a cycle, a hub edge, and F(u,⊤) ≠ ⊤ give a pin.
- *Descent-length-3 subcase.* This is where HubBridge failed. In the R1 model the bridges below the hub join J = 50 are
  the lines λ_8 = 30 and λ_16 = 39.

## Programme B: VJoin(2), the half in which every edge acts (UJoin refuted, repaired)

**Candidate lemma (conjectural).** At k = 2, in the relaxed world (HU_0 and no cycle above an atom), every cycle C has
an edge or chord c → e with v_C = ⋁_{c∈C}(c ⊓ u) ≤ λ_c ⊔ λ_e.

**Proved part** (Lean: `hub_line`, `traceHull_line`). If h(v_C) ≤ 2, some line of C lies above v_C. Proof:
1. Every trace is nonzero (`hub_meet`).
2. h(v_C) = 1 would put all of C above one atom, which the hypothesis forbids.
3. At h(v_C) = 2, two consecutive different traces span v_C inside a line.
4. If the traces never change, the cycle lies above one atom, which the hypothesis again forbids.

This uses every edge at once and names none. **Open: h(v_C) = 3**, where the trace atoms span a height-3 element.

**Why UJoin fell (R4).** UJoin is the same statement with u in place of v_C.
- R4 found a relaxed 5-cycle [8,10,16,15,19] at width 23 with u = 29 of height 3.
- Its traces are 3, 4, 4, 3, 3, so v_C = 3 ⊔ 4 has height 2. It lies below λ_8 = 28, as `traceHull_line` says.
- u lies below no edge join.
- HU_1 fails in that model: HT fails at all three atoms 2, 3, 4 below u, at 9 high columns.
- The atom 2 is below u but is no trace, so the cycle never "sees" it.

**Payoff.** VJoin ∧ VEB ⟹ VJB ⟹ EJB. Already proved: EJB(2) holds when u is a bridge of height 2
(`ejb_of_hubBridge2`). That case does not occur in the stored HU_1 models, all of which have h(u) = 3.

**Placement.**
- VLine (some line above v_C) ⟹ VJoin ⟸ UJoin.
- UJoin is refuted (R4), and it is VJoin's calibrated mutant on closure 7 22 11 20 #18 (exact search, same corpus).
- VLine fails wherever h(v_C) = 3, for example in all 17 stored HU_1 models and in `s381_targetpin_hu0_k2_c722_18`.
  It is a second mutant.

**Bank replay** (fixed models; `runs/s0d_tracehull_bank.txt`).
- VJoin fails on no stored k = 2 model with a cycle, and on neither new model, whatever the world.
- In every stored HU_1 model v_C = u.
- **Observation, samples only.** "Under HU_1 the traces of every cycle span u" (TraceFull) holds on all 17 stored
  models and the R1 model. If TraceFull holds, UJoin and VJoin coincide under HU_1.

**Status.** Silent: no exact run (the budget was spent). It is ready for one, with UJoin's R4 model as the calibrated
mutant on the same corpus.

**Counterexample anatomy.** h(v_C) = 3 and cycle length ≥ 6, with three trace atoms in runs of length ≥ 2 so that no
three consecutive traces span v_C. Example of such runs: `s374_edgegap` has traces 1, 7, 7, 6, 6, 1; there the hub
edge is a height-4 join containing two lines and u.

**Mode.** Signature inversion: a pigeonhole over all edges.

**Limit.** It is geometry only, and gives EJB only together with VEB.

**Decisive open step.** At h(v_C) = 3, show that a run of equal traces forces an edge whose join contains v_C, or
exhibit the anatomy above.

## Programme C: SidePin and HingeSide through the hub (normal forms, proved)

**Statements** (under HU_0).
- (i) Every pin (a, B) has a = F(⊥,B) ≤ u (`pin_eq_botImage`, `pin_le_hub`).
- (ii) HingeSide(2) ⟺ SidePin(2) + "F(⊥,B) ≤ e" (audit item 2).
- (iii) At every hub edge J is prefixed (`prefixed_of_hub_le`), and hinge columns exist in both [λ_e, J] and [λ_c, J]
  with ⊥ ≠ F(⊥,w) ≤ e (`hub_edge_hinge`).

**Restricted pin statements.**
- "Some hub edge of every all-bare cycle has a pin in [λ_e, J]" is TargetPin restricted to hub edges. It is refuted by
  `s381_targetpin_hu0_k2_c722_18`, which has no target pin at any edge.
- HingeSide restricted to hub edges is open.

**Consequence.**
- If VJoin and VEB hold, EJB follows with no pin localisation at all.
- If VEB fails, its counterexample is an HU_1 cycle with a bare join containing v_C. No stored model has one, so it
  would be a new kind of object for the pin route.

**Mode.** Ladder audit.

**Verdict sought.** Normal form for (i)–(iii).

**Limit.** No new probe. The HingeSide push to a wider lattice (frontier §8, owed item 1) is still owed.

## Probe scripts

All runs start in `brief382/runs` with
`PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation`.

### `probes/cc382.py`

It is `direct381/cc25.py` plus six columns. The base lineage uses:
- a one-hot F with a down-set shadow;
- rows and landings by one-hot descents;
- the HU worlds;
- CC's order certificate for "no cycle above an atom".

Every column prints its SAT meaning in the header. Every SAT model is replayed by a brute-force assert and dumped to
`cc382_<cols>_<k>_<world>_<corpus>.json`.

- **HBU.** A successor-closed S, plus for every r ≤ u: ¬(F(⊥,r) = ⊥ ∧ F(r,⊤) = ⊤). This is one clause
  ¬f(⊥,⊤,w) ∨ ¬f(⊥,r,⊥) ∨ ¬f(r,⊤,⊤) per pair r ≤ w. SAT refutes HubBridge(2).
- **HBS and UBR** are HubBridge's mutants: a bridge strictly below u, and u is a bridge.
- **UJN.** S, CC's certificate, and for every S-edge with landings z1, z2: ¬Uz(z1 ⊔ z2). Uz(z) is forced by f(⊥,⊤,w)
  for each w ≤ z. SAT refutes UJoin(2).
- **ULN.** ¬Uz(λ_c) for every c ∈ S, the ULine mutant.
- **UJB.** S, Bz(z) forced by every bridge r ≤ z, and for every S-edge ¬Uz(J) ∨ ¬Bz(J). SAT refutes UJB(2).
- Every column is global or forbid-for-all over S-edges, so the §34.3z³⁷⁶ trap does not arise.

### Other scripts

- **`probes/vrf382.py`** is an independent brute force, written from the statements. It builds its own lattice from
  the bitmasks and shares no code with cc382 or separator_stages. It checks:
  - monotonicity, HU_0, HU_1, u, bridges, rows, edges and every simple cycle;
  - "no cycle above an atom", by Kahn's algorithm per atom;
  - per cycle: HubMeet, UJoin, ULine, UJB (edges and chords) and all-bare;
  - globally: HubBridge, the row-⊥ descent and the column-⊤ ascent.
- **`probes/bankreplay382.py`, `probes/hubedge382.py`, `probes/tracehull382.py`** replay fixed models. Their outputs
  are `runs/s0_bankreplay382.txt`, `runs/s0c_hubedge_samples.txt` and `runs/s0d_tracehull_bank.txt`. A failing line
  refutes the statement on that model; a holding line is not support.
- **Anatomy (samples only):** `probes/anat382.py` and `probes/anat382b.py`.

### Runs

Budget: five launches, at most four at once. The full log is in `runs/runs.txt`.

```
R1 HubBridge(2) | closure 7 14 10 20 #18 (n 63, w 18), exact | SAT = HU_1 cycle, no bridge ≤ u
   HU_1: models yes | candidate failures 1 (SAT 3404 s) | mutant not needed -> refuted
   (cex/b382_hubbridge_hu1_k2_c7_18.json; vrf382 agrees)
R2 HubBridge(2) | closure 7 18 10 20 #14 (w 21) | stopped at ~65 min, moot after R1: no result
R3 HubBridge(2) | closure 7 22 11 20 #18 (w 23) | stopped at ~65 min, moot after R1: no result
R4 UJoin(2) | closure 7 22 11 20 #18 (n 69, w 23), exact | relaxed world; SAT = S with no S-edge join ≥ u
   relaxed: models yes | candidate failures 1 (SAT 6768 s) | mutant ULine fails (s381_targetpin, same corpus) -> refuted
   (cex/b382_ujoin_hu0_k2_c722_18.json; vrf382 agrees)
R5 UJB(2) | closure 7 14 10 20 #18 (n 63, w 18), exact | HU_1; SAT = S whose u-carrying edges are all bare
   HU_1: models yes | candidate failures 0 (unsat 5786 s) | mutants: HubBridge SAT (R1), ULine-bridge fails (stored)
   -> holds with power on #18; provisional
```

**Smoke tests (not counted).**
- `cc382.py 2 HBU,HBS,UBR,UJN,ULN none closure 6 12 9 8`: vrf382 agrees with every model.
- `cc382.py 2 UJB none closure 6 12 9 8`: replay asserts pass.

## Pushes owed

- **UJB(2)**:
  - a second encoding (ej lineage, written from the statement);
  - closure 7 18 10 20 #14 (width 21), with HubBridge or ULine-bridge as the mutant. ULine-bridge fails on the stored
    #14 HU_1 models (`s379_edgejoinline_hu1_k2_c718_14`);
  - closure 7 22 11 20 #18 (width 23), but first a vacuity run (CY under HU1). No HU_1 cycle model from that lattice
    is stored, and EJB and EJL are both unsat there;
  - room: column-⊤ ascent ≥ 3 under HU_1 has never been reached by any run.
- **HEB(2)**: an exact run with a designated hub edge. A designated edge is an "exists" column, so it needs a rank
  certificate putting the edge on a cycle (the §34.3z³⁷⁶ trap). Mutant: PrefixedJoinBridge (stored models on #18 and
  #14).
- **VJoin(2)**: an exact run on closure 7 22 11 20 #18 in the relaxed world (mutant: UJoin, R4 SAT), then #18 and #14.
  If it holds, a second encoding.
- **TraceFull(2)** (samples only): an exact run under HU_1 on #18. A SAT model means a cycle whose traces miss an atom
  of u.

## Already failed (do not repeat)

**Refuted in earlier rounds.**
- Every single named place for the forced bridge at k = 2 (§34.3z³⁷⁶, `s376_*`).
- CycleBridgeK(2) (`s375_cyclebridgek_k2_c7_18`).
- LimitWitness(2), its dual, and "F(⊥,⊤) is a bridge" (`s377_limitwitness_k2_c7_18`).
- Every-edge EJB and single-line EJB (§34.3z³⁷⁶, §34.3z³⁷⁸).
- BareIsolation, TallJoinBridge and HighFull (`s380_*`).
- Every C1 rung that allows ⊤ ∈ R_k at k = 2 (`s374_*`).
- **Pin localisations in the relaxed world:**
  - AtomPin (`s380_atompin_hu0_k2_c7_18`, width 18, length 5);
  - IntervalPin (`s380_intervalpin_hu0_k2_c718_14`, width 21, length 7);
  - TargetPin and HingePin (`s381_targetpin_hu0_k2_c722_18`, width 23, length 6);
  - any pin statement without "no cycle above an atom" (`s381_targetpin_cc_hu0_k2_c7_18`).

**New this brief (exact search).**
- **HubBridge(2).** "HU_1 and a cycle ⟹ a bridge below u" is refuted by R1.
  - Lattice: closure 7 14 10 20 #18, width 18. Cycle: [8,16,20,21,18,17,9], length 7.
  - u = 38 is full but not flat; the row-⊥ descent is 62 → 38 → 6 → 0 and the column-⊤ ascent is 0 → 38 → 62.
  - No bridge lies below u, yet EJB, UJoin and UJB all hold.
  - It is stored as `cex/b382_hubbridge_hu1_k2_c7_18.json`.
  - With it fall its relaxed reading ("relaxed world, a cycle and no bridge below u ⟹ a pin") and every strengthening:
    "u is a bridge", and "u is full and flat".
  - **Sharpness lesson:** SidePin's "all-bare" cannot be weakened to "no bridge below u". Bareness must be used at
    edges.
- **UJoin(2) and ULine(2) in the relaxed world.** Refuted by R4.
  - Lattice: closure 7 22 11 20 #18, width 23. Cycle: [8,10,16,15,19], length 5.
  - Two trace atoms span only height 2.
  - It is stored as `cex/b382_ujoin_hu0_k2_c722_18.json`.

**New this brief (stored models, exact on those models).**
- **ULine(2) under HU_1**: it fails in all 17 stored HU_1 models, for example `s374_edgegap_hu1_k2_c7_18` and
  `s379_edgejoinline_hu1_k2_c718_14`.
- **"A bridge strictly below u"** (HBS): u is a bridge in 16 of the 17 stored HU_1 models, and in 12 of those it is
  the only bridge below u. Examples: `s375_cyclebridgek_k2_c7_18`, `s379_edgejoinline_hu1_k2_c718_14`.
- **PrefixedJoinBridge** under HU_1: refuted by the six models listed in programme A.
- **TargetPin restricted to hub edges**: refuted by `s381_targetpin_hu0_k2_c722_18`.

## Hard constraints

**Sharpness.**
- EJB fails under HU_0 with no depth-1 cycle (`s378_edgejoinbridge_hu0_k2_c7_18`).
- Every pin statement fails without "no cycle above an atom" (`s381_targetpin_cc_hu0_k2_c7_18`). So does UJoin
  (`s374_tripleexists_k2_c7_18`, HU_0).
- "HU_1 ∧ a ⊥ = ⊥ ∧ b ⊤ = ⊤ ⟹ bridge" fails without a cycle (`s377_chaingap_k2`).
- Bridges below u are not forced (R1), so a proof of EJB must take its bridge from an edge join or a line.
- The hub may hold atoms that no row of the cycle meets (R4). Any selector of edges must be built from the traces.

**Design rules** (frontier §4). A C1 proof must use an entry clause of `tight_succ_iff`. At k = 2, in the bi-fixed
world, that clause is the existence of a bridge.

**Order facts.**
- Full points are upward closed, and flat points downward closed.
- A full point never lies below a cycle row (§34.3z³⁷⁸).
- Hub edges are prefixed (`prefixed_of_hub_le`).

**Evidence.** Exact runs, a calibrated mutant, bank replay first, and room in every dimension. Samples never count.

## Formalization order

1. **Done** (`brief382/Hub382.lean`, standard axioms only): `pin_eq_botImage`, `pin_le_hub`, `hub_meet`, `hub_line`,
   `traceHull_line`, `hub_line_hu`, `ejb_of_hubBridge2`, `prefixed_of_hub_le`, `hub_edge_hinge`. The now-moot
   `ejb_of_ujoin_hubBridge` is also there. `hub_meet` duplicates `row_meets_topDesc` (t = ⊥) in content; keep one when
   installing.
2. **VJoin at h(v_C) = 3.** First the case where some row lies below u, so that its trace is the row. Then the
   run-of-two case.
3. **HEB at a tight hub edge, descent length 2.** A cycle, a hub edge J with h J = 4, and F(u,⊤) ≠ ⊤ should give a
   pin. `tightJoin_le_edge` and `hub_edge_hinge` supply F(⊥,J) ≤ e and F(⊥,w) ≤ e.

No sorry, no new axioms, no native_decide, no bv_decide.

## Expected report (one verdict per programme)

- **HubBridge(2)**, the opening lead: `refuted` (R1, `cex/b382_hubbridge_hu1_k2_c7_18.json`). Its payoff
  `ejb_of_ujoin_hubBridge` is a `conditional lemma` with a refuted hypothesis.
- **A, UJB(2)**: `provisional`. It holds with power on #18 in one encoding. Owed: a second encoding, #14, and
  closure 7 22 11 20 #18 after a vacuity run.
  - Expected ladder update: UJB placed between EJB and HEB ∧ UJoin, with no Lean beyond the trivial payoff.
  - If a push refutes it, the counterexample is an HU_1 cycle whose hub edges are bare, which is new for the pin route.
- **B, UJoin(2)**: `refuted` in the relaxed world (R4).
- **B, VJoin(2)**: `conditional lemma` plus `silent`. It is proved for h(v_C) ≤ 2 (`traceHull_line`). The case
  h(v_C) = 3 is open, with no exact run yet and the calibrated mutant ready.
  - Under HU_1 its open case is the only case met on the stored models.
- **C**: `normal form` (`pin_eq_botImage`, `pin_le_hub`, `prefixed_of_hub_le`, `hub_edge_hinge`). TargetPin restricted
  to hub edges `collapses onto` TargetPin, which is refuted.
- **Special case of the target**: EJB(2) when F(⊥,⊤) is a bridge of height 2: `proves` (`ejb_of_hubBridge2`). Its
  hypothesis occurs in no stored HU_1 model.

## Frontier corrections

1. **§2d pin anatomy.** "Every pin found has a = F(⊥,B)" is a theorem under HU_0 (`pin_eq_botImage`), and so is
   "a ≤ F(⊥,⊤)" (`pin_le_hub`). Move both to Established and drop the samples label.
2. **§2b, HingeSide row.** The mutants on #18 (pin at J) and #14 (λ_c orientation) are refuted relatives, not refuted
   strengthenings of HingeSide (audit item 8). Only the closure 7 22 11 20 #18 mutant (HingePin) implies it. State the
   power accordingly.
3. **Room vector.** Add three dimensions:
   - the column-⊤ ascent length: 2 in every stored HU_1 model, and 3 in `s381_targetpin`;
   - h(F(⊥,⊤)): 3 in every stored HU_1 model;
   - the trace-hull height h(v_C): 2 in R4 against h(u) = 3.
   The descent length 3 has now refuted two statements on #18 (LimitWitness, HubBridge).
4. **§2a tools line.** `row_meets_topDesc` is listed as a tool. It is the only proved statement that ties every cycle
   row to one global point, and this brief builds on it, so list it as a structural fact (with `hub_meet`).
5. **§34.3z³⁷⁷ wording.** "The dual (u = 38, end of column ⊤'s ascent, flat) ... fail[s]" is ambiguous.
   - In `s377_limitwitness_k2_c7_18`, 38 = F(⊥,⊤) is the last point before ⊤ on column ⊤'s ascent (0 → 38 → 62).
   - It is full and **not** flat: F(⊥,38) = 6.
   - So what fails there is "u is flat" (and "u is a bridge"). "u is full" holds there, and in all 17 stored HU_1
     models and the R1 model. "F(⊥,⊤) is full" under HU_1 is not refuted anywhere.
6. **brief380 §2 phrase** "bare edges occur ... at non-prefixed joins". This is true but easily misread as "bare joins
   are non-prefixed". In the stored relaxed all-bare models most bare joins are prefixed (`runs/s0c_hubedge_samples.txt`),
   and every hub edge is prefixed (`prefixed_of_hub_le`).
7. **Bank entries to add:**
   - `cex/b382_hubbridge_hu1_k2_c7_18.json` (refutes HubBridge(2); width 18, length 7, descent 3);
   - `cex/b382_ujoin_hu0_k2_c722_18.json` (refutes UJoin(2) and ULine(2) in the relaxed world; width 23, length 5,
     trace hull of height 2).
