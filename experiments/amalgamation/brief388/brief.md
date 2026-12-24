# Brief run 53 (brief388) — TraceHingeJoinTop(2): what the gluing reads

## 1. Repository and pin

- Repository `/home/user/mordor` (kaol/mordor), read at commit `d48da04` ("§34.3z³⁸⁷ direct round: …"). Nothing was
  checked out, committed or edited outside `experiments/amalgamation/brief388/`.
- Written here: `brief.md` (this file), `HingeRegion388.lean`, `probes/` (copied testers `cc390.py`, `cc393.py`,
  `ej389.py`, `vrf389.py` unchanged; new `cc395.py`, `ej390.py`, `vrf388.py`, `vrfx388.py`, `anat388.py`,
  `anat388b.py`, `anat388c.py`, `anat388d.py`, `hypmod388.py`), `runs/` (logs), `cex/` (refuting models as JSON).

## 2. Mission

Since the per-edge hinge outputs with HU_0 do not force J = ⊤ (a stored width-23 model), find and probe the HT
instances a proof of TraceHingeJoinTop(2) must consume: the whole hinge regions [λ_c, U_ce] (lead), one joint chain
per atom from T_joint, or HU_0 only through the hub hinge outputs.

## 3. Frontier

### 3a. Established results used (checked at source)

- `hingeK_gen` (TightCycle.lean:32), `hingeK` (TightCycle.lean:87): at an edge with lines L₀, L₁, s of height k−1 below
  b ≤ L₀ ⊓ L₁, HT at s at high columns above L₀ and both lines F_s-closed: for every F_s-prefixed T ≥ L₀ ⊔ L₁,
  b ≤ F(s,T) ⊔ s. `hingeK_gen_w` (PointerCycle.lean:128) also returns the hinge column w.
- `noClosedCycleK` (TightCycle.lean:99), `noCycleK_cover` (TightCycle.lean:150): no cycle over one s of height k−1;
  `noClosedCycleK_upL` (EdgePolygon.lean:75): HT needed only above lines.
- `land_capture_row` (TightPoly.lean:32): s ≤ x, c below row x's landing, A ≤ F(s,A) ⊔ landing ⟹ A ≤ landing.
- `hub_meet` (Hub.lean:32): HT at ⊥ above L₀ ⟹ e ⊓ F(⊥,⊤) ≠ ⊥ at every edge target. `pin_eq_botImage`,
  `pin_le_hub` (Hub.lean:47, 56).
- `changeLine_flat_land` (TraceClose.lean:48), `edge_le_hubDesc` (TraceClose.lean:82), `hubPrefixTop_of_joinTop`
  (TraceClose.lean:112), `fullU_of_certified` (TraceClose.lean:122): FullU from HubPrefixTop when every row is below
  W = F(u,⊤) or is certified. Certified means: an in-edge p → c and a trace atom t ≤ p ⊓ c ⊓ u with HT at t at every
  high B ≥ λ_p.
- `topBandA2_of_fullU_resLine`, `c1World_of_fullU_resLine` (HubSplit.lean:28, 40).
- Exact evidence (frontier §2b, checked against `direct387/runs.txt`, `direct386/runs.txt`): TraceHingeJoinTop(2)
  with acyclicity (JTM) is unsat in two encodings on #18 and #14. Without acyclicity (JTMn) it is unsat in cc on #18
  (3599 s) and #14 (5287 s). JTMb is refuted (`s387_jtmb_hu0_k2_c718_14`, and `s386_jte` on #18). Dropping HU_0 is
  refuted (`s387_jtl_nohu0`, `s387_jtlu_nohu0`).

### 3b. New here (proved in Lean, `HingeRegion388.lean`, standard axioms only)

- `hingeTop F s L₀ L₁ := sInf {T | L₀ ≤ T ∧ L₁ ≤ T ∧ F s T ≤ T}` (the region top U).
- **`hingeK_gen_U`, `hingeK_U`**: `hingeK_gen` and `hingeK` with HT at s assumed only on the **hinge region**
  {B | k+1 < h B, L₀ ≤ B ≤ hingeTop F s L₀ L₁}. The proof of `hingeK_gen` applies HT at one column w ∈ [L₀, U] and
  nowhere else.
- **`noClosedCycleK_region`, `noCycleK_cover_region`**: no nonempty set of height-k points over one s of height k−1
  in which each point has a successor and a predecessor, the lines are F_s-closed (landing form: automatic), and HT at
  s holds only on the hinge regions [L p, U(p,c)] of the edges p → c of the set. This needs no acyclicity clause. It
  is the one-atom case of JTMU(2) below: it rules out the configuration outright, not only J < ⊤.
- **`hubHinge_region`**: HT at ⊥ on the hinge region gives e ⊓ F(⊥,T) ≠ ⊥ at every F_⊥-prefixed T ≥ L₀ ⊔ L₁ (HB).
- **`jointPrefixTop_of_joinTop`, `hubPrefixTop_of_jointPrefixTop`**: JoinTop ⟹ JointPrefixTop ⟹ HubPrefixTop, when
  the atoms are below u.
- `#print axioms`: `propext, Classical.choice, Quot.sound` (two lemmas use only `propext, Quot.sound`). Log:
  `runs/lean_HingeRegion388.txt`, no errors or warnings.

### 3c. Definitions (k = 2)

- Rows: height-2 q < λ_q. Lines λ_c (height 3); S-edge c → e iff e ≤ λ_c, λ_e ≠ λ_c (then λ_c = c ⊔ e). S is a
  nonempty successor-closed row set. J = ⋁_{c∈S} λ_c. u = F(⊥,⊤) (the hub).
- Trace atom: an atom t ≤ u below a row of S. A trace-meet edge (c,e,t): an S-edge with t ≤ c ⊓ e ⊓ u. A change edge
  has c ⊓ e ⊓ u = ⊥.
- U_ce(t) := hingeTop F t λ_c λ_e = the least T ≥ λ_c ⊔ λ_e with F(t,T) ≤ T. The hinge region of (c,e,t) is the set
  of high B with λ_c ≤ B ≤ U_ce(t).
- T_joint := the least T ≥ J with F(t,T) ≤ T for every trace atom t. It exists and is unique: the qualifying set
  contains ⊤ and is meet-closed.
- HU_0: F(⊥,B) ≠ ⊥ at every high B (h B ≥ 4). Pin (t,B): F(t,B) ≤ t.
- **TraceHingeJoinTop(2)** (JTMn, the target): HU_0 ∧ [no pin (t,B) at high B ≥ λ_c, for every trace-meet edge
  (c,e,t) of S] ⟹ J = ⊤.
- **JTMU(2)** (lead): HU_0 ∧ [no pin (t,B) on the hinge region of each trace-meet edge (c,e,t)] ⟹ J = ⊤.
- HO (HingeOut): for every trace-meet edge (c,e,t) and every T ≥ λ_c ⊔ λ_e with F(t,T) ≤ T: e ≤ F(t,T) ⊔ t.
  HOW: at each trace-meet edge there is a hinge column w of `hingeK_gen_w` with T = U_ce(t). LP: no pin at P_c, the
  last high point of row c's descent.
- JD / JDu: no pin (t,B) at the high points B (JDu: B ≥ t) of the F_t-descent T_joint, F(t,T_joint), … of each trace
  atom t.
- HB: for every S-edge c → e and every T ≥ λ_c ⊔ λ_e with F(⊥,T) ≤ T: e ⊓ F(⊥,T) ≠ ⊥ (the conclusion of `hub_meet`
  at T). HJ: F(⊥,B) ≠ ⊥ only at high B ≥ J.
- JointPrefixTop: every T ≥ J with F(t,T) ≤ T for all trace atoms t is ⊤.

### 3d. Exact open targets

TraceHingeJoinTop(2) (lead target). Downstream of it: TraceLineJoinTop(2) ⟹ TraceJoinTop(2) ⟹ HubPrefixTop(2).
With ChangeRowW(2) this gives TraceFullU(2) ⟹ FullU(2). With ResLine(2) it gives TopBandA(2) ⟹ C1 in the world at
k = 2. Open alongside: ChangeRowW(2), TraceResChange(2).

## 4. Ladder audit

Each placement was re-derived from the statements:

- JTMU(2) ⟹ TraceHingeJoinTop(2): the hinge region of (c,e,t) is a subset of {B ≥ λ_c}, so the JTMU hypothesis is
  weaker. [trivial]
- TraceHingeJoinTop ⟹ TraceLineJoinTop: λ_c is the line of a row containing t, so the hypothesis is weaker again. It
  also carries no acyclicity clause. [trivial]
- TraceLineJoinTop ⟹ TraceJoinTop [trivial].
- TraceJoinTop ⟹ HubPrefixTop [P `hubPrefixTop_of_joinTop`]. Finer: JoinTop ⟹ JointPrefixTop ⟹ HubPrefixTop
  [P `jointPrefixTop_of_joinTop`, `hubPrefixTop_of_jointPrefixTop`, this brief].
- HubPrefixTop ∧ ChangeRowW ⟹ TraceFullU [P `fullU_of_certified`]. TraceFullU ⟹ FullU: under HU_1 there is no cycle
  above an atom (`noCycleK_cover_hu`) and HT-up holds at the atoms. ResLine ∧ FullU ⟹ TopBandA(2)
  [P `topBandA2_of_fullU_resLine`] ⟹ C1(world) [P `c1World_of_fullU_resLine`].

Findings:

1. **The conclusion J = ⊤ is stronger than the chain uses.** Downstream only HubPrefixTop is read, and JointPrefixTop
   lies in between. A proof of the lead may aim at T_joint = ⊤. This does not rescue the hinge-output route:
   `cex/b388_hingeglue_hu0_k2_c722_18.json` has HU_0, HO, HOW and JTMb, with T_joint = T_u = 67 ≠ ⊤.
2. **TraceHingeJoinTop's hypothesis is wider than what `hingeK` reads.** `hingeK_U` shows the hinge reads HT only on
   [λ_c, U_ce]. The frontier's phrase "the per-edge input of `hingeK`" (§2b, TraceHingeJoinTop row) is therefore inexact (§14).
3. `fullU_of_certified`'s certification clause asks for HT at t at every high B ≥ λ_p (JTM shape). A region form (HT
   on [λ_p, ⊤-region]) is not stated. It is needed only if the lead replaces JTM on the whole chain. Formalization
   item 3.
4. Pointless proved rungs, for this target:
   - `bTop_eq_top_of_joinTop`: its payoff DualAB is not needed, since b ⊤ = ⊤ is free (frontier §3, §34.3z³⁸⁰ audit).
   - `ejb_of_hubBridge2`: needs u to be a bridge of height 2, which is never forced (HubBridge is R).
   - `top_mem_two_of_botDescFull`: LimitWitness is R.
   - `noCycleK_world_of_meetCycle`, `_of_mcc`, `_of_lmcc`, `_of_edge`: their hypotheses are R.

   `edge_le_hubImage` is the T = ⊤ case of `edge_le_hubDesc` (subsumed, not pointless). The JoinTop(2) rung under
   HU_1 (§34.3z³⁷⁷) has no live payoff, as the frontier says. The trace forms are live only through HubPrefixTop.
5. Failure signature, recomputed: every refuted route either names one place (one column per edge, or a fixed column
   set: TargetPin, HingePin, JTMb, JT4, JTE/JTX, JTLJ, TraceFullU↓W), or reads one row F_s at a time and then hopes the
   per-row outputs glue. `hingeK_gen_w` hands out one column per edge. The c722 model shows that the per-edge outputs
   (HO, HOW, LP: one column or one consequence per edge) are all consistent with J < ⊤. **Inversion:** stop asking
   which output the hinge hands over. Ask which HT instances the theorem consumes. These are either whole regions per
   edge (Programme A) or one joint chain per atom built from the joint bound T_joint, taken with the hinge outputs
   (Programme B).

## 5. Reuse

`hingeK_gen`, `hingeK`, `noClosedCycleK`, `noCycleK_cover` (TightCycle.lean); `hingeK_gen_w`, `closing_at`,
`pointerForm` (PointerCycle.lean); `land_capture_row`, `meet_lines` (TightPoly.lean); `hub_meet`, `pin_eq_botImage`,
`pin_le_hub`, `hub_edge_hinge` (Hub.lean); `changeLine_flat_land`, `edge_le_hubDesc`, `hubPrefixTop_of_joinTop`,
`fullU_of_certified` (TraceClose.lean); `edge_le_hubImage` (HubSplit.lean); `row_meets_topDesc`,
`prefixed_topDesc_sup` (BiFixed.lean). New: `hingeTop`, `hingeK_gen_U`, `hingeK_U`, `noClosedCycleK_region`,
`noCycleK_cover_region`, `hubHinge_region`, `jointPrefixTop_of_joinTop`, `hubPrefixTop_of_jointPrefixTop` (`brief388/HingeRegion388.lean`).

## 6. Lead programme A — RegionJoinTop: HT exactly on the hinge regions

**Candidate JTMU(2).** For every complete lattice of edge-height ≤ H, every monotone F, k = 2, every nonempty
successor-closed set S of rows:
HU_0 ∧ (∀ trace-meet edge (c,e,t) of S, ∀ B with h B ≥ 4 and λ_c ≤ B ≤ hingeTop F t λ_c λ_e: ¬ F(t,B) ≤ t)
⟹ ⋁_{c∈S} λ_c = ⊤.

- **Conditional payoff.** JTMU ⟹ TraceHingeJoinTop (the hypothesis region is smaller) ⟹ TraceLineJoinTop ⟹
  TraceJoinTop ⟹ HubPrefixTop. Then `fullU_of_certified` with ChangeRowW gives TraceFullU ⟹ FullU. All steps after
  the first are proved, or trivial monotonicity of the hypothesis.
- **Placement.** JTMU implies TraceHingeJoinTop; whether the converse holds is not known. The JTMU hypothesis is
  exactly the union of what `hingeK_U` reads at the trace-meet edges. The one-atom case is proved (`noCycleK_cover_region`).
- **Status.** **Holds with power in two encodings on #18** (R1 cc395 unsat 5084 s, R2 ej390 unsat 4912 s) and in
  one encoding on #14 (R3 unsat 6441 s). One-atom case proved. Verdict class: new conjecture with evidence, plus a
  conditional lemma (`noCycleK_cover_region`).
- **Testability class.** Exact SAT/UNSAT on #18 (two encodings: cc395 JTMU, ej390 NCCU) and #14 (cc395). Room to
  fail: width (18, 21) and cycle length (S unbounded; the stored cycles have length 3–7). The width-23 lattice is
  owed (§10).
- **Hypothesis world.** HU_0 plus region HT at the trace atoms, with no acyclicity clause.
- **Power.** Mutant JTMUe (HT only on [λ_c, λ_c ⊔ λ_e]) is SAT on #18 and #14. Fixed-model runs confirm this:
  `runs/small/val_cc_jte.txt` on `s386_jte` (#18) and `val_cc_jtmb.txt` on `s387_jtmb` (#14) give JTMUe SAT and
  JTMU unsat on the same model.
- **Relaxation if vacuous.** Not vacuous. Stored HU_1 cycle models satisfy the hypothesis for their cycle, and their
  lines join to ⊤: `s382_hubbridge_hu1_k2_c7_18` (#18), `s379_edgejoinline_hu1_k2_c718_14` (#14)
  (`probes/hypmod388.py`, `runs/s4_hypmod.txt`). HU_1 puts no pin at any B ≥ t.
- **Mode.** Direct proof by gluing. **Limit.** k = 2, finite lattices of the corpus.
- **Decisive open step: RegionGlue(2), the multi-atom case.** Take a chordless cycle whose trace-meet edges carry at
  least two distinct atoms, with region HT, HU_0 and T := T_joint < ⊤. Find a contradiction.

  What is known:
  - At T every trace-meet edge target satisfies e ≤ F(t,T) ⊔ t (`hingeK_U`).
  - No single atom captures: `land_capture_row` at one row c ∋ t would give T ≤ λ_c.
  - The region pin that J < ⊤ forces in the stored HU_0 models has no fixed place (samples, `runs/s0d_anat_region.txt`):
    - In 10 of the 11 J ≠ ⊤ cycles listed there it sits at P_c or on the F_t-descent from U_ce.
    - In the c722 cycle it sits at (3,52), where 52 = F(3,T_joint) lies in [λ_8 = 35, U = 62]: neither P_c (= 62)
      nor on that descent.
    - On the joint descent from T_joint there is no pin at all in 8 of the 12 stored J ≠ ⊤ HU_0 cycles (JD holds,
      `runs/s3_vrf388_jd.txt`).

    So any "pin at a named column" form of the step repeats the failure signature.

  The step has to be proved as an existence statement over the whole region: J < ⊤ ⟹ some trace-meet edge (c,e,t)
  has a pin in [λ_c, U_ce]. Prove the two-atom chordless case first (two maximal runs of edges carrying atoms
  t₁ ≠ t₂, with change edges between them).

## 7. Other programmes

### Programme B — JointDescentJoinTop (JDO): per-edge outputs plus one joint chain per atom

**Candidate JDO(2).** HU_0 ∧ HO ∧ JDu ⟹ J = ⊤. HO is the per-edge hinge outputs at every F_t-prefixed bound. JDu
is: no pin (t,B) at the high points B ≥ t of the F_t-descent from T_joint, for every trace atom t.

- **Payoff and placement.** JDO ⟹ TraceJoinTop(2). The TraceJoinTop hypothesis (HU_0, HT-up at the trace atoms)
  gives HO by `hingeK`: the lines are F_t-closed by `land_capture_row`, and HT holds above λ_c ≥ t. It gives JDu
  directly, since descent points B ≥ t are high columns above t. JDO is incomparable with TraceHingeJoinTop: its
  chain need not lie above any line. The joint bound T_joint is the one place where all hinges apply at once.
- **Status from stored models (samples, not evidence).** JDOu holds on no stored HU_0 J ≠ ⊤ cycle
  (`runs/s3_vrf388_jd.txt`).
  - Without HO it is refuted: JD ∧ JTMb ∧ HU_0 holds with J = 53 ≠ ⊤ = 62 on a 3-cycle over atom 7
    (`cex/b388_jdb_hu0_k2_c7_18.json`, from `s381_targetpin_cc_hu0_k2_c7_18`).
  - Without JDu it is refuted: the c722 model.
  - Without HU_0 it is refuted: `s387_jtl_nohu0`, `s387_jtlu_nohu0` satisfy HO ∧ JDu with J ≠ ⊤.
- **Probe:** cc395 column JDO, world HU0, on #18 (run R5): **unsat 5039 s**. It holds with power in one encoding: the
  HU_0-dropped mutant is SAT on #18 (fixed `s387_jtlu`), and the JTMb-for-HO mutant fails on #18
  (`cex/b388_jdb`). Status: **new conjecture, Unverified (one encoding)**.
  - Small corpus closure 6 12 9 8: JDO with HU0 is unsat 8/8; with no world it is SAT 6/8
    (`runs/small/smoke_cc395_jdo_*.txt`).
  - Fixed-model checks (`runs/small/val_cc_jdo_*.txt`):
    - On `s387_jtlu`, with no world, JDO is SAT, with trace atom 6 and trace-meet edges (15,17,6), (17,23,6).
    - On `s381_targetpin_cc` it is unsat, because HO fails there.
    - On the c722 cycle it is unsat, because JDu fails there.

    So both conjuncts are active in the encoding.
- **Decisive open step.** Show that HU_0 ∧ HO ∧ T_joint < ⊤ forces a pin (t,B), B ≥ t high, on some trace atom's
  F_t-descent from T_joint.

### Programme C — HubHingeRegion (JTMUB): HU_0 enters only through hub hinge outputs

**Candidate JTMUB(2).** JTMU with HU_0 replaced by HB. HB is the conclusion of `hub_meet` at every F_⊥-prefixed
bound above an edge's lines.

- **Payoff.** HU_0 gives HB at every edge of S [P `hubHinge_region`, this brief: `hingeK_gen_U` at s = ⊥, lines
  F_⊥-closed by `land_capture_row`; `hub_meet` is its T = ⊤ case]. So JTMUB ⟹ JTMU ⟹ TraceHingeJoinTop.
- **Content.** It asks whether HU_0 is used only through "every edge target meets F(⊥,T)".
- **Probe:** cc395 JTMUB, world none, on #18 (run R4): **unsat 4096 s**. It holds with power in one encoding.
  Status: **new conjecture, Unverified (one encoding)**. Small corpus: JTMUB unsat 8/8, while JTMU with HU_0 dropped
  is SAT on 6/8 (`runs/small/smoke_cc395_none.txt`). HB has power there, and the stored no-HU_0 models fail HB.
- **Decisive open step.** Prove the one-atom case with HB in place of HU_0. Because the hinge gives e ⊓ F(⊥,T) ≠ ⊥,
  every target carries an atom of F(⊥,T) ≤ F(t,T).

### Refuted in this brief (Programme B′, HU_0 only above J)

JTMh(2): JTM ∧ HJ ⟹ J = ⊤. **Refuted exactly** on closure 6 12 9 8 #3 and #6 (cc395 JTMh world none, SAT). Brute
force agrees: `cex/b388_jtmh_none_k2_c6_3.json`, `_c6_6.json`. In both, u = F(⊥,⊤) is an atom (2, resp. 4) in no edge
meet, so there are no trace-meet edges, and HU_0 fails only at height-4/5 columns not above J (the shape of
`s387_jtlu_nohu0`). The world input HU_0 is used at columns that are not above J.

## 8. Probe scripts

All are in `probes/` and run from `runs/` with
PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation.

- `cc395.py` = direct387/cc393.py plus columns JTMU, JTMUe, JTMUB, JTMh, JDO. The encoding in words:
  - The S, LAND and E variables are as in cc393.
  - The JZ witness is a z ≠ ⊤ above every S-line.
  - The pin flag PN(t,B) is forced by F(t,B) ≤ t.
  - PR(t,T) implies F(t,T) ≤ T (true only if real). NB(t,Jz,B) implies some PR(t,T) with T ≥ Jz and B ≰ T (true only
    if B really is outside the region).
  - The region clause forbids S(c), S(e), E(c,e), LAND(c,z1), LAND(e,z2), t ≤ u and PN(t,B), unless NB holds.
  - JDO encodes the trace atoms, t ≤ u, T_joint and its minimality exactly; descent membership DS is forced, and HO
    violations are forced.
  - A `FIX=model.json` mode pins F (and S via `Sfix`) to a stored model, for validation.
  - Replay: a brute-force check of the hypothesis and of J ≠ ⊤ on the solver's S. The dump is `cc395_*.json`, with S.
- `ej390.py` = direct387/ej389.py plus column NCCU: JTMU in the order encoding (P(x,y,w) ⟺ w ≤ F(x,y)), with PRo/NBo
  the same way, and a brute-force replay. Run with `variants Z=HU0`.
- `vrf388.py`: brute force over every simple cycle of a stored model with J ≠ ⊤. It flags HU0, HJ, HB, JTM, JTMt,
  JTMb, JTMU, JTMUe, JTMU4, LP, HOW, HO, HOtop, HOJ, JD, JDJ, JDb, JDO, JDu, JDOu, CH, and T_joint.
- `vrfx388.py`: an independent checker for the `cex/` files. It uses its own lattice code from the bitmask sets and
  shares nothing with separator_stages or the testers.
- `anat388*.py`: anatomy (samples).

Report lines (§10 has the run table):

```
JTMU(2)  | closure 7 14 10 20 #18 (exact) | ∃ succ-closed S, HU_0, region HT; SAT = lines below z ≠ ⊤
    cc395 JTMU:   hypothesis models: yes (HU_1 cycle s382_hubbridge, runs/s4_hypmod.txt) | candidate failures: 0 (unsat 5084 s) | mutant JTMUe failures: SAT (fixed s386_jte, val_cc_jte.txt) -> holds with power
    ej390 NCCU:   hypothesis models: yes | candidate failures: 0 (unsat 4912 s) | mutant JTMUe: same stored model -> holds with power (second encoding)
JTMU(2)  | closure 7 18 10 20 #14 (exact) | same
    cc395 JTMU:   hypothesis models: yes (HU_1 cycle s379_edgejoinline) | candidate failures: 0 (unsat 6441 s) | mutant JTMUe failures: SAT (fixed s387_jtmb, val_cc_jtmb.txt) -> holds with power (one encoding)
JTMUB(2) | closure 7 14 10 20 #18 (exact) | ∃ S, no world, region HT ∧ HB; SAT = lines below z ≠ ⊤
    cc395 JTMUB:  hypothesis models: yes (s382_hubbridge: HU_1 ⟹ HB by hubHinge_region) | candidate failures: 0 (unsat 4096 s) | mutant (HB dropped = JTMU, no world): SAT on fixed s387_jtl (val_cc_jtl.txt) -> holds with power (one encoding)
JDO(2)   | closure 7 14 10 20 #18 (exact) | ∃ S, HU_0, HO ∧ JDu; SAT = lines below z ≠ ⊤
    cc395 JDO:    hypothesis models: yes (s382_hubbridge: HU_1 ⟹ HO by hingeK, ⟹ JDu) | candidate failures: 0 (unsat 5039 s) | mutants on #18: HU_0 dropped SAT (fixed s387_jtlu, val_cc_jdo_jtlu.txt); HO weakened to JTMb fails (cex/b388_jdb); JDu dropped fails only at width 23 (c722) -> holds with power (one encoding)
JTMh(2)  | closure 6 12 9 8 (exact, small corpus) | ∃ S, no world, JTM ∧ HJ
    cc395 JTMh:   2/8 SAT -> refuted (cex/b388_jtmh_*)
HingeGlue / HOW / LandPin / JointPrefixTop-under-JTMb | closure 7 22 11 20 #18 (exact, stored model, one cycle) | the model is the witness
    vrf388 + vrfx388: HU_0, HO, HOW, LP, JTMb hold, J = 67 ≠ ⊤, T_joint = T_u = 67 -> refuted
```

## 9. Already failed (do not retry)

All refuted routes listed in frontier §2c and §4. From this brief (stored model, brute force in two independent
checkers, `runs/vrfx388_cex.txt`):

- **HingeGlue(2)**: HU_0 ∧ HO ⟹ J = ⊤.
- **HingeGlueW(2)**: HU_0 ∧ HOW ⟹ J = ⊤.
- **LandPin(2)**: HU_0 ∧ no pin at P_c ⟹ J = ⊤.
- **HubPrefixTop/JointPrefixTop under HU_0 ∧ JTMb**.

  All four fail on `cex/b388_hingeglue_hu0_k2_c722_18.json` (closure 7 22 11 20 #18, width 23, cycle
  [8,19,18,20,16,15], J = 67, ⊤ = 68). Its only pins at high columns are (3,52) and (4,59).
- **JDb(2)**: HU_0 ∧ JTMb ∧ JD ⟹ J = ⊤ (`cex/b388_jdb_hu0_k2_c7_18.json`).
- **JTMh(2)**: HU_0 only above J (`cex/b388_jtmh_none_k2_c6_3.json`, `_6.json`, exact small-corpus runs).

## 10. Probes run (budget: five exact runs on the large lattices)

| run | command (from runs/rN) | result |
|---|---|---|
| R1 | `cc395.py 2 JTMU HU0 closure 7 14 10 20 only 18` | **unsat 5084 s** (`runs/r1_cc395_JTMU_hu0_c7_18.txt`) |
| R2 | `NPROC=1 ej390.py 2 NCCU closure 7 14 10 20 only 18 variants Z=HU0` | **unsat 4912 s** (`runs/r2_ej390_NCCU_hu0_c7_18.txt`) |
| R3 | `cc395.py 2 JTMU HU0 closure 7 18 10 20 only 14` | **unsat 6441 s** (`runs/r3_cc395_JTMU_hu0_c718_14.txt`) |
| R4 | `cc395.py 2 JTMUB none closure 7 14 10 20 only 18` | **unsat 4096 s** (`runs/r4_cc395_JTMUB_none_c7_18.txt`) |
| R5 | `cc395.py 2 JDO HU0 closure 7 14 10 20 only 18` | **unsat 5039 s** (`runs/r5_cc395_JDO_hu0_c7_18.txt`) |

Not counted against the budget (small corpus or fixed models):
- closure 6 12 9 8 (`runs/small/smoke_*.txt`): JTMU, JTMUe, JTMn and JDO with HU0 are unsat 8/8. JDO with no world
  is SAT 6/8. With no world, JTMh is SAT 2/8, JTMUB unsat 8/8 and
  JTMU SAT 6/8. ej390 NCCU with Z=HU0 is unsat 8/8, and SAT 6/8 with no world.
- Fixed-model validations: `runs/small/val_*.txt`, `fix_*.json`.

Owed:
- JTMU on closure 7 22 11 20 #18 (width 23). The HingeGlue refutation lives there. TraceJoinTop's hypothesis is
  vacuous there (cc386v), but JTMU's weaker hypothesis may not be. Check vacuity first.
- JTMU on #14 in the order encoding (ej390 NCCU).
- JTMUB and JDO in a second encoding, and on #14.

## 11. Hard constraints

Never invent file paths, theorem names or results. Never report samples as evidence. No time estimates. Only exact
runs count, with hypothesis models and a failing mutant on the same corpus. Every SAT model is replayed by brute force.
Two independent encodings make a claim evidence. No `sorry`, no new axioms, no `native_decide`/`bv_decide`. Write
only inside `brief388/`.

## 12. Formalization order

1. Done: `hingeK_gen_U`, `hingeK_U`, `noClosedCycleK_region`, `noCycleK_cover_region`, `hubHinge_region`, `jointPrefixTop_of_joinTop`,
   `hubPrefixTop_of_jointPrefixTop` (`HingeRegion388.lean`). Move them into `lean/Mordor/` next to TightCycle.lean.
2. Done: `hubHinge_region` (HU_0, or HT at ⊥ on the region ⟹ HB at every F_⊥-prefixed bound). Landing-form
   wrappers of `hingeK_U` and `hubHinge_region` with lines `(F c)^[i] ⊤` (closedness by `land_capture_row`) are next.
3. `fullU_of_certified_region`: the certification clause with region HT.
4. RegionGlue(2): the multi-atom step (open). First the two-atom chordless case.

## 13. Expected report

Per programme, one of: proves / conditional lemma / normal form / new conjecture / collapses onto X / restatement /
refuted / untestable here / vacuous here. Give the report lines in the format of §8, with hypothesis-model counts,
candidate failures and mutant failures. Each refutation goes in as JSON with a brute-force replay.

## 14. Frontier corrections

1. §8 ("Next") and the §2b and §3 entries for TraceHingeJoinTop call it a gluing of hinges, "the per-edge input of
   `hingeK`". The gluing of the hinge outputs with HU_0 is **false as a proof plan**: the c722 model satisfies HU_0,
   every HO and HOW output, and LP, with J = 67 ≠ ⊤. Its least F_t- and F_u-prefixed bounds are 67 as well, so the
   frontier's remark about least prefixed bounds holds there. Also, `hingeK` reads only the region [λ_c, U_ce]
   (`hingeK_U`), not every column above λ_c.
2. The chain below TraceJoinTop reads only HubPrefixTop (`fullU_of_certified`). JoinTop for the trace forms is
   stronger than needed, and JointPrefixTop lies in between (proved placements in `HingeRegion388.lean`).
3. Frontier §2b says the mutant JTMb fails on #18 at `s386_jte` (the TraceHingeJoinTop row). It also fails on the
   stored 3-cycle of `s381_targetpin_cc_hu0_k2_c7_18` (#18): JTMb ∧ HU_0 hold there with J = 53 ≠ ⊤ = 62
   (`runs/s3_vrf388_jd.txt`). This is an addition, not an error.
