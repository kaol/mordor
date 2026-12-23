# Brief run 52 (brief385): HT at the trace atoms, split into a hinge part and a closing part

## 1. Repository and pin

- Repository `/home/user/mordor`, commit `972c295` ("§34.3z³⁸⁴ direct round: TraceResLine(2) in two encodings on #18;
  ResFlat(2) refuted; edge_le_hubImage"). Nothing tracked was edited. Everything written by this brief is under
  `/home/user/mordor/experiments/amalgamation/brief385/`.
- Read at source: `docs/frontier.md` (all), `docs/rounds/26-v3.7.md` §34.3z³⁸²–³⁸⁴ (to the "## 34.4" heading),
  `experiments/amalgamation/brief382/brief.md`, the Lean lemmas listed in §5, the bank entries `s374`–`s384`, and the
  testers `direct383/cc383c.py`, `cc383f.py`, `ej383.py`, `vrf383.py` with `direct383/runs.txt`, `direct384/runs.txt`.
- Lean: `Trace385.lean` here compiles against the pinned build
  (`cd /home/user/mordor/lean && lake env lean .../brief385/Trace385.lean`); every theorem prints axioms within
  `propext, Classical.choice, Quot.sound`. No sorry, no new axioms, no native_decide/bv_decide.

## 2. Mission

Prove TraceFullU(2) and TraceResLine(2) by splitting HT at the trace atoms into a hinge part (rows lie below
W = F(u,⊤), where `edge_le_hubImage` already works) and a closing part (an F_u-prefixed bound of the lines is ⊤) that
names no place.

## 3. Frontier

### 3a. Definitions (k = 2), restated from source

- Rows: height-2 q with q < λ_q, where λ_q is the first point of height ≤ 3 on the descent (F q)^i ⊤ (the landing,
  `(F q)^[i] ⊤`). Edge c → e iff e ≠ c, e ≤ λ_c, λ_e ≠ λ_c. Then λ_c = c ⊔ e for every edge (`line_eq_sup`,
  ExitUp.lean:158). A cycle set is a nonempty successor-closed set S of rows.
- u = F(⊥,⊤) (the hub), p = F(⊥,u), W = F(u,⊤). u is *flat* iff p = ⊥; *full* iff W = ⊤. A *bridge* r: F(⊥,r) = ⊥ and
  F(r,⊤) = ⊤.
- HT-up at t: no B with h B ≥ 4 and t ≤ B has F(t,B) ≤ t. HU_j = HT-up at every s with h s ≤ j (`HU`, StageNB.lean:103).
- *Relaxed world*: HU_0 and no cycle among the rows above any atom. *Trace atoms* of S: atoms t ≤ u below some row of S.
  *Trace HT*: HT-up at every trace atom. Under HU_0 every cycle row meets u (`hub_meet`, Hub.lean:32), so every row has
  a trace atom.
- New names used below (this brief): an edge c → e is a *change edge* if c ⊓ e ⊓ u = ⊥ (the traces of c and e share no
  atom), a *trace-meet edge* otherwise. A row is *certified* if it is the target of a trace-meet edge from S (then
  `edge_le_hubImage` puts it below W under trace HT).

### 3b. Established results used (checked at source)

- `topBandA2_of_fullU_resLine` (HubSplit.lean): FullU(2) ∧ ResLine(2) ⟹ TopBandA(2); `c1World_of_fullU_resLine`.
- `edge_le_hubImage` (HubSplit.lean:53): at an edge p → c whose meet contains t, h t + 1 = k, t ≤ u, HT at t above λ_p:
  c ≤ F(t,⊤) ≤ F(u,⊤).
- `noCycleK_cover_hu` (HUCycle.lean:119): under HU_1 no cycle above an atom. So FullU ⟸ TraceFullU, ResLine ⟸
  TraceResLine.
- TraceFullU(2) [O]: relaxed ∧ trace HT ∧ S ⟹ W = ⊤. Exact, two encodings, #18 and #14 (ej383 NCCT, cc383c UFT).
- TraceResLine(2) [O]: relaxed ∧ trace HT ∧ S ∧ p ≠ ⊥ ⟹ some line of S is a bridge. Two encodings on #18
  (cc383f RLT, ej384 NCCR), one on #14 (cc383f RLT).
- JoinTop(2) [O]: under HU_1 the lines of a cycle set join to ⊤ (#18, two encodings, §34.3z³⁷⁷); its relaxed mutant
  fails (`s377_jointop_hu0_k2_c7_18`). Payoff so far only `bTop_eq_top_of_joinTop` (BiFixed.lean).

### 3c. Exact open targets

- **TraceFullU(2)** and **TraceResLine(2)** as above (the k = 2 decisive pair, frontier §8 "Next round").

## 4. Ladder audit (k = 2 branch, re-derived)

1. C1 in the world at k = 2 ⟸ TopBandA(2) (`c1World_of_topBandA`, BiFixed.lean:273). Re-derived from the statement.
2. TopBandA(2) ⟸ FullU(2) ∧ ResLine(2) (`topBandA2_of_fullU_resLine`): u flat ⟹ (FullU) u is a bridge, in R_1 by
   `flat_bot_mem_one` (EdgePolygon.lean:241); u not flat ⟹ (ResLine) a bridge line. Re-derived.
3. FullU(2) ⟸ TraceFullU(2), ResLine(2) ⟸ TraceResLine(2): HU_1 gives HU_0, trace HT and (`noCycleK_cover_hu`) no
   cycle above an atom. Immediate.
4. **New (this brief, proved in `Trace385.lean`)**: TraceFullU(2) ⟸ HubPrefixTop(2) ∧ ChangeRowW(2)
   (`fullU_of_certified`), and HubPrefixTop ⟸ TraceJoinTop (`hubPrefixTop_of_joinTop`). Certified rows are below W by
   `edge_le_hubImage`; every line is c ⊔ e ≤ W; W is F_u-prefixed; HubPrefixTop closes.
   Strength: TraceFullU ⟹ RowsW ⟹ ChangeRowW, so ChangeRowW adds nothing beyond the target; the new content is
   HubPrefixTop (all of the closing), and the open hinge part shrinks to the change-edge targets.
5. **New**: TraceResLine(2) ⟸ TraceResChange(2) (`bridgeLine_of_changeLine_full` with `changeLine_flat_land`):
   a change edge's line is flat, so a full one is a bridge.

Pointless or idle proved rungs for the current target (true, compiled, but not on the k = 2 path that survives):
- `atomPin_contra` (EdgeJoin.lean), `sidePin_contra` (HingeSide.lean): pin placements; every pin form below SidePin is refuted, and SidePin/HingeSide
  feed EJB, which the HubSplit route does not need.
- `ejb_of_hubBridge2`: needs h u = 2 with u a bridge; every stored HU_1 model has h u = 3 (samples; `runs/s0_anat_bank.txt`),
  and HubBridge(2) is refuted.
- `top_mem_two_of_botDescFull`: its input LimitWitness(2) is refuted (`s377_limitwitness_k2_c7_18`).
- `hub_line`, `hub_line_hu`, `traceHull_line` (Hub.lean): feed UJoin/UJB (lines above u), off the HubSplit route.
- Revived, not pointless: `bTop_eq_top_of_joinTop`'s input JoinTop now has a second use as the closing step
  (`hubPrefixTop_of_joinTop`), and `edge_le_hubImage` is the hinge step of `fullU_of_certified`.

## 5. Reuse (real names, files)

- HubSplit.lean: `edge_le_hubImage`, `topBandA2_of_fullU_resLine`, `c1World_of_fullU_resLine`.
- Hub.lean: `hub_meet` (every cycle row meets u under HU_0), `pin_eq_botImage`, `pin_le_hub`, `prefixed_of_hub_le`,
  `hub_edge_hinge`.
- TightCycle.lean: `hingeK` / `hingeK_gen`; PointerCycle.lean: `hingeK_gen_w` (line 128); BiFixed.lean:
  `row_meets_topDesc` (211), `prefixed_topDesc_sup` (247: F t ⊤ ⊔ J is F_t-prefixed), `bTop_eq_top_of_joinTop`.
- MeetCycle.lean: `closed_point` (54), `closed_inf`; EdgeCycle.lean: `image_le_of_closed` (111),
  `line_image_le_edge` (125); TightPoly.lean: `land_capture_row` (32), `meet_lines`; LateParent.lean: `rowIter_succ_le` (3894);
  ExitUp.lean: `line_eq_sup` (158); StageHinge.lean: `noClosedCycleK_up` (113); HUCycle.lean: `noCycleK_cover_hu` (119).
- New, `brief385/Trace385.lean` (namespace `Mordor.OrbitHeight`):
  - `changeLine_flat`: c, e height k on L (height k+1, F_⊥-prefixed), c on a second closed line Lp ≠ L, e on a second
    closed line Le ≠ L, all lines F_⊥-closed ⟹ F(⊥,L) ≤ c ⊓ e ⊓ u.
  - `changeLine_flat_land`: landing form; c ⊓ e ⊓ u = ⊥ ⟹ F(⊥,λ_c) = ⊥.
  - `bridgeLine_of_changeLine_full`: a full change line is a bridge.
  - `edge_le_hubDesc`: `edge_le_hubImage` at any F_u-prefixed T above λ_p, λ_c: c ≤ F(t,T) ⊔ t ≤ F(u,T) ⊔ u.
  - `fullU_of_rowsW_hubPrefixTop`, `hubPrefixTop_of_joinTop`, `fullU_of_certified`.

## 6. Lead programme A: HubPrefixTop closes, change-edge targets are the only open rows

**Why this inversion.** Every refuted route named a place for the bridge from data local to one edge, row or descent
(the pins, HubBridge, BandBridge, ResFlat, the single-line forms). The survivors (TraceFullU, TraceResLine, EJB, UJB,
JoinTop, TraceFull) name none. The one proved closing mechanism (`noClosedCycleK_up`, behind `noCycleK_cover_hu`)
closes at a line under a single F_s with s below every row; a relaxed cycle lies above no atom, and the joint map
y ↦ ⋁_t F(t,y) ⊔ t over several trace atoms is not line-closed (u lies below no line: ULine). Programme A closes at ⊤
instead of at a line: W = F(u,⊤) is F_u-prefixed for free, so if every line lies below W, a statement of the form
"an F_u-prefixed bound of the lines is ⊤" forces W = ⊤. No place is named.

**Candidate lemmas (k = 2), fully quantified.** For every finite lattice, every monotone F, every nonempty
successor-closed set S of rows, in the relaxed world with trace HT:
- **TraceJoinTop(2)** (TJT): ⋁_{c ∈ S} λ_c = ⊤.
- **HubPrefixTop(2)** (HPT, weaker, exactly what is used): every T ≥ λ_c (all c ∈ S) with F(u,T) ≤ T is ⊤.
- **ChangeRowW(2)**: every row c ∈ S with no in-edge p → c from S whose meet contains a trace atom satisfies c ≤ W.

**Conditional payoff (proved: `fullU_of_certified` + `hubPrefixTop_of_joinTop`).** Assume HPT and ChangeRowW. A
certified row is below F(t,⊤) ≤ W (`edge_le_hubImage`, HT at its trace atom); the others are below W by ChangeRowW.
For c ∈ S pick an S-successor e: λ_c = c ⊔ e ≤ W. F(u,W) ≤ F(u,⊤) = W. By HPT, W = ⊤: TraceFullU(2), hence FullU(2).
Contrapositive form (what a proof has to beat): if W ≠ ⊤ and HPT holds, some row c ∈ S with c ≰ W has only change
in-edges from S, and by `changeLine_flat_land` every such in-edge p → c has a flat source line λ_p.

**Placement.** Under FullU(2) in the k = 2 HubSplit: FullU ⟸ TraceFullU ⟸ HPT ∧ ChangeRowW.

**Testability.** TJT, HPT: global conditions on S, forbid-for-all (§34.3z³⁷⁶ trap does not arise), exact on #18 and
#14. ChangeRowW: implied by TraceFullU, so it holds wherever TraceFullU was run (exact, two encodings, #18 and #14);
no separate run.

**Hypothesis world.** Relaxed world plus trace HT (that of TraceFullU). Not vacuous: the relaxed world without trace
HT has models (the mutants below), and HU_1 cycles exist on #18 and #14.

**Mode.** Exact SAT on #18 (closure 7 14 10 20) and #14 (closure 7 18 10 20, w 21), cycles of every length the lattice
allows (stored cycles have length 5–7); room to fail: a z ≠ ⊤ of any height above the lines.

**Limit.** TraceFullU ⟹ ChangeRowW (W = ⊤), so ChangeRowW carries no strength beyond the target; all the new content
is in HPT, which TraceFullU does not obviously imply. JoinTop(2) has resisted proof since §34.3z³⁷⁷; what is new is
that its relaxed form with trace HT holds exactly and is what closes FullU. If HPT is proved, ChangeRowW is still owed
(at the change-edge targets only).

**Decisive open step.** HubPrefixTop(2) from trace HT: a z ≠ ⊤ with F(u,z) ≤ z above all lines of a relaxed cycle
set forces an HT failure at a trace atom. Two warnings for the attempt. (i) `edge_le_hubDesc` at T = z alone is empty
(rows are below their lines, hence below z); it bites only through the descending iteration T ↦ F(u,T) ⊔ u, whose
limit is again an F_u-prefixed bound, so it cannot close HPT by itself. (ii) `s385_ufw` (Programme B) has HT at the trace atoms at every
column in [line, W] and an F_u-prefixed z ≠ ⊤ above its lines (vrf385: the trace-HT-dropped HPT fails on it), so HPT
with HT restricted to [line, W] is refuted by the same model: a proof must use HT at a column outside that interval
(its failures sit at columns 45, 52, 53, 58). The second step, ChangeRowW, starts from
`changeLine_flat_land`: every change in-edge p → c of a row c ≰ W has a flat source line λ_p.

**Probe results** (report lines in §8):
- TJT: R1 (#18) UNSAT 4134 s; R2 (#14) UNSAT 5359 s; R5 (#18, order encoding) UNSAT 2263 s.
- HPT: implied by TJT where TJT is unsat; the mutant (trace HT dropped) fails on stored relaxed models.
- ChangeRowW: implied by TraceFullU; set-form mutant fails on stored #18 and #14 models.

## 7. Other programmes

### Programme B: TraceFullU↓W (HT at the trace atoms needed only at columns between a line and W) — REFUTED

- Statement (k = 2): relaxed ∧ S ∧ HT-up at each trace atom t at every high B with λ_c ≤ B ≤ W for some c ∈ S ⟹ W = ⊤.
- Payoff (had it held): the hinge with T = W (`hingeK` needs only F(t,W) ≤ W, true for t ≤ u) would close
  using HT at columns ≤ W only.
- **Result**: R3 cc385 UFW on #18 SAT (2602 s). Model `cex/s385_ufw_hu0_k2_c7_18.json`: u = 38 (h 3, flat),
  W = 50 (h 4), 5-cycle [8, 9, 17, 23, 19] with lines [24, 31, 40, 38, 35]; trace atoms 1, 6, 7; HT fails at the trace
  atoms only at (1, 45), (7, 52), (7, 53), (7, 58), none of them a column in [line, W]. Brute-force replay
  (`probes/vrf385.py`) agrees. TraceFullU's HT is used at columns outside ↓W. Trace HT fails in this model, so it
  says nothing about TJT, HPT or TraceFullU; RowsW fails on its cycle, and the trace-HT-dropped mutants of JoinTop, HPT
  and FullU fail on it.

### Programme C: TraceResChange (u not flat ⟹ a change edge with a full line)

- Statement (k = 2): relaxed ∧ trace HT ∧ S ∧ p ≠ ⊥ ⟹ some edge c → e of S with c ⊓ e ⊓ u = ⊥ has F(λ_c,⊤) = ⊤.
- Payoff (proved): `changeLine_flat_land` + `bridgeLine_of_changeLine_full`: that line is a bridge, so TraceResLine(2).
- Placement: ResLine(2) ⟸ TraceResLine(2) ⟸ TraceResChange(2).
- Samples (not evidence): in the u-not-flat HU_1 models up to 4 of 7 cycle edges are change edges and their lines are
  full (`runs/s0e_changeline_anatomy.txt`).
- Result: R4 cc385 TRC on #18 UNSAT 5593 s; mutants fail on stored models (trace HT dropped: `s382_fullejb` #18,
  `s383_resline` #14; u flat allowed: `s376_linebridge` #18, `s379_edgejoinline` #14). Holds with power on #18, one
  encoding; #14 and the order encoding owed.
- Decisive open step: when u is not flat, some edge of S is a change edge with a full line. Neither the existence of a
  change edge nor the fullness has an argument yet (if S has no change edge, every row is certified, RowsW holds and
  with HPT W = ⊤, but that gives no bridge line when u is not flat).

### Programme D (owed, not probed): the abstraction step

`fullU_of_certified` is stated for any k (heights k − 1, k, k + 1). A k-general TraceFullU(k) (trace atoms = height
k − 1 points below u and a row) would need the k = 3 corpus the frontier already owes (§8 item 3); not attempted here.

## 8. Probe scripts and report lines

Testers (copies first, then columns):
- `probes/cc385.py` = `direct383/cc383f.py` + columns TJT, HPT, UFW, UFX, TRC (one-hot encoding). World HU0 plus CC's
  no-cycle-above-an-atom certificate; S a nonempty successor-closed row set extracted and replayed.
  Encoding in words: Ut(t) forced when t ≤ u; TA(t) forced when t is below a row of S; trace HT is
  ¬TA ∨ ¬Ut ∨ ¬(F(t,B) ≤ t) at every high B ≥ t. TJT: a one-hot z ≠ ⊤ with every S-landing ≤ z. HPT: TJT plus
  F(u,z) ≤ z. UFW: F(u,⊤) ≠ ⊤; BW(B) forced when B ≤ W, AB(B) forced when B is above an S-line; HT clause guarded
  by BW ∧ AB. UFX: BW only at B = W, no AB. TRC: u not flat, and for every S-edge with c ⊓ e ⊓ u = ⊥ the landing of c
  is not full. All forcings are one-directional and read only negatively, so UNSAT is sound.
- `probes/ej385.py` = `direct383/ej383.py` + column NCCJ (order encoding of TJT): NCCk's base (S, x ≠ ⊤ above every
  landing of S, no cycle above an atom) plus NCCT's trace-HT clauses.
- `probes/vrf385.py`: independent brute force (own lattice code) per simple cycle: TJT, HPT, UFW, UFX, UFT, TRC, RLT
  and mutants with trace HT dropped / u flat allowed.
- `probes/anat385*.py`: sample anatomy (not evidence).

Corpus: #18 = `closure 7 14 10 20 only 18` (n 63, w 18); #14 = `closure 7 18 10 20 only 14` (n 68, w 21). Both exact
(every lattice in the slot, every F).

Report lines (format: candidate | corpus | quantifier, SAT meaning; branch: hypothesis models | candidate failures |
mutant failures -> verdict). "Hypothesis models" counts the relaxed-world models with a cycle set on the lattice
(nonzero on both: every stored relaxed model named below is one); mutant failures are exact brute-force replays of
stored models (`runs/s1_vrf385_bank_mutants.txt`, `probes/vrf385.py`), or the run named.

```
TraceJoinTop (TJT) | #18 exact (cc385, one-hot) | for all S: relaxed ∧ traceHT ⟹ ⋁ lines = ⊤; SAT = S with lines below some z ≠ ⊤
    relaxed+traceHT: hypothesis models ≥ 1 (HU_1 cycle sets) | candidate failures 0 (UNSAT 4134 s) | mutant (traceHT dropped) failures: s377_jointop, s378, s382_fullejb, s385_ufw -> holds with power
TraceJoinTop (TJT) | #14 exact (cc385, one-hot) | same
    relaxed+traceHT: hypothesis models ≥ 1 | candidate failures 0 (UNSAT 5359 s) | mutant failures: s383_resline_hu0_k2_c718_14 -> holds with power
TraceJoinTop (NCCJ)| #18 exact (ej385, order)   | same
    relaxed+traceHT: hypothesis models ≥ 1 | candidate failures 0 (UNSAT 2263 s) | mutant failures: ej377j NCCk SAT 205 s (§34.3z³⁷⁷) and the stored models above -> holds with power (second encoding)
HubPrefixTop (HPT) | #18, #14 by implication from TJT (no own run) | for all S: relaxed ∧ traceHT ⟹ every F_u-prefixed bound of the lines is ⊤
    relaxed+traceHT: hypothesis models ≥ 1 | candidate failures 0 (implied) | mutant failures: s378, s385_ufw (#18), s381_targetpin (c722); none stored on #14 -> holds with power on #18; silent on #14
ChangeRowW         | #18, #14 by implication from TraceFullU (ej383 NCCT, cc383c UFT) | for all S: rows with no trace-meet in-edge from S lie below W
    relaxed+traceHT: hypothesis models ≥ 1 | candidate failures 0 (implied) | set-form mutant failures: s378, s380_allbare6, s380_atompin, s385_ufw (#18), s380_intervalpin (#14) -> holds with power (by implication)
TraceFullU↓W (UFW) | #18 exact (cc385)          | for all S: relaxed ∧ HT at the trace atoms on columns in [line, W] ⟹ W = ⊤; SAT refutes
    relaxed: hypothesis models ≥ 1 | candidate failures: SAT 2602 s, cex/s385_ufw_hu0_k2_c7_18.json (vrf385 agrees) | mutant UFX failures: s380_allbare6, s380_intervalpin, s381_targetpin -> refuted
TraceResChange (TRC)| #18 exact (cc385)         | for all S: relaxed ∧ traceHT ∧ F(⊥,u) ≠ ⊥ ⟹ some change edge of S has a full line; SAT = no full change line
    relaxed+traceHT+u not flat: hypothesis models ≥ 1 | candidate failures 0 (UNSAT 5593 s) | mutant failures: traceHT dropped s382_fullejb (#18), s383_resline (#14); u flat allowed s376_linebridge (#18), s379_edgejoinline (#14) -> holds with power on #18 (one encoding)
```

Runs (budget five, at most four at once): R1 cc385 TJT HU0 #18, R2 cc385 TJT HU0 #14, R3 cc385 UFW HU0 #18,
R4 cc385 TRC HU0 #18, R5 ej385 NCCJ Z=HU0 #18 (reserved for the lead's second encoding). Outputs `runs/r1_…`–`r5_…`.
Stored-model checks: `runs/s1_vrf385_bank_mutants.txt` (vrf385 on the bank), `runs/s0g_changeroww_bank.txt`.

## 9. Already failed (do not re-propose)

From the frontier (all checked at source): HubBridge(2) (`s382_hubbridge_hu1_k2_c7_18`), BandBridge(2)
(`s383_bandbridge_hu1_k2_c7_18`), ResFlat(2) (`s384_resflat_hu1_k2_c7_18`), "some line is a bridge" without u not flat
(`s376_linebridge_k2_c7_18`), ResLine without HT at atoms (`s382_fullejb_hu0_k2_c7_18`, `s383_resline_hu0_k2_c718_14`),
FullEJB (`s382_fullejb_hu0_k2_c7_18`), LimitWitness(2), AtomPin/IntervalPin/TargetPin/HingePin, the single-line and
every-edge EJB forms, CycleBridgeK(2), UJoin in the relaxed world (`s382_ujoin_hu0_k2_c722_18`), the §34.3z³⁷⁶ named
places. Samples only, no run: ResFull ("all lines full") fails in `s383_bandbridge`; trace atoms are not full in the
HU_1 samples; pairs of trace atoms do not have joining images (`runs/s0f_twoatom_anatomy.txt`).
This brief adds: **TraceFullU↓W(2)** (`cex/s385_ufw_hu0_k2_c7_18.json`).

## 10. Hard constraints

Edit nothing tracked; write only in brief385/. No samples as evidence. No time estimates. Lean: `import Mordor`, no
sorry, no new axioms, no native_decide/bv_decide, check `#print axioms`. Beware the §34.3z³⁷⁶ trap (EXISTS-for-some-row
columns do not put the row on a cycle); every column here is global or forbid-for-all over S. At most four large runs
at once; poll in loops of at most 590 s; no full `lake build` beside large runs.

## 11. Formalization order

1. Done: `changeLine_flat`, `changeLine_flat_land`, `bridgeLine_of_changeLine_full`, `edge_le_hubDesc`,
   `fullU_of_rowsW_hubPrefixTop`, `hubPrefixTop_of_joinTop`, `fullU_of_certified` (Trace385.lean).
2. Move them into a tracked file next to HubSplit.lean (worker's call) and state TraceFullU(2) ⟸ HPT ∧ ChangeRowW
   with the k = 2 world hypotheses packaged as in `c1World_of_fullU_resLine`.
3. Attack HPT: assume z ≠ ⊤, F(u,z) ≤ z, lines ≤ z; look for the trace atom and column (not below W, by Programme B)
   where HT fails; the hinge `hingeK_gen_w` with s a trace atom and T = z is the first tool to try.
4. ChangeRowW via `changeLine_flat_land` (flat source lines at change edges) and the hinge at the source line.
5. TraceResChange: existence of a change edge when p ≠ ⊥.

## 12. Expected report (verdict taxonomy)

For each of TJT, HPT, ChangeRowW, TRC: proves / conditional lemma / normal form / new conjecture / collapses onto X /
restatement / refuted / untestable here / vacuous here. Expected now: Programme A `conditional lemma` (proved payoff)
plus `new conjecture` TraceJoinTop(2) (exact: two encodings on #18, one on #14, with power); Programme B `refuted`
(`s385_ufw_hu0_k2_c7_18`); Programme C `conditional lemma` (proved payoff) plus `new conjecture` TraceResChange(2)
(one encoding on #18, with power); ChangeRowW: implied by the target (restatement strength), kept because it localizes
the open rows to change-edge targets.

## 13. Frontier corrections

- §8 "Next round" says `edge_le_hubImage` puts e below F(t,⊤) "under HT at a trace atom t = c ⊓ e". The Lean statement
  (HubSplit.lean:53) needs only t ≤ p and t ≤ c (t in the meet), with h t + 1 = k and HT at t above the source line;
  §2a states it correctly.
- §8 "between three and all of the cycle's edges have trace-atom meets": consistent with the samples, but the
  consequence is weaker than it reads: `edge_le_hubImage` certifies only targets of trace-meet edges; in
  `s384_resflat_hu1_k2_c7_18` 4 of 7 cycle edges are change edges (meet nonzero but missing u), so 4 rows are
  uncertified on that cycle (`runs/s0b_cycle_anatomy.txt`; samples).
- §8 "every edge meet is nonzero": true in the samples; under HU_0 every cycle row already meets u (`hub_meet`), which
  the frontier lists in §2a but does not connect to the trace atoms (every row has one).
- Ladder: JoinTop(2) should be listed under FullU(2)'s branch as the closing half (HPT), not only under DualAB.
