# Brief run 64 (outside briefer): the J ≠ ⊤ column branch is false at 72 elements, up to ChainCross_2; aim at an edge join

## Repository and pin

- kaol/mordor at `/home/user/mordor`, commit `9f23814` ("§34.3z⁴¹⁴ direct round: AdjFloor and EdgeFloor use the hinge
  outputs globally"). No tracked file was changed. `git status` shows only `?? experiments/amalgamation/brief415/`.
- Everything I wrote is under `experiments/amalgamation/brief415/`: `brief.md`, `Reach415.lean`, `Gfp415.lean`,
  `probes/`, `runs/`, `cex/`.
- Lean files are checked with `cd lean && lake env lean ../experiments/amalgamation/brief415/<file>.lean`, using Lean
  4.28.0 from `/opt/lean/lean-4.28.0-linux/bin`.

## Mission

**Mission.** The target (J ≤ b(J) at J ≠ ⊤ for a closed S under HU_0 ∧ HO) is false at 72 elements, and so is every
column-J rung above it up to ChainCross_2(2), even under HU_1. The mission is to move the C1 programme off the column
of J and onto the edge-join rung EdgeJoinStage_2(2) (LineRoute), and to test every surviving rung on the 72-element
lattice that exposed the failures.

## Frontier

### Established results used (all checked at source)

- **Column.** `le_bJ_iff` (ColumnBJ.lean): J ≤ b(J) ⟺ every x with F(x,J) ≤ x has J ≤ x.
  `le_bJ_of_joinPost` (ColumnBJ.lean): JoinPost0 ⟹ BJ. `joinBridge_of_bJ_flatCross` (ColumnBJ.lean): BJ ∧ FlatCross ⟹ JBridge.
  `col_b`, `b_le`, `le_a` are in Derived.lean.
- **Hinge.** `hingeTop` and `hingeK_U` (HingeRegion.lean): HT at an edge-meet atom on the hinge region gives the hinge
  output. `hingeOut_iff_top`, `jout_of_low`, `noClosedCycle_of_hingeOut`, `rows_le_of_jout_closed` are in DarkCycle.lean.
  `top_le_bTop_of_hingeOut_closed` and `exists_atom_le_of_ne_bot` are in DarkGlue.lean.
- **F♯.** `fsharp`, `descData`, `descData_val`, `fsharp_reduction` (FSharp.lean): F ≤ F♯ with the same descents; HU_0
  and HO transfer up.
- **Floor payoffs.** `le_bJ_of_jout_phub`, `le_bJ_of_jout_rowFloor`, `le_bJ_of_jout_edgeFloor`, `rowFloor_of_edgeFloor`,
  `phub_of_rowFloor`, `rowFloor_of_le` (FSharp.lean).
- **Stages.**
  - `mem_succ_of_a` (SideEntry.lean). `flat_bot_mem_one` (EdgePolygon.lean). `mem_one_iff_flat_of_aBot` (BiFixed.lean).
  - `mem_two_of_flatLine_gfp` (EdgeJoinStage.lean): F(⊥,l) = ⊥ ∧ w ≤ a(l) ⟹ w ∈ R_2.
  - `mem_two_iff_of_aBot`, `b_flat_iff_cert`, `mem_two_iff_cert`, `c1World_of_joinBridge`, `traceHyp_of_hu1`,
    `chainCross_of_joinStage_post` (JoinBridge.lean).
  - `mem_succ_of_chainCross`, `chainCross_of_joinPost_stage`, `c1World_of_chainCross`, `c1World_of_joinStage3`
    (JoinStage3.lean). `Rk_mono` (Stable.lean).
- **Bi-fixed world.** `a_bot_of_diagFree` (DiagBackGood.lean) and `cutMaps_all_of_diagFree_bTop` (BTopWlog.lean): every
  rung below ResGood may assume a(⊥) = ⊥ and b(⊤) = ⊤. All my 72-element models are bi-fixed (checked), so this
  freedom does not rescue any refuted rung.

### Definitions restated (level k = 2)

**Lattice and map.**
- L is a complete lattice with `NoChain α (H+1)`; h is `height H`. A column B is high when h(B) ≥ 4.
- F is monotone in both arguments. a(x) is the gfp of row x; b(y) is the lfp of column y.
- R_0 = ↓⊥ and R_{k+1} = ↓(R_k ∪ a(R_k) ∪ b⁻¹(R_k)).
- y is flat when F(⊥,y) = ⊥.

**Rows and edges.**
- A row q has h(q) = 2 and q < λ_q. Its descent is d_i = (F q)^i ⊤, and the line λ_q is the first d_i with h ≤ 3.
- An edge c → e: e ≠ c, e ≤ λ_c, λ_e ≠ λ_c.
- S is a nonempty set of rows in which every row has an S-successor. S is **closed** when every row also has an
  S-predecessor.
- J = ⋁_{c∈S} λ_c.

**HT forms.**
- HU_0: F(⊥,B) ≠ ⊥ for high B.
- HU_1: F(s,B) ≰ s for every s with h(s) ≤ 1 and every high B ≥ s.
- Trace HT: the same at the atoms below a row of S.
- Edge-meet HT: the same at the atoms t ≤ p ⊓ c of the edges p → c inside S.

**Items and outputs.**
- An item (p,c,t): an edge p → c inside S with λ_c ≰ λ_p, and an atom t ≤ p ⊓ c.
- HO: c ≤ F(t,T) ⊔ t at every F_t-prefixed T ≥ λ_p ⊔ λ_c. This is equivalent to the output at T = hingeTop
  (`hingeOut_iff_top`).
- HingeJOut (JOut): c ≤ F(t,J) ⊔ t at every item.

**Column rungs.**
- BJ: J ≤ b(J).
- JoinPost0: J ≤ F(F(⊥,J),J).
- FlatCross: every column-J chain point not above J is flat.
- JBridge: some flat y has J ≤ F(y,J). TraceJBridge is JBridge from HU_0 ∧ trace HT.
- GfpBridge (new name, this brief): some flat y has J ≤ a(y).
- JoinStage₂: J ∈ R_2. JoinStage₃: J ∈ R_3.
- ChainCross_2: every point of the chain x_0 = ⊥, x_{i+1} = F(x_i,J) that lies outside R_2 lies above J.

### Exact open targets after this brief

- **Open, and the new lead:** EdgeJoinStage_2(2) under HU_1. Exact at 72: UNSAT with a(⊥) = ⊥ (D1, 8797.3 s), and the
  HU_0-only mutant is SAT on the same lattice (D2). This is one encoding; the second (the order encoding) is owed.
- **Open, but with no evidence at 72:** JoinStage₃(2). It is true for free in every model I found (R_3 = L).
- **Untouched by this brief:** EntryC1(2), AHC1(2), StageTight(2). The 72-element lattice was never run on them.
- **C1 (world) is not refuted.** Every 72-element model below has R_3 = L, so none of them lies in the C1 world (R_3
  tight). The refuted statements are the rungs that are stronger than C1.

## Ladder audit

I re-derived each placement from the lemma it cites, then tested the rung on the new lattice gl_U7_R3_s4.
- The lattice has 72 elements, edge-height 7 and width 18. It is a ring of sets, hence distributive. It comes from
  brief412's vacuity corpus, and I checked the file is identical to `brief412/runs/vac/gl_U7_R3_s4.json`.
- The frontier lists this lattice as having HU_0 ∧ HO ∧ J ≠ ⊤ models (§7). No rung in §3 was ever decided on it.

| rung (frontier name) | placement re-derived from | status after this brief |
|---|---|---|
| HingeOut-BJ_closed(2) at J ≠ ⊤ (the target) | `hingeOut_iff_top`, `le_bJ_iff` | **refuted, 72**: `cex/b415_bj_hu0ho_closed_k2_U7R3.json` and, under HU_1, `cex/b415_bj_hu1_closed_k2_U7R3.json` |
| EdgeBJ(2), BJ(2) (HU_0 ∧ edge-meet / trace HT) | HingeOut-BJ ⟹ EdgeBJ (edge HT gives HO by `hingeK_U`) ⟹ BJ(2) (trace HT contains edge-meet HT) | **refuted, 72**: `b415_bj_hu1_closed` has HU_1, so trace HT, edge HT, HO and OAF also hold |
| HingeJOut(2) under HU_0 ∧ HO | — | **refuted, 72** (`b415_jout_hu0ho_closed`, and fails in both BJ models; in `b415_bj_hu1_closed` even under HU_1) |
| JoinPost0(2) (HU_1), JoinPost0_tr(2) | `le_bJ_of_joinPost` (JoinPost0 ⟹ BJ) | **refuted, 72**: the HU_1 BJ model |
| FlatCross(2) | — | **refuted, 72**: chain [⊥, 27, 69], with 69 not above J and not flat |
| TraceJBridge(2), JBridge(2) (HU_1) | `mem_two_of_joinBridge`, `traceHyp_of_hu1` | **refuted, 72**: `cex/b415_jbridge_hu1_closed_k2_U7R3.json` (BJ holds there) |
| GfpBridge(2) (new: J ≤ a(y), y flat) | `gfpBridge_of_joinBridge`, `mem_two_iff_gfpBridge` (Gfp415.lean) | **refuted, 72**, under HU_0 ∧ HO and under HU_1 |
| JoinStage₂(2) (HU_1) | `mem_two_iff_gfpBridge`: with a(⊥) = ⊥ and F(⊥,J) ≠ ⊥, J ∈ R_2 ⟺ GfpBridge ∨ b(J) flat | **refuted, 72**: `cex/b415_joinstage2_hu1_closed_k2_U7R3.json`, with J ∉ R_2, J ∈ R_3, ⊤ ∉ R_2 |
| ChainCross_2(2) (HU_1) | `mem_succ_of_chainCross`, `c1World_of_chainCross` | **refuted, 72** (C1): `cex/b415_chaincross_hu1_closed_k2_U7R3.json`, chain [⊥,33,68,⊤], 68 ∉ R_2 and 68 not above J = 67 |
| JoinStage₃(2) | `c1World_of_joinStage3` | open; true for free in every 72-element model (R_3 = L), so the corpus is silent |
| EdgeJoinStage_2(2) (HU_1) | `c1World_of_edgeJoinStage_k` | open; **holds with power at 72** in one encoding (D1 UNSAT with a(⊥) = ⊥; mutant D2 SAT) |

**Pointless rungs.** These are rungs whose only use is to reach a refuted statement.
- The whole floor route: HingeJOut ∧ (RowFloor | EdgeFloor | AdjFloor | PHub) ∧ OAF ⟹ BJ. The Lean payoffs are correct,
  but HingeJOut is false in the world. RowFloor, EdgeFloor, AdjFloor and PHub all hold in both BJ counterexamples
  (vrf412 and vrf414 replays), so they are not the culprit and have no remaining use.
- JOutClosed-BJ (HU_0 ∧ JOut ∧ closed ⟹ BJ): not refuted, since JOut fails in every BJ counterexample, but pointless
  because JOut is not available.
- HingeAllLow and HingePJ (already refuted, §⁴¹²).
- My LowReach / JointReach / ReachHT normal forms (below): they imply BJ, which is false.
- PStage2 / UStage2⊤ / JFlat≠⊤: their only use was ChainCross_2 (through `chainCross_of_joinPost_stage`), which is now
  refuted. They are pointless.
- Every rung on the column of J is now either refuted or (JoinStage₃) silent. Every model here has R_3 = L. That
  suggests (it does not show) that a C1 proof through J ∈ R_3 has to use the stage-tight world, the clause every refuted
  column rung ignored.

**Why the 56-element evidence was wrong.** On ≤ 56 elements every one of these rungs had "two encodings with power".
At 72 elements, with J a coatom, they fail. This is the same corpus artefact as §⁴¹² (HingeAllLow and HingePJ at 56), one
size up.

## Reuse

These are real names, checked at source; the files are listed in the Frontier section.
- **Payoffs:** `c1World_of_edgeJoinStage_k` (EdgeJoinStage.lean), `c1World_of_chainCross`, `mem_succ_of_chainCross`, `c1World_of_joinStage3`, `chainCross_of_joinPost_stage`,
  `chainCross_of_joinStage_post`.
- **R_2 normal form:** `mem_two_iff_of_aBot`, `mem_two_iff_cert`, `b_flat_iff_cert`, `mem_two_of_flatLine_gfp`,
  `mem_one_iff_flat_of_aBot`, `a_bot_of_diagFree`.
- **Mine, outside the repo:**
  - `Gfp415.lean`: `gfpBridge_of_joinBridge`, `c1World_of_gfpBridge`, `mem_two_iff_gfpBridge`.
  - `Reach415.lean`: `IsReach`, `reach_of_prefixed`, `le_bJ_of_reach`, `le_bJ_of_lowReach`, `le_bJ_of_reach_fsharp`,
    `IsReachHT`, `reachHT_of_prefixed`, `le_bJ_of_reachHT`, `le_bJ_of_reachHT_fsharp`.
  - `#print axioms` gives only [propext, Classical.choice, Quot.sound] or fewer for all of them. There is no sorry and
    no native_decide or bv_decide.
- **Testers:**
  - `probes/enc415.py`: one-hot full F. It is brief412's enc412 plus FIXDESC/FIXX, the columns NJB, NGB, NCC and NEJ, and the
    flags HU1, ABOT, ROOM, EHTJ and EHTN.
  - `probes/desc415.py`: descents and F♯. It is direct414's desc414b plus the columns NLR, NLRz, NLRm, NLRe and NRH,
    and the flags JCO, HOlow, HOhigh, HTJ and HTF.
  - Brute-force checks: `probes/vrf415.py` (independent code), `probes/m415.py` with `probes/lr415.py`, and
    `runs/an/up.py` and `runs/an/bf.py` for stages and bridges.

## Lead programme: EdgeJoinStage_2(2), the rung that survives where JoinStage₂ and ChainCross_2 fail

**Candidate.** This is the frontier's lead of §34.3z⁴⁰¹, unchanged. It is not a new statement. It is the lowest
surviving rung that has content in my models.
- Hypotheses: every complete lattice of edge-height ≤ H; every monotone F with HU_1 (`HU F H 2 1`), and here also
  a(⊥) = ⊥; every nonempty successor-closed set S of height-2 rows (q < λ_q).
- Claim: some internal edge c → e has λ_c ⊔ λ_e ∈ R_2.

**Why this one.**
- ChainCross_2(2) is refuted at 72 (C1, below): `cex/b415_chaincross_hu1_closed_k2_U7R3.json`.
- JoinStage₃(2) holds in every model I found, but only because R_3 = L in all of them. That is no evidence: it is true
  for free.
- EdgeJoinStage_2 holds in all nine 72-element models in `cex/` (samples): every edge join lies in R_2. That includes the JoinStage₂ and ChainCross_2
  counterexamples, where R_2 ≠ L: there every edge join is in R_2 while J ∉ R_2. So it has content exactly where every
  column rung fails.

**Conditional payoff (proved).** EdgeJoinStage_2 ⟹ C1 (world) by `c1World_of_edgeJoinStage_k` (EdgeJoinStage.lean).
`c1World_of_edgeJoinStage` needs the edge join only in R_3 (frontier §4), so the R_3 form is a valid relaxation:
EdgeJoinStage_3(2).

**Placement.** It sits under C1 (world), beside JoinStage₃. The column rungs that used to feed it through J
(JBridge ⟹ JoinStage₂ ⟹ every edge join in R_2) are all refuted. A proof must find one edge join in R_2 without
passing through J.

**Testability.** Full F only: R_2 membership is not preserved under F ≤ F♯. The encoding is enc415 column NEJ (below).

**Hypothesis world.** HU_1 ∧ a(⊥) = ⊥ with a cycle set is non-vacuous at 72. Four stored models lie in it, with HU1
and aBot True in vrf415: `b415_bj_hu1_closed`, `b415_jbridge_hu1_closed`, `b415_joinstage2_hu1_closed` (= run G6) and
`b415_chaincross_hu1_closed`. Room: J ∉ R_2 and ⊤ ∉ R_2 in the last two.

**Mechanism seen (samples only).**
- In `b415_joinstage2_hu1_closed` and `b415_chaincross_hu1_closed` every edge join λ_c ⊔ λ_e has height 4 and lies in
  R_2, while J (height 6) does not.
- Every one of these joins has the a-certificate of `mem_two_iff_cert`: a flat y, never an atom, with join ≤ a(y).
  Only one of the twelve also has the b-certificate (a flat z with F(z,join) ≤ z).
- In all nine 72-element models every edge join lies below a(λ_c) or a(λ_e), the gfp of one of its own lines. The
  lines are not always flat (five of the nine models have a non-flat line), so this is not yet an R_2 certificate.
- Conjecture shape for LineRoute(2): under HU_1, some edge join of S lies below a(y) for a flat y ≤ λ_c ⊔ λ_e. In the
  nine models (samples) this holds for at least two edges each, but not for every edge (it fails at 1–4 edges in five
  models). So it must stay existential. The working instance should test it as a column before trying to prove it.

**Mode.** Exact SAT on named lattices, then the LineRoute(2) proof attempt.

**Limit.** D1 decides 72 elements (one encoding, a(⊥) = ⊥, any successor-closed S, any J). gl_U8_R3_s2 (84) has no closed HU_0 ∧ HO model with J a
coatom (UNSAT 804 s); the open-S world there was not rerun.

**Decisive open step.** LineRoute(2): an edge join in R_2 from HU_1 alone, at a height-4 join of two lines. It must not
go through J, which is refuted at every column rung.

Report lines (lead and the refuted rung just below it):

```
EdgeJoinStage_2(2), HU_1, a⊥=⊥, S successor-closed (open J) | gl_U7_R3_s4 (72) exact (D1) | ∃F,S with every internal edge join ∉ R_2; SAT refutes
  branch D1: hypothesis models ≥ 4 stored | candidate failures: none (UNSAT 8797.3 s, 973190 vars / 21793741 clauses) | mutant: HU_0 form (no HT at atoms) SAT on the same lattice (D2, 87.9 s, replay OK, runs/d2/m_d2.json; also frontier s401_ejs2_hu0_k2_U8R4 at 48); column NEJ SAT without world at 48 (d0) -> holds with power at 72 (one encoding; a⊥ = ⊥ assumed)
ChainCross_2(2), HU_1, closed, J≠⊤, a⊥=⊥ | gl_U7_R3_s4 (72) exact (C1) | ∃F,S,x on the column-J chain with J≰x, x∉R_2; SAT refutes
  branch C1: hypothesis models ≥ 3 | candidate failures: SAT 645.9 s, replay OK, vrf415 ChainCross2 False (chain [0,33,68,71], 68∉R_2, J=67) -> refuted (72)
ChainCross_2(2), same | sm_U7_R2_s13 (56) exact (C2) | same | UNSAT 3299.7 s -> holds at 56: the size artefact again (56 holds, 72 fails)
ChainCross_2(2) with HU_0 ∧ HO instead of HU_1 (weaker-world sibling, not a mutant with power) | gl_U8_R4_s3 (48) exact (C3) | same | UNSAT 273.9 s -> holds at 48; 48 is silent for this rung
```

## Other programmes

**P2. Close the stage-tight question on the 72-element lattice: StageTight(2) / C1 (world) itself.**
- Every counterexample here has R_3 = L, so it is outside the C1 world.
- A search for HU_1 ∧ closed ∧ (every z ∈ R_3 has h(z) ≤ 3) on gl_U7_R3_s4 would be a direct C1 counterexample search,
  with exact SAT meaning "C1 (world) refuted". It is in neither of my encoders.
- The working instance should extend enc415 with an R_3 encoding (stage certificates as in `mem_two_iff_cert`, one level
  up).
- Status: untestable here (no encoder).

**P3. Re-run the other surviving C1 rungs on gl_U7_R3_s4: EntryC1(2) and AHC1(2).** Both are open (§2b), and their
evidence is on ≤ 53 elements and #18 only. Every column rung that had the same kind of evidence failed at 72 in this
brief.
- Calibrators: the nine 72-element models in `cex/` are HU_1 or HU_0 ∧ HO cycle models with R_3 = L, so EH_2 and AH_2
  should fail in them. A model where EH_2 or AH_2 holds would be a counterexample to EntryC1 or AHC1.
- Checking EH_2 (R_2 of height ≤ 3) on them takes one line with `runs/an/bf.py`: max h R_2 is 6 or 7 in every model,
  so EH_2 fails there (samples). Those models therefore do not refute EntryC1.
- Status: not run exactly.

**P4. The descent normal forms, kept as tools, not as routes.**
- `le_bJ_of_reach` and `le_bJ_of_reachHT` (Lean, proved) reduce BJ to a statement about S-descents and F♯ alone.
- Exact runs show the abstraction is lossy even where BJ holds:
  - LowReach is refuted at 72 (R5), with BJ true there.
  - ReachHT is refuted at 72 under edge-meet HT on columns ≤ J (E6), and under full edge-meet HT (E9).
- Since BJ itself is false at 72, these are no longer routes. They remain a ready template for any future "x prefixed
  ⟹ J ≤ x" statement.

## Probe scripts

**enc415.py (one-hot full F; copy of brief412 enc412.py).**
- Variables: f(x,y,v) one-hot for F(x,y) = v, with monotonicity; row descents; landings; edges; s(q) for S; j(z) one-hot
  for J.
- Additions in this brief:
  - **NJB:** for all z, y, v with z ≤ v: ¬j(z) ∨ ¬f(⊥,y,⊥) ∨ ¬f(y,z,v). SAT ⟺ no flat y with J ≤ F(y,J).
  - **NGB:** for all z₀ ≤ z ≤ v: ¬j(z₀) ∨ ¬f(⊥,y,⊥) ∨ ¬f(y,z,v). SAT ⟺ no flat y has a post-fixed point above J,
    i.e. J ≰ a(y).
  - **NCC (needs ABOT):** exact chain variables, with ch(v) ⟺ v = ⊥ ∨ ⋁_{w<v} (ch(w) ∧ F(w,J) = v), well founded by the
    strict order. A selected x with ch(x), J ≰ x, x not flat, no flat y with x ≤ w ≤ F(y,w), and no flat z with
    F(z,x) ≤ z. This is x ∉ R_2 by `mem_two_iff_cert`.
  - **NEJ (needs ABOT):** for every candidate edge c → e with landings l₀, l₁, if s(c) ∧ s(e) ∧ E(c,e) ∧ Land(c,l₀) ∧
    Land(e,l₁), then NR2(l₀ ⊔ l₁). NR2(x) forces the three `mem_two_iff_cert` exclusions at x. SAT ⟺ some S has every
    internal edge join outside R_2.
  - **HU1:** F(t,B) ≰ t for every atom t and every high B ≥ t (always run with HU0, which is the s = ⊥ case).
  - **ABOT:** a(⊥) = ⊥.
  - **ROOM:** ⊤ ∉ R_2, given a(⊥) = ⊥.
  - **EHTJ / EHTN:** edge-meet HT only on B ≤ J / B ≰ J.
  - **FIXDESC=model.json:** imposes that model's S and S-descent steps; F is otherwise free.
  - **FIXX=x:** fixes the NBJ witness.
- Replay: lat410 and lm412 brute force on the solved F (S_ok, HU0, HO, EHT, THT, BJ, JOut, JB, GB, aBot, topR2, chain,
  CC2, JinR2, JinR3, EJ2), printing `REPLAY OK` only when every flag and the column agree.

**desc415.py (descents and F♯; copy of direct414 desc414b.py).**
- **NLR / NLRz / NLRm / NLRe:** one-hot z, J ≰ z, z a LowReach set (start atoms, item step, descent step).
  NLRm drops the item step; it is the deliberately false mutant.
- **NRH:** the HT start, z ⊓ F♯(s,B) ≰ s at s = ⊥ and at the edge atoms ≤ z, for high B ∈ [s,J].
- **HTJ / HTF:** edge-meet HT for F♯ on B ≤ J / on all high B.
- Replay: `lr415` violators (`probes/lr415.py`).

**vrf415.py.** Independent brute force with its own lattice code. It checks shape, closed, HU_0, HO, JOut, edge and trace
HT, b(J), BJ, R_0–R_3, JoinPost0, the JBridge and GfpBridge witnesses, HU_1 and distributivity. It was run on every file
in `cex/`.

### Run table

Budget: five exact runs on named lattices. R1–R5 used them, on the first lead (LowReach). **Every later run exceeds the
budget**, and they are all listed here.

```
label  script    lattice (n)         flags                          column  result            time    model / note
R1     desc415   gl_U8_R4_s3 (48)    HU0,HO,JNT,CLOSED              NLRm    SAT, replay OK    8.0 s   runs/r1/m_NLRm_48.json (log not kept) = cex/b415_lrmutant_hu0ho_closed_k2_U8R4.json
R2     desc415   sm_U7_R2_s13 (56)   HU0,HO,JNT,CLOSED              NLR     UNSAT             239.0 s 145569 vars / 662125 clauses
R3     desc415   gl_U8_R2_s1 (53)    HU0,HO,JNT,CLOSED              NLR     UNSAT             266.7 s
R4     desc415   sm_U7_R2_s13 (56)   HU0,HO,JNT,CLOSED              NLRm    SAT, replay OK    33.2 s  cex/b415_lrmutant_hu0ho_closed_k2_g56.json
R5     desc415   gl_U7_R3_s4 (72)    HU0,HO,JNT,CLOSED              NLR     SAT, replay OK    48.7 s  cex/b415_lowreach_hu0ho_closed_k2_U7R3.json
--- over budget ---
E1     desc415   sm_U7_R2_s13 (56)   HU0,HOlow,JNT,CLOSED           NLR     SAT, replay OK    18.2 s  outputs only at low items do not suffice
E2     enc415    gl_U7_R3_s4 (72)    HU0,HO,JNT,CLOSED, FIXDESC=R5  NBJ     SAT, replay OK    15.1 s  cex/b415_bj_hu0ho_closed_k2_U7R3.json  (TARGET REFUTED)
E3     enc415    gl_U7_R3_s4 (72)    same, FIXDESC=R5               NJOUT   SAT, replay OK    16.9 s  cex/b415_jout_hu0ho_closed_k2_U7R3.json
E4     enc415    gl_U7_R3_s4 (72)    HU0,HO,EHT,..., FIXDESC=R5     NBJ     UNSAT             17.3 s  (only these descents)
E5j/n  enc415    gl_U7_R3_s4 (72)    HU0,HO,EHTJ / EHTN, FIXDESC=R5 NBJ     UNSAT / UNSAT     13.7/14.4 s
E6     desc415   gl_U7_R3_s4 (72)    HU0,HO,HTJ,JNT,CLOSED          NRH     SAT, replay OK    94.2 s  cex/b415_reachht_hu0hohtj_closed_k2_U7R3.json
E7     desc415   sm_U7_R2_s13 (56)   HU0,HO,HTJ,JNT,CLOSED          NRH     UNSAT             256.6 s
E8     desc415   gl_U7_R3_s4 (72)    HU0,HO,HTJ,JNT,CLOSED          NLR     SAT, replay OK    56.9 s
E9     desc415   gl_U7_R3_s4 (72)    HU0,HO,HTF,JNT,CLOSED          NRH     SAT, replay OK    75.5 s  runs/e9/m_e9.json
E9fix  enc415    gl_U7_R3_s4 (72)    HU0,HO,EHT,JNT,CLOSED, FIXDESC=E9  NBJ SAT, replay OK    11.4 s  cex/b415_bj_hu1_closed_k2_U7R3.json (HU_1 holds)
E9fx   enc415    gl_U7_R3_s4 (72)    HU0,HO,..., FIXDESC=E9, FIXX=69 NBJ    SAT, replay OK    13.6 s
J1a    enc415    gl_U7_R3_s4 (72)    HU0,THT,JNT,CLOSED, FIXDESC=E9fix NJB  SAT, replay OK    11.4 s  cex/b415_jbridge_hu1_closed_k2_U7R3.json (HU_1 holds)
J1b    enc415    gl_U7_R3_s4 (72)    HU0,JNT,CLOSED, FIXDESC=E2     NJB     SAT, replay OK    12.7 s
J1c    enc415    gl_U7_R3_s4 (72)    HU0,HU1,THT,..., FIXDESC=E9fix NJB     SAT, replay OK    11.9 s
G1     enc415    gl_U8_R4_s3 (48)    HU0,HO,JNT,CLOSED              NGB     UNSAT             197.8 s
G2     enc415    sm_U7_R2_s13 (56)   HU0,HO,JNT,CLOSED              NGB     UNSAT             1059.1 s
G3     enc415    gl_U7_R3_s4 (72)    HU0,HO,JNT,CLOSED              NGB     SAT, replay OK    837.1 s cex/b415_joinstage2_hu0ho_closed_k2_U7R3.json
G4     enc415    gl_U7_R3_s4 (72)    HU0,THT,JNT,CLOSED             NGB     killed by me, unfinished (redundant after G6: HU_1 ⟹ trace HT)
G6     enc415    gl_U7_R3_s4 (72)    HU0,HU1,JNT,CLOSED             NGB     SAT, replay OK    223.8 s cex/b415_joinstage2_hu1_closed_k2_U7R3.json
C1     enc415    gl_U7_R3_s4 (72)    HU0,HU1,JNT,CLOSED,ABOT        NCC     SAT, replay OK    645.9 s cex/b415_chaincross_hu1_closed_k2_U7R3.json
C2     enc415    sm_U7_R2_s13 (56)   HU0,HU1,JNT,CLOSED,ABOT        NCC     UNSAT             3299.7 s 525899 vars / 9068967 clauses
C3     enc415    gl_U8_R4_s3 (48)    HU0,HO,JNT,CLOSED,ABOT         NCC     UNSAT             273.9 s
D1     enc415    gl_U7_R3_s4 (72)    HU0,HU1,ABOT (S open, J free)  NEJ     UNSAT             8797.3 s 973190 vars / 21793741 clauses
D2     enc415    gl_U7_R3_s4 (72)    HU0,ABOT (mutant: no atom HT)  NEJ     SAT, replay OK    87.9 s  runs/d2/m_d2.json
```

**Calibrations.** These have fixed descents or no world, so they are not budgeted; each is reported with its meaning.
- FIX on the alllow descents (sm56):
  - NLR, NLRm, NLRz and NLRe are UNSAT (0.3–0.5 s); brute force agrees.
  - HOlow and HOhigh are SAT.
- s414_adjfloor_honb: HOlow UNSAT, HOhigh SAT.
- NRH with fixed descents:
  - R5 descents: UNSAT, while NLR is SAT there.
  - s414_adjfloor_honb descents: UNSAT.
  - s413_rowfloor_hotop descents with HTJ: SAT (violators 27, 32, 42, 43, 45, 52).
- NGB, which fails without a world:
  - gl_U8_R4_s3: SAT with flags JNT, with JNT,CLOSED, with HU0,JNT and with HU0,JNT,CLOSED (4.5–13.4 s, all replay OK).
    So HU_0 alone does not give GfpBridge.
  - Fixed 72-element descents (E2, E9fix, J1a): UNSAT, even without HU_0. These descents alone do not refute it.
- NCC:
  - gl_U8_R4_s3 with JNT,ABOT: SAT, replay CC2 False (column has power).
- NEJ:
  - gl_U8_R4_s3 with ABOT only: SAT 73.3 s, replay EJ2 = [] (column has power).
  - Fixed G6 and E9fix descents under HU_1: UNSAT.

**Vacuity and room checks.** These are not budgeted. SAT means the world has a model.
- `vac/` and `vac2/`:
  - gl_U7_R3_s4 with HU0,HO,JNT,CLOSED,JCO: SAT 41.4 s. J is a coatom at 72.
  - c722_18 (closure 7 22 11 20 #18, 69 elements, non-distributive) with HU0,HO,JNT,CLOSED: SAT 113.6 s, replay OK.
    This resolves the vacuity run owed from brief run 63.
  - gl_U8_R3_s2 (84) with HU0,HO,JNT,CLOSED,JCO: UNSAT 804.0 s. There is no model with J a coatom (J ≠ ⊤ without JCO
    was not rerun).
  - HTJ world (HU0,HO,HTJ,JNT,CLOSED): SAT on gl_U7_R3_s4 (81.9 s), gl_U8_R2_s1 (41.6 s) and sm_U7_R2_s13 (92.4 s).
- `g5/`: gl_U8_R4_s3 with HU0,HO,JNT,CLOSED,ROOM: SAT 68.1 s. Room for R_2 statements exists at 48, so G1 had power in
  the room dimension.

### Report lines

```
LowReach(2) (my first lead) | gl_U8_R4_s3, gl_U8_R2_s1, sm_U7_R2_s13, gl_U7_R3_s4 exact | ∃ descents,S,z reach set with J≰z; SAT refutes
  branch HU0∧HO closed J≠⊤: models yes | failures: 53 no, 56 no, 72 YES (R5) | mutant NLRm SAT 48, 56 -> refuted (72)
JointReach / EY forms | gl_U7_R3_s4 exact (R5 model, brute force) | same | violators [67] / EY fails -> refuted (72)
LowReach with outputs only at low items | sm_U7_R2_s13 exact (E1) | -> refuted (56)
ReachHT(2), HT on B ≤ J | sm_U7_R2_s13, gl_U7_R3_s4 exact | world HTJ non-vacuous on 53/56/72 | 56 UNSAT (E7), 72 SAT (E6) | mutant NLR SAT 72 (E8) -> refuted (72)
ReachHT(2), full edge HT | gl_U7_R3_s4 exact (E9) | -> refuted (72)
HingeOut-BJ_closed(2) at J≠⊤ = TARGET | gl_U7_R3_s4 exact (E2) | ∃F,S,x prefixed in column J, J≰x; SAT refutes | -> refuted (72)
BJ(2) / EdgeBJ(2) / JoinPost0(2) / JoinPost0_tr(2) / FlatCross(2), HU_1 | gl_U7_R3_s4 exact (E9fix) | -> refuted (72)
HingeJOut(2), HU_0∧HO (and with HU_1) | gl_U7_R3_s4 exact (E3, E9fix) | -> refuted (72)
TraceJBridge(2) / JBridge(2), HU_1 | gl_U7_R3_s4 exact (J1a, J1c) | -> refuted (72); mutant n/a (refutation)
GfpBridge(2), HU_0∧HO | gl_U8_R4_s3, sm_U7_R2_s13, gl_U7_R3_s4 exact | world models yes, room at 48 (g5) | 48 UNSAT, 56 UNSAT, 72 SAT | mutant HU_0-only SAT on 48 -> refuted (72)
GfpBridge(2) = JoinStage₂(2), HU_1 | gl_U7_R3_s4 exact (G6) | J∉R_2 replayed by vrf415 | -> refuted (72)
ChainCross_2(2), HU_1 | gl_U7_R3_s4 exact (C1) | -> refuted (72); see the lead lines for C2, C3
EdgeJoinStage_2(2), HU_1, a⊥=⊥ | gl_U7_R3_s4 exact (D1) | UNSAT; mutant HU_0-only SAT (D2) -> holds with power (72, one encoding)
```

## Already failed (do not retry)

- Everything in the table above marked "refuted (72)". All counterexamples are in `cex/` and verified by `vrf415.py`
  (independent code) and by `m415` / `lm412` / `vrf412` / `vrf414` replays.
- **Mechanism (Q1), BJ failure, read from `b415_bj_hu1_closed`:**
  - S is a closed 6-cycle 8 → 10 → 17 → 16 → 14 → 9 → 8.
  - J = 70 = {0,2,3,4,5,6} is a coatom.
  - The column-J chain is ⊥ → 27 → 69 with 69 = {0,1,3,4,5,6}, and F(69,J) ≤ 69.
  - Every hinge output holds, and HT holds at every atom (HU_1).
  - The only JOut failure is the high item (16 → 14, t = 4), with hingeTop 56 = {0,1,2,4,5} ≰ J. The item's output
    lives at a column above J and never reaches column J.
  - The §⁴¹⁴ failures had the missing output at a low item; at 72 the decisive item is high.
- **HO as a descent condition (Q2), my derivation, not formalized.** In a distributive lattice:
  - HO(F♯) at (p,c,t) holds iff, for every row q ∈ S with t ≤ q and every descent point d_i(q) ≥ U♯ with i < m_q,
    c ≤ d_{i+1}(q) ⊔ t. Here U♯ = hingeTop F♯ t λ_p λ_c.
  - Reason: `hingeOut_iff_top`; F♯(t,U♯) is the meet of those d_{i+1}(q); and x ⊔ ⋀S = ⋀(x ⊔ s) in a finite
    distributive lattice. The empty meet is ⊤.
- **Abstract search (Q4):** not done.

## Hard constraints

These are the ones that bind the working instance.
- Pin 9f23814.
- Never more than 4 long runs at once. enc415 on 72 elements takes about 6 GB of resident memory: run at most two of
  those together on a 15 GB machine.
- Poll in loops of at most 590 s; leave no background process.
- Lean: no sorry, no new axioms, no native_decide/bv_decide; `#print axioms` must give only propext, Classical.choice
  and Quot.sound.
- Never report samples as evidence. Every stage, chain and bridge statement above marked "samples" was read off at most
  the five 72-element models.

## Formalization order

1. Nothing is needed for the refutations: they are concrete finite models, replayed by independent brute-force
   checkers, as for every banked model in the log.
2. Move `Gfp415.lean` into the repo if the GfpBridge name is kept for the record. Its three lemmas compile against the
   pin. They are useful only as the placement JBridge ⟹ GfpBridge ⟺ JoinStage₂ (given HU_0 at J, a(⊥) = ⊥, and b(J)
   not flat).
3. `Reach415.lean` is now only a template; do not move it unless a future "prefixed ⟹ above J" statement needs it.
4. The two distributive facts (owed since §⁴¹⁰) are still owed. They are pointless for BJ now; only a surviving rung
   that cites them would revive them.
5. EdgeJoinStage_2 / LineRoute: no Lean work until D1 and the next lattices decide it at 72 and above.

## Expected report

For each item, return one verdict from: proves / conditional lemma / normal form / new conjecture / collapses onto X /
restatement / refuted / untestable here / vacuous here.
- **The refutation cluster** (target, BJ, EdgeBJ, HingeJOut, JoinPost0(_tr), FlatCross, TraceJBridge, JBridge, GfpBridge,
  JoinStage₂): expected *refuted* once the working instance re-checks each model with its own tester. The order
  encoding should be used as the second encoding where it runs at 72.
- **ChainCross_2(2):** expected *refuted* (C1 model).
- **EdgeJoinStage_2(2):** at 72, a second encoding (order encoding) without a(⊥) = ⊥; then 84–96 elements. Expected *holds with power* or *refuted*.
- **LineRoute conjecture shape** (some edge join below a(y) for a flat y ≤ that join): *new conjecture*, to be tested as a column first.
- **JoinStage₃(2):** *untestable here* until a model with ⊤ ∉ R_3 exists on a lattice of more than 56 elements.
- **P2:** *untestable here* until an R_3 encoder exists.
- **P3:** each rung *refuted* or *holds with power* on gl_U7_R3_s4.
- **P4:** *normal form* (proved, lossy).

## Frontier corrections

1. **§2b BJ(2), EdgeBJ(2), HingeOut-BJ(2) (closed, J ≠ ⊤), HingeJOut(2), JoinPost0(2), JoinPost0_tr(2), FlatCross(2)
   move to §2c.**
   - Witness: `brief415/cex/b415_bj_hu1_closed_k2_U7R3.json` on gl_U7_R3_s4 (72 elements, H 7, distributive).
   - What holds there: closed 6-cycle; J = 70, a coatom; HU_1, hence HU_0, trace HT, edge HT, HO and OAF;
     a(⊥) = ⊥ and b(⊤) = ⊤.
   - What fails: b(J) = 69, with x = 69 prefixed and J ≰ x; JoinPost0; FlatCross; JOut at (16 → 14, 4).
   - The HU_0 ∧ HO version with HT failing is `b415_bj_hu0ho_closed_k2_U7R3.json`.
2. **§2b TraceJBridge(2) and JBridge(2) move to §2c.**
   - Witness: `b415_jbridge_hu1_closed_k2_U7R3.json` (HU_1, closed, J = 70, no flat y with J ≤ F(y,J)).
   - BJ, J ∈ R_2 and J ∈ R_3 all hold there.
3. **§2b JoinStage₂(2) and ChainCross_2(2) move to §2c.**
   - ChainCross_2 witness: `b415_chaincross_hu1_closed_k2_U7R3.json` (HU_1, closed, J = 67 a coatom; chain [⊥,33,68,⊤];
     68 ∉ R_2 and 68 not above J; JoinPost0 fails; every edge join is in R_2; J ∈ R_3 because R_3 = L).
   - Witness: `b415_joinstage2_hu1_closed_k2_U7R3.json` (HU_1, closed, J = 70; J ∉ R_2, J ∈ R_3, ⊤ ∉ R_2; JoinPost0
     holds, ChainCross_2 holds).
   - Under HU_0 ∧ HO: `b415_joinstage2_hu0ho_closed_k2_U7R3.json`.
   - The §3 arrows "JoinStage₂ ⟸ JBridge ⟸ TraceJBridge" and "J ≠ ⊤: ⟸ BJ ∧ FlatCross" lose their sources.
   - Every arrow into ChainCross_2 loses its use.
4. **§8 NEXT is pointless as written.** HingeJOut(2) ∧ AdjFloor/EdgeFloor aims at BJ, which is false. AdjFloor,
   EdgeFloor, RowFloor and PHub hold in both BJ counterexamples, so they were never the obstacle.
5. **§0/§7 evidence caveat.** The "two encodings with power" for the rungs in 1–3 came from the generic lattices of ≤ 56
   elements, plus #18/#14, where R_2 statements are true for free. At 72 they fail. Add gl_U7_R3_s4 to the standard corpus for every HU_1 rung (the §4 design rule "run on a generic
   lattice" needs "and on gl_U7_R3_s4").
6. **§7 owed item resolved.** The non-distributive vacuity run on closure 7 22 11 20 #18 is SAT (113.6 s): HU_0 ∧ HO ∧
   closed ∧ J ≠ ⊤ has a model there.
7. **§7.** gl_U8_R3_s2 (84) has no HU_0 ∧ HO ∧ closed model with J a coatom (UNSAT 804 s). gl_U7_R3_s4 does (SAT 41.4 s).
   This answers "corpora above 56 elements with J a coatom" from §8.
8. **No mismatches** were found between the commission's statements of §34.3z⁴¹¹–⁴¹⁴ and the log at source.
9. **§2b EdgeJoinStage_2(2): add "gl_U7_R3_s4 (72) one-hot unsat 8797.3 s with a(⊥) = ⊥ (brief415 D1); HU_0 mutant SAT
   there (D2)".** The frontier's owed list asked for a wider generic lattice (gl_U8_R3_s2 or gl_U7_R5_s5); this is the
   first decision on a generic (gl) lattice above 53 elements.
10. **§2b C1 (world), JoinStage₃(2) and EdgeJoinStage_2(2) stay open.** None of the 72-element models has R_3 tight (all
   have R_3 = L), so C1 is untouched and JoinStage₃ is silent there.
