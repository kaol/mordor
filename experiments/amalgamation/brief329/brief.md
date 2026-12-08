# Brief run 32: the bottom of a 2-cycle's staircase

## Repository and pin

- Repository: /home/user/mordor at commit 2058ffb. It was read only.
- Research log: docs/rounds/26-v3.7.md, §34.3z³²⁶–³²⁸.
- Frontier snapshot: /tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/frontier.md.
- Brief directory, called `BR` below: /tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/
- Lean was checked in the scratch copy /tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/leanw with Lean 4.28.0, using `lake env lean BR/TwoCycleJump.lean`.

## Mission

Stop choosing a frontier corner. Argue about the **bottom of the whole high staircase** of a 2-cycle: the meet B of the two last high descent elements. Every high staircase corner lies above B.

Show that B certifies (Cert1). Do this in W0 with NoFix dropped, which is the world where `fixed_of_cert1` turns a certificate into a μ-fixed atom.

## Frontier

### Setting

- L is a lattice of finite height (`NoChain α (H+1)`). F is monotone in both arguments.
- φ = F(⊥,·) and Z = φ⁻¹(⊥).
- λ(x) is the first element of height ≤ 2 on row x's descent u_j = (F x)^j ⊤. Its index is i(x).

### Worlds and certificates

- **W0**: a(⊥) = ⊥, ZT (`hk2`: R_2 tight), ⊤ high, and n1. Consequences:
  - every Z row lands;
  - Tb holds at every Z row (`tb_of_tight`).
- **NoFix**: there is no μ-fixed atom. A μ-fixed atom q is an atom of Z with λ(q) ∉ Z and φ(λ(q)) = q.
- **Cert1 row**: z ∈ Z, z ≠ ⊥, λ(z) ∉ Z and φ(λ(z)) ≤ z.
- `fixed_of_cert1` (Cert1Fixed.lean) uses only NoChain, ZT, a(⊥) = ⊥ and ⊤ high. It turns a Cert1 row into a μ-fixed atom φ(λ(z)).

### 2-cycles and the object B

A **2-cycle** is a pair of atoms c ≠ d with λ(c) = d and λ(d) = c.

| Object | Definition |
|---|---|
| U | u_{i(c)−1}, the last high element of row c |
| V | v_{i(d)−1}, the last high element of row d |
| B | U ⊓ V |
| J | c ⊔ d |

### Open targets

- **Base**: W0 ∧ NoFix has no 2-cycle of atom landings. This is frontier §2's TwoCycleBase, in the form "TCX ⟹ no 2-cycle in W0 ∧ NoFix".
- **General sinks**: then exclude K-edge bad pairs from every sink. These are SKUL and SKUL♭ on the ladder.

### Sharpness (frontier §7, rechecked on s281 with probes/s281chk.py)

In s281 (W0, H 12) the 2-cycle {2, 5} is fix-free, and its only μ-fixed atom 4 lies outside the sink. The full-staircase minimal low corners are 2, 11, 13 and 5. Corners 11 and 13 are Cert1.

What the frontier does not record: **B = u_6 ⊓ v_5 = 4**. This is the μ-fixed atom itself, and it lies below both Cert1 corners.

## Ladder audit

1. **The base needs no ColourGain when argued at B.**
   - TCX's payoff goes through `colourGain`, because TCX lives in W with CG.
   - BCert lives in W0 without NoFix and without CG. Its payoff uses only `twoCycle_B_Z` (new, Lean), `fixed_of_cert1` and W0 landing.
   - So BCert is a sufficient condition for the base that sits in a strictly larger world than TCX.
   - TCX and BCert are incomparable as stated: different worlds, and different objects (frontier PJ versus B).
2. **TCF2 (TwoCycleFC) and its mutant TCJ2 were silent for a structural reason.**
   - The 2-cycles split into two regimes:
     - R1: J ≤ B, which forces B = J, a pair-join of height 2.
     - R2: otherwise.
   - On R1, TCJ2 coincides with the B-statement. On the H6 and width corpora only R1 occurs.
   - Exact runs:
     - R1 occurs at width 2/5 and at H10 0/4.
     - R2 occurs at width 0/5 and at H10 1/4 (lpath #1).
   - TCJ2 therefore has power only on R2, and R2 first appears at H10.
   - The frontier's "TCJ refuted only at H12" is out of date. TCJ2 is refuted at H10 (cex/tcj2_lpath_h10.json).
3. **B is not a frontier corner.**
   - In s281 and lpath #1, B is an atom strictly below low corners: its index parents are already low.
   - BCert therefore does not imply TCF2, and is not one more "selected corner" statement.
   - B is the infimum of the high staircase.
4. **The B route does not extend to general K-edge bad pairs.** The same B, taken for a K-edge bad pair in W0, is not Cert1 in general.
   - Refuted on bank model s326_kflc_h6: |L| 25, H 6, pair (2, 4), B = 8. See cex/bcertk_w0.json.
   - So the route to general sinks must reduce to 2-cycles (programme B), not reuse B pair by pair.

## Reuse

Lemmas used, all checked at source:

- **Cert1Fixed.lean:** fixed_of_cert1, certAtom_of_cert1Row.
- **PinWorld.lean:** meetLink, exitLine_atomLanding, prefixed_above_atomLandings, twoCycle_join_desc, twoCycle_join_late.
- **SinkKHint.lean:** fixFree_closed_kbad, desc_meet_closed, desc_meet_prefixed, staircase_exit_atom, staircase_above_twoCycle.
- **SelfLand.lean:** crossAtom.
- **SelfStar.lean:** selfStar, selfStar_W0, star_W0.
- **PLSTrap.lean:** plsTrap, first_high_step, exists_leave.
- **ThinColour.lean:** join_of_two_atoms, land_capture.
- **LateParent.lean, section Landing:** land_not_le, exit_atom, tb_of_tight, exitFixed_of_dom, ta_iff_lands.
- **StairB1.lean:** landEq_of_above, exists_first_low.
- **PairTrap.lean:** colourGain.
- **WalkHinge.lean:** hinge, noClosedCycle, exists_pendant.

**New, proved:** BR/TwoCycleJump.lean (imports Mordor.Cert1Fixed). There is no sorry, and `#print axioms` shows only propext, Classical.choice and Quot.sound.

- `inf_eq_bot_of_atoms`.
- **`crossAtom_jump`**: crossAtom for a row that only *jumps over* a height-2 p, meaning p ≤ (F q)^n ⊤ and (F q)^{n+1} ⊤ ≤ p.
  - Hypotheses: Tb at q, q ≤ y, and row y leaves ↑p at a high index K.
  - Conclusion: some high X has F(q,X) = φ(X), an atom ≤ p, ≠ q and ≤ (F y)^{K+1} ⊤.
  - q need not be an atom.
- `jumpPair_cross`: two such rows share one cross atom τ ∉ {c, d}.
- **`twoCycle_B_Z`**: φ(B) = ⊥. This needs no hypothesis on F beyond monotonicity.
- `twoCycle_connector`: under ZT, φ(U) = d and φ(V) = c. These are the connector columns of the §328 anatomy.
- `twoCycle_third_W0` (W0, R1; no NoFix, no CG):
  - φ(J) = ⊥ and h(J) = 2;
  - a colour τ ∉ {c, d} lies below J, with τ = φ(X) for a high X;
  - row J leaves ↑J at a K with τ ≤ (F J)^{K+1} ⊤.
- `twoCycle_R1_absurd`.
- `plsTrap_jump`, `selfStar_jump`, **`jumpStar_W0`**: star_W0 for rows that jump over m.
- **`twoCycle_third_free_W0`** (W0, R1): the third colour τ ≤ J has no low descent element above c or above d. In other words, τ has no K-edge back into the cycle.

## Lead programme: BCert

| Field | Content |
|---|---|
| **Candidate** (conjectural) | In W0 with NoFix dropped (CG not assumed), for every 2-cycle c, d of atom landings, B = u_{i(c)−1} ⊓ v_{i(d)−1} is a Cert1 row: B ≠ ⊥, λ(B) ∉ Z, φ(λ(B)) ≤ B. |
| **Payoff** (paper; every step a Lean lemma) | Assume W0 ∧ NoFix has a 2-cycle. `twoCycle_B_Z` gives B ∈ Z. W0 makes row B land, which supplies `hi` and `hmin`. BCert supplies `hex` and `hdom`. `fixed_of_cert1` then gives a μ-fixed atom φ(λ(B)), contradicting NoFix. So **BCert ⟹ Base**, with no colourGain. |
| **Placement** | BCert ⟹ Base. BCert and TCX are incomparable (different worlds). BCert does not imply TCF2 (B is not a corner). BCert restricted to R1 is TCJ2 restricted to R1. BCertK (same B for every K-edge bad pair) is refuted. |
| **Testability** | Finitely refutable. The hypothesis world W0 ∖ NoFix has 2-cycle models (vacuity map). Not vacuous, so no relaxation is needed. |
| **Anatomy of a counterexample** | A W0 2-cycle with B = ⊥, λ(B) ∈ Z, or φ(λ(B)) ≰ B. Samples show B is either J (R1) or a third atom (R2). A counterexample most likely lives in R2, which first appears at H10 on the corpora. One step of room above that is H11/H12, width at H10, landing index ≥ 6 (lpath #1 has i = 5, 5; s281 has 7, 6), and two 2-cycles in one model. |
| **Mode** | Signature inversion. B is the infimum of the staircase, not a corner predicted to certify. The certificate is also argued in the world where NoFix is dropped, so it is a positive statement. |
| **Limit** | Gives the base only. General sinks need programme B. BCertK shows that B does not certify for general K-edge bad pairs. |
| **Decisive open steps** | See below. |

**Decisive open steps, by regime.**

- **(R1)** The third colour τ of `twoCycle_third_free_W0` is μ-fixed, with λ(J) = λ(τ) ∉ Z. Then φ(λ(J)) = τ ≤ J, which is Cert1. This is programme C.
  - The obstacle recorded in §328 still applies: landEq_of_above's hypothesis fails at the connector columns U and V, whose φ-values are the cycle colours (`twoCycle_connector`).
  - The jump-star lemma removes the "τ points back" case, so the remaining step is the landing equality itself.
- **(R2)** B is an atom and B is μ-fixed. For an atom of Z, Cert1 is the same as μ-fixed. Untested sub-steps:
  - B is an atom (true in both R2 instances checked, lpath #1 and s281; samples only);
  - B ≠ c, d;
  - B ≤ every low corner of the staircase.
  - Suggested tool: exitLine_atomLanding at the low corners above B (staircase_exit_atom). In s281 both Cert1 corners 11 and 13 exit with colour 4 = B.

**Probe evidence (exact):** see the report lines.

- R2 at H10: BC 0/4, mutant TCJ2 1/4. This is provisional on R2.
- R1: silent by search, because the mutant coincides with the candidate there and R2 does not occur. R1 is half-proved in Lean.

**Bank replay:** 37 W0 bank models contain 3 2-cycles (1 R1, 2 R2).

- BC fails 0 times.
- TCJ2 fails on both R2 cycles.

## Programme B: SinkToCycle (STC), the route to general sinks

| Field | Content |
|---|---|
| **Candidate** (conjectural) | In W0 with NoFix dropped (CG not assumed): every nonempty set S of colours that is forward-closed under K (c → e iff colour e ≤ λ(c)) and has no μ-fixed member contains a 2-cycle of atom landings. |
| **Payoff** (paper) | In W0 ∧ NoFix the set of all colours is forward-closed and has no fixed member. It is nonempty because `colourGain` puts a colour below every landing. STC gives a 2-cycle, and Base excludes it. So **STC ∧ Base ⟹ CertAtom**, and with BCert, **STC ∧ BCert ⟹ CertAtom**. |
| **Placement** | Under the base, STC ⟹ CertAtom. Compare fixFree_closed_kbad, which says such an S contains a K-edge bad pair. STC sharpens this to a 2-cycle of atom landings: no long cycles, and no PJ landings inside the sink. This matches the SKU counterexample anatomy (the clean sink was a 2-cycle). Relation to SKUL: open. |
| **Testability** | Finitely refutable. The hypothesis has models: STCm is SAT on width 2/5 and H10 1/4. |
| **Anatomy** | A fix-free sink whose K-cycles all have length ≥ 3 or pass through height-2 landings. Walk3 (§323) needs H ≥ 10 or 11 for 3-edge walks, so room needs H11 (lpath 11 3 8 5 6, lpath 11 3 9 8 7). |
| **Mode** | Signature inversion: a property of every fix-free sink (a set), not a located defect. |
| **Limit** | Reduces general sinks to the base. It does not prove the base. |
| **Decisive step** | A K-sink with no fixed member is "too short to escape". Candidate measure: the landing index along the sink; noClosedCycle excludes closed cycles of lines. Unproved. |

**Calibrated mutant:** STCm, "every such S is a union of 2-cycles". It is refuted at width (cex/stcm_width_h8.json, S = {4, 5, 7} with 5 → 7 ⇄ 4).

**Bank replay:** 3 fix-free closed sets, 0 STC failures.

## Programme C: R1Fix, the Lean-adjacent half of the lead's open step

| Field | Content |
|---|---|
| **Candidate** (conjectural) | W0, NoFix dropped, regime R1 (J ≤ B). Some atom τ ≤ J, τ ∉ {c, d}, is μ-fixed and λ(τ) = λ(J). |
| **Payoff** (paper) | φ(λ(J)) = φ(λ(τ)) = τ ≤ J and λ(J) ∉ Z, so J = B is Cert1. That is BCert on R1. |
| **Placement** | R1Fix ⟹ BCert on R1. Lean already supplies τ (twoCycle_third_W0) and excludes back-edges (twoCycle_third_free_W0). |
| **Testability** | Finitely refutable. It is not yet a column; samples 2/2, bank 1/1. |
| **Decisive step** | λ(J) = λ(τ). Row J and row τ: τ ≤ J gives (F τ)^k ⊤ ≤ (F J)^k ⊤. Equality needs the §328 "LandEq with connectors". |
| **Suggested column** | `R1F`: SAT = a W0 R1 2-cycle in which no third atom τ ≤ J has fixed(τ) ∧ λ(τ) = λ(J). Calibrated mutant: drop λ(τ) = λ(J) and require λ(τ) = τ ⊔ c instead, or use the nearest refuted relative CornerLand (§328). |

## Probe scripts (in BR/probes/)

### Tester patch: ks_probe.py

ks_probe.py is a copy of experiments/amalgamation/ks_probe.py with new columns added. Each patch anchor was asserted to match exactly once. Every column is per lattice: SAT means some monotone F in the column's world.

| Column | World and flags | SAT means |
|---|---|---|
| `BC` | guards {w0, bc}; flags cyc2 noCG, which gives W0 ∖ NoFix without CG | some 2-cycle (c, d) has B not Cert1 |
| `BR1` | same world | a 2-cycle in regime R1 exists (vacuity and branch) |
| `BR2` | same world | a 2-cycle in regime R2 exists (vacuity and branch) |
| `STC` | guards {w0, stc}; flag noCG | some nonempty S of colours, forward-closed under K and with no μ-fixed member, contains no atom of a 2-cycle |
| `STCm` | same world | some such S has a member that is not on a 2-cycle (the mutant) |

Encoding details:

- **BC:**
  - Landing indices come from `first(c,j+1)` and `first(d,k+1)`.
  - The meet of the last high elements is fixed by down-set meet equalities `Mv`.
  - "Not Cert1" is clauses over the low candidate z = B.
- **STC and STCm:** use selector variables `stS`, forward-closed via `KK`.
- **Definitional replay:** `check()` re-evaluates each SAT model through the same column semantics.

### Briefer scripts

- **`replay_drop.py`**: replays dumps through `check()` with the drop flags. ks_probe's own replay passes no flags.
- **`mod.py`**: an independent definitional model API (desc, λ, Tb, CG, Cert1, μ-fixed, W0, Wb, 2-cycles, frontier).
- **`chk_lp.py`, `chk_stc.py`**: second-checker replays (mod.py) of every SAT dump, with monotonicity rechecked.
- **`bankreplay.py`**: bank replay of BC, TCJ2, R1Fix and STC/STCm over experiments/amalgamation/bank.
- **`mkcex.py`, `mkcex2.py`**: write cex/ after definitional rechecks.
- **`s281chk.py`**: the s281 staircase corners.
- **`r1tau.py`**: the R1 third atoms.
- **Samples only:** `anat.py`, `collect.py`, `census.py`, `bstat.py`, `b67.py`, `bgen.py`, `bgen2.py`, `sinkb.py`, `glob.py`.

### Report lines (exact runs; outputs in BR/runs/)

```
BC (lead) | planted 8 7 11 8 3 maxn 40 cyc2 noCG (exact, r1_bc_width.txt) | per lattice exists F; SAT = a W0∖NoFix 2-cycle with B not Cert1
  room: H 8, width 7-9, landing index <= 4 | anatomy needs R2 (H >= 10 on file)
  R1: models 2/5 | BC 0/5 | TCJ2 0/5 (coincides with BC on R1) -> silent
  R2: models 0/5 -> silent
BC (lead) | lpath 10 4 5 6 6 maxn 40 cyc2 noCG (exact, r3_bc_lpath10.txt) | same
  room: H 10, landing index 5 | anatomy: R2 reached (lattice #1)
  R1: models 0/4 -> silent
  R2: models 1/4 | BC 0/4 | TCJ2 (nearest refuted relative) 1/4 -> provisional (holds with power at H10)
BC (lead) | s281 lattice (file s281.json cyc2 noCG) | exact run hit the 590 s cap before the first lattice finished;
  stopped and returned to the budget. Stored s281 model replay (samples only): BC holds, TCJ2 fails, R2.
STC (B) | planted 8 7 11 8 3 maxn 40 noCG (exact, r4_stc_width.txt) | per lattice exists F; SAT = a fix-free forward-closed
  colour set with no 2-cycle atom | models: >= 2/5 (STCm witnesses) | STC 0/5 | STCm (minimal-change mutant) 2/5 -> provisional
STC (B) | lpath 10 4 5 6 6 maxn 40 noCG (exact, r5_stc_lpath10.txt) | same | models >= 1/4 | STC 0/4 | STCm 1/4 -> provisional
```

Every SAT dump was replayed twice, through ks_probe `check()` (replay_drop.py) and through mod.py (chk_lp.py, chk_stc.py). All of them agree. Exact runs used: 4, plus 1 capped and returned.

## Pushes owed

- **BC:**
  - H11 and H12. s281's lattice needs one exact BC column of about 900 s, run alone. Also run lpath 11 3 8 5 6 and lpath 11 3 9 8 7.
  - Width at H10.
  - Landing index ≥ 6.
  - Two 2-cycles in one model.
  - R1 with a calibrated mutant other than TCJ2.
- **STC:**
  - H11 (the corpora with 3-edge walks).
  - k 5 (planted 8 4 9 8 5).
  - A two-sink corpus (V2S was 0/5 at width).
  - Calibrate against SKU's bank cex (s326_sku_width_h8, s326_sku_lpath_h10) as nearest refuted relative.
- **R1Fix:** make it a column first.

## Already failed (do not repeat)

**New this run** (banked in BR/cex/, each JSON {sets, F, statement, coords}, rechecked definitionally; not minimized beyond the solver or stored model):

| Statement | Counterexample | Coordinates | Lesson |
|---|---|---|---|
| **TCJ2** (the join c ⊔ d is Cert1; W0 ∖ NoFix) | tcj2_lpath_h10.json | |L| 40, H 10, landing index 5, 5, cycle (3, 4); J = 25 of height 4 | B = 2 is Cert1 |
| **BCertW** (W ∧ NoFix with Tb + CG at colour rows: λ(B) ≤ B, or λ(B) a PJ w with λ(w) ≤ w, or B Cert1) | bcertw_w_nofix_h8.json, from stored model direct309/uc_JD_planted_8_4_7_10_4_p0.json | |L| 39, H 8, cycle (1, 3), B = 2 | B is a colour landing at a cycle atom. The W world is the wrong relaxation for B: 15 such samples |
| **BCertK** (B is Cert1 for every K-edge bad pair; W0 ∖ NoFix) | bcertk_w0.json, from bank s326_kflc_h6 | |L| 25, H 6 | — |
| **STCm** (mutant) | stcm_width_h8.json | |L| 32, H 8 | — |

**From the frontier:**

- KFL, KFLc, KFF, KFH, KUP, SKC, SKU.
- Per-corner CornerLand (§328): fails on 17 corners.
- TCX without CG.
- TCB without NoFix or Tb.
- Frontier length as a measure (§311).
- Located-at-⊥ and walk routes (§276–§295).
- No extremal self-colour choice (§321).
- The shared failure is predicting which row certifies. BCert names an object (the staircase infimum) whose certification is forced, not a row predicted among several. The worker should judge whether that difference is real.

## Hard constraints

- NoFix is needed outside the sink (s281). BCert is stated with NoFix dropped, so it is consistent with s281: there B is the outside fixed atom.
- CG is not assumed anywhere in BCert, STC or the Lean file. ZT, a(⊥) = ⊥ and ⊤ high are used.
- Tb is used only through tb_of_tight (crossAtom_jump's hTb, at colours below J).
- `[Finite α]` is needed for STC's closures in Lean.

## Formalization order

1. Payoff `base_of_bCert`. Every lemma it needs exists: twoCycle_B_Z, W0 landing, fixed_of_cert1.
2. Payoff `certAtom_of_stc_base`. Needs colourGain and closure of the full colour set.
3. R1Fix: land equality λ(J) = λ(τ) from twoCycle_third_free_W0 plus a connector-aware landEq.
4. R2: B is an atom, B ∉ {c, d}, then μ-fixed.
5. STC.

No sorry and no new axioms.

## Expected report

One verdict per programme:

- **BCert:** provisional on R2 at H10. Lean partial on R1 (conditional lemma once the payoff is formalized).
- **STC:** provisional.
- **R1Fix:** untested as a column.

Ladder updates: add BCert ⟹ Base, STC ∧ Base ⟹ CertAtom, R1Fix ⟹ BCert|R1, and the R1/R2 split of 2-cycles.

## Frontier corrections

1. **§2 TwoCycleFC line.** "TCJ refuted only at H12 (s281)" is stale. TCJ2 is refuted at H10 (lpath 10 4 5 6 6 #1, |L| 40, exact; cex/tcj2_lpath_h10.json). The H6 and width silence is structural: on R1, TCJ2 equals the B statement, and R2 2-cycles are absent there.
2. **§9 Vacuity map.** Add W0 2-cycles at H10: 1/4 (lpath #1), and the branch split R1 (width 2/5, H10 0/4) versus R2 (width 0/5, H10 1/4).
3. **§7 Sharpness, s281.** Add that B = u_6 ⊓ v_5 = 4 is the outside μ-fixed atom and lies below both Cert1 corners 11 and 13. The certificate sits at the staircase infimum, not only at the corners.
4. **§2 TCX payoff.** colourGain is needed only because TCX lives in W. A B-located certificate needs no CG (twoCycle_B_Z, fixed_of_cert1). Record BCert's world (W0 ∖ NoFix, no CG) beside TCX's.
5. **§6 Room vector (costs).** ks_probe BC costs up to 213 s per lattice at |L| 40, H 10. The s281 lattice (|L| 59) does not finish one BC column within 590 s.
6. **§3 Buckets.** Add TwoCycleJump.lean's theorems to Established once the worker checks the file into lean/Mordor:
   - twoCycle_B_Z, twoCycle_connector, crossAtom_jump, jumpPair_cross;
   - twoCycle_third_W0, twoCycle_R1_absurd, twoCycle_third_free_W0;
   - plsTrap_jump, selfStar_jump, jumpStar_W0.
