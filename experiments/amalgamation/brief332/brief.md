# Brief run 33 (briefer): one sink at a time instead of one 2-cycle at a time

## Repository and pin

/home/user/mordor at 42c3e67 (read-only, unchanged; `git status` clean). Research log docs/rounds/26-v3.7.md
§34.3z³²⁹–³³¹. All paths below are relative to this brief directory unless absolute:
`/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run56/brief/`.

## Mission

Stop fixing one 2-cycle and walking down its staircase. Argue about a whole fix-free sink at once: what all of its
landings look like, and what the meet of all of its last-high elements is.

Failure signature (recomputed). Every attempt since §329 fixes a single 2-cycle (c, d) and predicts which element
certifies it: B = U ⊓ V, c ⊔ d, λ(c ⊔ d), a corner u_n ⊓ v_K, or (this brief's own first lead) lpp(c ⊔ d). The new
refutation shows the cost. At H 12 the pair-join c ⊔ d lies in Z, does not exit, and is its own lpp, while the
certificate is a third atom B that is not below c ⊔ d. No element built from c ⊔ d sees it. STC, the half of the route
about whole sinks, has never had a proof idea.

## Frontier used (checked at source)

- **World W0** (frontier §1): a(⊥) = ⊥; R_2 tight, so (T) holds, i.e. ZT, Ta and Tb at every row of Z; h(⊤) ≥ 3; n1.
  - φ = F(⊥,·), Z = φ⁻¹(⊥).
  - λ(x) is the first element of height ≤ 2 on row x's descent from ⊤.
  - U_x is the last high element of that descent.
  - Colour: an atom of Z that is a φ-value.
  - K(c) is the set of colours below λ(c).
  - Closed set: S with K(S) ⊆ S. Sink: a K-closed strongly connected set, i.e. a minimal nonempty closed set.
  - μ-fixed atom q: λ(q) ∉ Z and φ(λ(q)) = q.
  - Cert1 row z: z ∈ Z, z ≠ ⊥, λ(z) ∉ Z, φ(λ(z)) ≤ z.
  - NoFix and ColourGain are NOT imposed in the route's world.
- **2-cycle**: atoms c ≠ d of Z with λ(c) = d = u_{n+1} and λ(d) = c = v_{n'+1}. U = u_n, V = v_{n'}, B = U ⊓ V,
  J = c ⊔ d.
  - Regimes: R1 = c ≤ U ∧ d ≤ V; mixed = exactly one of the two (⟺ B ∈ {c, d}); non-mixed R2 = neither.
- **Route** (§329–331): CertAtom ⟸ STC ∧ Base, and Base ⟸ BCert [P `fixed_of_twoCycle_bCert`, TwoCycleJump.lean].
  - BCert: every 2-cycle has B a Cert1 row.
  - STC: every nonempty fix-free closed colour set contains a 2-cycle.
  - Open: NoMixed, B μ-fixed on non-mixed R2, R1Fix's landing equality, STC.
- **Lean used** (all checked at 42c3e67):
  - `fixFree_closed_kbad`, `fixed_in_of_closedKHint` (SinkKHint.lean).
  - `land_not_le`, `exit_atom` (LateParent.lean).
  - `twoCycle_B_Z`, `twoCycle_connector`, `twoCycle_third_W0` (TwoCycleJump.lean).
  - `twoCycle_mixed_corner`, `twoCycle_B_cycleAtom` (TwoCycleMixed.lean).
  - `hinge`, `noClosedCycle`, `exists_pendant` (WalkHinge.lean).
  - `prefixed_above_atomLandings`, `exitLine_atomLanding` (PinWorld.lean).
  - `fixed_of_cert1`, `certAtom_of_cert1Row` (Cert1Fixed.lean).

## Ladder audit

Paper arguments are marked [paper]. Lean is in `TwoCycleLpp.lean` (this directory; imports Mordor.TwoCycleMixed).
It compiles against the leanw scratch copy at 42c3e67 with no sorry. Axioms: propext, Classical.choice, Quot.sound
(`lpp_eq` uses only propext and Quot.sound).

### A1. STC is two statements, and only one of them is about sinks

1. **A 2-cycle is itself a fix-free closed set** [P `atomLanding_closed_fixFree`]. If λ(c) = d is an atom of Z, then
   d is the only atom below λ(c), and φ(λ(c)) = ⊥ ≠ c. So K(c) ⊆ {d}, and c is not μ-fixed.
2. Hence **STC ⟺ STC_min: every fix-free sink IS a 2-cycle of atom landings** [paper, from 1 and finiteness].
   - ⟹: a fix-free sink contains a 2-cycle, which is closed, so by minimality the sink equals it.
   - ⟸: every nonempty closed set contains a sink, and a sink inside a fix-free set is fix-free.
3. **STC_min ⟺ AllAtomSink ∧ NoAtomCycle≥3** [paper]:
   - **AllAtomSink**: in every fix-free sink, every member lands at an atom.
   - **NoAtomCycle≥3**: there is no λ-cycle c_0 → c_1 → … → c_{k-1} → c_0 with k ≥ 3, where every c_i is an atom of Z
     and λ(c_i) = c_{i+1}.

   Proof of ⟸. Let S be a fix-free sink.
   - S is not a singleton. A singleton {c} with K(c) = ∅, or with c ≤ λ(c), would be closed and fix-free. Then
     `fixFree_closed_kbad` gives c, c' ∈ S with c' ≤ λ(c) and no colour below both λ(c) and λ(c'). With c' = c, the
     colour u = c is below both. Contradiction.
   - So every member has a K-successor inside S.
   - By AllAtomSink each λ(c) is an atom. It is a φ-value (connector argument: φ(U_c) ≤ F(c, U_c) = λ(c), and
     φ(U_c) ≠ ⊥ by ZT), so the successor is λ(c) itself.
   - So λ maps S to S and S is one λ-cycle. Length 1 is excluded by `land_not_le`. Length ≥ 3 is excluded by
     NoAtomCycle≥3. So S is a 2-cycle.

   Proof of ⟹. An atom cycle of length ≥ 3 consists of colours (connector argument). It is closed and fix-free by 1,
   and it is strongly connected, so it is a sink that is not a 2-cycle.
4. Consequence. STC's missing measure is not needed for the cycle part. NoAtomCycle≥3 lives entirely on rows that land
   at atoms, where the staircase is rigid:
   - φ(U_i) = c_{i+1};
   - every pairwise meet U_i ⊓ U_j lies in Z [P `lastHigh_meet_Z`, a generalisation of `twoCycle_B_Z` to any two rows
     landing at distinct atoms].

   The only part of STC that needs an argument about general landings is AllAtomSink.

### A2. One statement replaces STC ∧ BCert: SC_min

- **SC_min (SinkCert)**: for every fix-free sink S, M_S := ⋀_{c∈S} U_c is a Cert1 row.
- Placement [paper]: STC ∧ BCert ⟹ SC_min ⟹ BCert, and SC_min ⟹ CertAtom.
  - First implication: by A1.2 a fix-free sink is a 2-cycle, whose M_S is B.
  - Second: every 2-cycle is a fix-free sink, by A1.1.
  - Third: under NoFix every colour is in a fix-free closed set (the frontier's paper step for Route B), which
    contains a sink S. Then `fixed_of_cert1` at M_S gives a μ-fixed atom.
- SC_min ⟸ AllAtomSink ∧ CycleCert, where **CycleCert** says: for every atom λ-cycle C of Z (any length ≥ 2), M_C is a
  Cert1 row.
  - CycleCert = BCert ∧ CycleCert_{≥3}, and NoAtomCycle≥3 makes CycleCert_{≥3} vacuous.
  - M_C ∈ Z always holds: M_C ≤ U_0 ⊓ U_1 ∈ Z [P `lastHigh_meet_Z`].
- So the route needs **AllAtomSink** plus a cycle certificate. It does NOT need STC as such: NoAtomCycle≥3 can be
  traded for CycleCert_{≥3}.
- SC_min cannot be widened from sinks to closed sets. Full SC (all fix-free closed sets) is refuted by a stored model
  (`cex/b33_scfull_closed_h8.json`): S = {2, 4, 6} with sinks {5} (fixed) and the 2-cycle {2, 4}. M_S = 4 is a cycle
  atom with λ(4) = 2 ∈ Z, hence not Cert1. On the sink {2, 4}, SC_min holds.

### A3. Are STC and BCert independent?

- No implication either way was found.
- Both hold on every corpus, the target world, so search cannot separate them.
- The audit makes the question moot for the route: neither is needed in full. AllAtomSink ∧ CycleCert suffices (A2).

### A4. lpp facts (true, Lean) and their use

For lpp(J) := the least φ-prefixed element above J [P `lpp_eq`: lpp J = φ(lpp J) ⊔ J; `lpp_le_desc`: below every
descent element above J].

- **R1**: lpp(c ⊔ d) = B = c ⊔ d [P `lpp_twoCycle_R1`, ZT].
- **Mixed**: lpp(c ⊔ d) = c ⊔ d ∈ Z, B = c, B ∉ {T, φ(T)} [P `lpp_twoCycle_mixed`, ZT].
  - Hence LppB (B ∈ {T, φT}) ⟹ NoMixed.
  - LppB is refuted (below), so this does not prove NoMixed.
- **Any 2-cycle**: c, d ≰ φ(lpp(c ⊔ d)) [P `lpp_twoCycle_avoid`]. The meets of U, V with lpp(c ⊔ d) lie in Z
  [P `lpp_twoCycle_meet_Z`].
- **Conditional lemma** [P `certAtom_of_lppCert`]: if lpp(J) is a Cert1 row or φ(lpp J) is μ-fixed, then CertAtom.
  Its hypothesis is refuted.

### A5. Regime map correction (from the H 12 model)

- In W0, J = c ⊔ d ∈ Z (height 2) occurs in all three regimes:
  - R1 (J = B);
  - mixed (J = u_n ⊓ v_K, `twoCycle_mixed_corner`);
  - non-mixed R2 (new: "R2z").
- So "J ∈ Z" is not a regime marker.
- In the R2z model: λ(J) ∈ Z (J does not exit), and B is a third μ-fixed atom not below J.

## Reuse

- `TwoCycleLpp.lean` (this directory; 1 def and 14 theorems; proposed home `lean/Mordor/TwoCycleLpp.lean`):
  - lpp: `lpp`, `lpp_le`, `le_lpp`, `lpp_prefixed`, `lpp_eq`, `lpp_le_desc`.
  - 2-cycles: `lpp_twoCycle_avoid`, `atom_inf_eq_bot`, `lpp_twoCycle_meet_Z`, `lpp_twoCycle_low`, `lpp_twoCycle_R1`,
    `lpp_twoCycle_mixed`.
  - General: `lastHigh_meet_Z`, `certAtom_of_lppCert`, `atomLanding_closed_fixFree`.
- Repository lemmas:
  - SinkKHint.lean: `fixFree_closed_kbad` (gives successors in a sink).
  - WalkHinge.lean: `hinge`, `noClosedCycle`, `exists_pendant` (closed-line machinery; every landing is closed by
    `land_capture`).
  - LateParent.lean: `exit_atom` (an exiting landing has height 2 and φ of it is a colour).
  - TwoCycleJump.lean: `twoCycle_connector`.
  - Cert1Fixed.lean: `fixed_of_cert1`.

## Lead programme: AllAtomSink (provisional)

- **Candidate** (conjectural). World W0, NoFix and ColourGain not imposed. For every nonempty K-closed, strongly
  connected colour set S with no μ-fixed member, every c ∈ S has h(λ(c)) = 1.
- **Conditional payoff** (paper, A1.3 and A2):
  - AllAtomSink ∧ NoAtomCycle≥3 ⟺ STC.
  - AllAtomSink ∧ CycleCert ⟹ SC_min ⟹ CertAtom.
  - With AllAtomSink, every fix-free sink is an atom λ-cycle on which M_S ∈ Z [P `lastHigh_meet_Z`]. The route's
    remaining content is then a statement about rows that land at atoms only.
- **Placement**: STC ⟹ AllAtomSink (A1.3). AllAtomSink does not imply STC. It is strictly weaker than STC unless
  NoAtomCycle≥3 is proved.
- **Testability**: finitely refutable.
- **Hypothesis world**: W0 with a fix-free closed set. Models exist (STWv): width 2/5, H 10 1/4, H 11 2/8, k5 4/8.
  Not vacuous.
- **Counterexample anatomy**: a fix-free sink containing a row that lands at a height-2 element m.
  - m ∈ Z: the colours below m are in S.
  - m ∉ Z: `exit_atom` gives the colour φ(m), but φ(m) need not lie below m.
  - The nearest refuted relative (AAC, the same for closed sets that need not be strongly connected) has 3/3 sample
    models of one shape: a transient colour c lands at a height-2 m above exactly one colour e, and e lies on a
    2-cycle; m ∈ Z twice, m ∉ Z once (φ(m) the cycle colour).
  - A counterexample needs such a c to be reachable back from that 2-cycle. That takes at least 3 colours, one of them
    on a height-2 landing, i.e. the width and H 10 regime and up.
- **Mode**: signature inversion. The statement is about all landings of a sink, and no element is predicted.
- **Limit**:
  - It gives no certificate. CycleCert (or BCert ∧ NoAtomCycle≥3) is still needed.
  - It says nothing about NoMixed, which lives inside CycleCert.
- **Decisive open step, named: NoLineSink + AtomDown.**
  - Every landing in a sink is an atom or a line (height 2). λ(c) ≠ ⊥ by the connector argument.
  - **AtomDown**: in a fix-free closed set, if λ(c) is an atom then λ(λ(c)) is an atom.
    - Samples only: 176/176 K-edges from atom landers in 75 stored models go to atom landers. Edges 2→1: 5;
      2→2: 1; 1→2: never.
    - With strong connectivity, AtomDown makes a sink either all-atom or all-line.
  - **NoLineSink**: no fix-free sink all of whose landings are lines.
  - This is exactly the setting of `noClosedCycle`: atoms of S, each with its own closed low element L c = λ(c),
    successors e ≤ L c and predecessors c ≤ L p inside S.
    - What is missing is `noClosedCycle`'s `hself` (c ≤ L c), and the case L e = L c.
    - The proof to imitate: T := lpp(⋁_{c∈S} λ(c)). `hinge` at every colour of S lying on two distinct landings of S
      puts it below φ(T). Closedness of landings then collapses T onto one landing.
  - The question to settle first: which hypothesis replaces `hself` (fix-freeness through `fixFree_closed_kbad`, or Tb
    at the line rows)? Probe the hypothesis map of AAS (noTb, and Tb only at colours) before proving.
- **Pushes owed**:
  - H 12 (s281's lattice, exact AAS; not run, only sample replay: AAS false on the H 12 model);
  - k-power (k5 is silent: AAC 0/8);
  - width beyond 10;
  - a second encoding;
  - the hypothesis map.

## Other programmes

### P2. NoAtomCycle≥3 (provisional)

- **Candidate**: W0. There is no set C of ≥ 3 atoms of Z with λ(C) = C, each landing at an atom, and no 2-cycle
  inside. Equivalently, no atom λ-cycle of length ≥ 3.
- **Payoff**: with the lead it gives STC (A1.3). It also makes CycleCert_{≥3} vacuous.
- **Placement**: STC ⟹ NoAtomCycle≥3.
- **Testability**: finitely refutable. World W0. Models of the mutant exist.
- **Anatomy**: three atoms of Z, each landing at the next.
  - Every pairwise meet of the last highs is in Z [P `lastHigh_meet_Z`].
  - φ(U_i) = c_{i+1} (connector argument).
- **Mode**: ladder audit.
- **Limit**: a k-cycle is the 2-cycle problem with more staircases. This programme is closest to the old signature, so
  keep it to the rigid atom-landing data.
- **Decisive open step**: an argument that distinguishes k = 2 from k ≥ 3. Candidate tool: the rows c_i ⊔ c_{i+1} and
  Tb there (§330 shows BCert needs Tb at c ⊔ d; whether NoAtomCycle≥3 needs it is untested). Not yet a proof idea.

### P3. SC_min as the single statement (normal form, untested beyond BCert)

- **Candidate**: for every fix-free sink S, ⋀_{c∈S} U_c is a Cert1 row (W0, NoFix and CG not imposed).
- **Payoff and placement**: A2. STC ∧ BCert ⟹ SC_min ⟹ CertAtom, and SC_min ⟸ AllAtomSink ∧ CycleCert.
- **Testability**: on every corpus where STC holds, SC_min = BCert. So it has exactly BCert's evidence (frontier §330)
  and no more.
- **Mode**: ladder audit.
- **Limit**: as a single statement it is no easier than BCert on 2-cycles. Its value is that it removes STC from the
  route and states the target sink-wide.
- **Decisive open step**: AllAtomSink (the lead) plus CycleCert. The closed-set strengthening is refuted.

## Probe scripts (encodings in words)

`probes/make_b33.py` builds `probes/b33_probe.py` from experiments/amalgamation/ks_probe.py @ 42c3e67. The source md5
was a2b31c83…; every anchor is asserted to match exactly once. Guards were added for lpz, lpp, lpb, jz, nac, aah, scc,
lfx, lfj. The world (guard w0) is the worker's §329 W0 encoding: every Z row lands, Tb at every Z row, NoFix not
imposed. Every run used `noCG noUnb noPJ` (the tester's standing extras dropped). SAT means the statement FAILS. Each
SAT model is asserted equal to the definitional `check()` before it is dumped.

| column | SAT means |
|---|---|
| LFX (lead v1, LppFix) | fix-free closed S (guards stw, stf, as STW) such that every μ-fixed atom q is avoided by some φ-prefixed t ≥ J_S = ⋁S, i.e. no fixed atom ≤ lpp(J_S) |
| LFJ (mutant) | the same with J_S in place of lpp(J_S) |
| LPC (LppCert) | some 2-cycle with T = lpp(c ⊔ d) neither (in Z and Cert1) nor φ(T) μ-fixed |
| LPZ, LPP (mutants) | the first alternative alone fails; the second alternative alone fails |
| LPB | some 2-cycle with B ∉ {T, φ(T)} |
| JZ | some 2-cycle with c ⊔ d ∈ Z and c ⊔ d ≰ B |
| NAC | some nonempty set of atoms of Z, each landing at an atom of the set, with no 2-cycle inside (mutant: BWv, some 2-cycle) |
| AAS | some fix-free closed, strongly connected S (reachability variables) with a member landing at height 2 |
| AAC (mutant) | AAS without strong connectivity |

Definitional, samples-only scripts. `probes/mdl.py` is an independent model API (lattice from separator_stages.Lat; W0
check through (T)).
- Anatomy of stored models: anat.py, sink_anat.py, r2_anat.py, r2_lpp.py, lfj_samples.py, lpc_closed.py,
  mixed_look.py, pool_replay.py.
- Search for an SC-full counterexample: scfull_cex.py.
- Corpus widths, as maximum antichain by Dilworth matching: widths.py.
- K-edge landing heights: kmono_samples.py.
- Re-verifying both banked models and writing cex/: write_cex.py.

### Report lines

World W0, NoFix and CG not imposed, noUnb noPJ. "hyp" = hypothesis models: BWv for 2-cycle columns, STWv for
closed-set columns. Coordinates are |L|, H, width (max antichain).

```
LFX (LppFix)    | width planted 8 7 11 8 3 maxn 40 (exact; 5 lat, |L| 28-36, H8, w 8-10) | ∃F, SAT = fails | hyp 2/5 | 0/5 | LFJ 0/5 -> silent
                | H11 lpath 11 3 9 8 7 (exact; 8 lat, |L| 33-45, w 9-12)                | hyp 2/8 | 0/8 | LFJ 1/8 -> holds with power
                | k5 planted 8 4 9 8 5 (exact; 8 lat, |L| 19-29, w 5-9)                 | hyp 4/8 | 0/8 | LFJ 0/8 -> silent
                | H10 lpath 10 4 5 6 6 maxn 40 (exact; 4 lat, |L| 32-40, w 8-12)        | hyp 1/4 | 0/4 | LFJ 0/4 -> silent
                | H12 s281's lattice (|L| 59, w 11): exact LFX search gave no result within the cap; the LPC model
                  of the same run, replayed definitionally, fails LFX -> REFUTED
LPC (LppCert)   | width | hyp 2/5 | 0/5 | LPP 2/5 (R1), LPZ 0/5 -> holds with power (R1)
                | H11   | hyp 2/8 | 0/8 | LPZ 2/8 (R2) -> holds with power (R2)
                | k5    | hyp 4/8 | 0/8 | LPP 4/8 -> holds with power (R1)
                | H10   | hyp 1/4 | 0/4 | LPZ 1/4 -> holds with power
                | H12 s281's lattice (exact) | 1/1 SAT (LPZ 1/1) -> REFUTED
LPB (LppB)      | width 0/5, H11 0/8, k5 0/8, H10 0/4 (mutants as LPC) | H12 exact 1/1 SAT -> REFUTED
JZ (JZR1)       | width 0/5, H11 0/8, k5 0/8, H10 0/4 | H12: the LPC model fails it (definitional replay) -> REFUTED
AAS (AllAtomSink)| width | hyp 2/5 | 0/5 | AAC 1/5 -> provisional (holds with power)
                | H11   | hyp 2/8 | 0/8 | AAC 1/8 -> provisional
                | k5    | hyp 4/8 | 0/8 | AAC 0/8 -> silent
                | H10   | hyp 1/4 | 0/4 | AAC 1/4 -> provisional
                | H12   | not searched; H12 model replay: holds (samples only)
NAC (NoAtomCycle≥3) | width 0/5 (BWv 2/5), H11 0/8 (2-cycle models 2/8), k5 0/8 (BWv 4/8), H10 0/4 (BWv 1/4)
                -> provisional; H12 replay holds (samples only)
SC-full         | stored models (samples only) | 1 counterexample -> REFUTED (cex/b33_scfull_closed_h8.json)
```

Budget:
- Five exact runs: r1 width, r2 H11 (parts p0–p3 plus #4 split into column groups A/B), r3 k5, r4 H10 (p0, p1A, p1B),
  r5 s281's lattice (part A: LFX/LFJ/STWv gave no result within the cap; part B: LPC/LPZ/LPB).
- Run 5 was reserved for the lead (LppFix), and it refuted it.
- One extra smoke invocation validated the encoding on the single bank lattice s329_stcm_width_h8 (BWv/LPP/STWv SAT;
  it is not evidence).
- Run outputs are in `runs/r1`–`runs/r5`, `runs/smoke`.

## Already failed (do not repeat)

- **LppCert / LppFix / LppB / JZR1** (this brief's first lead and its siblings): refuted at H 12 on s281's lattice by
  `cex/b33_lppcert_s281lat_h12.json` (|L| 59, H 12, width 11).
  - 2-cycle (1, 2), regime non-mixed R2 (c ≰ U = 23, d ≰ V = 19).
  - J = 6 ∈ Z of height 2, λ(J) = 11 ∈ Z, lpp(J) = J.
  - B = 4, a third μ-fixed atom (λ(4) = 13 ∉ Z, φ(13) = 4) not below J.
  - BCert, STC, NAC and AAS all hold on this model.
  - Reason: any certificate built above J misses B.
- **SC-full** (Cert1 meet for every fix-free closed set, not just sinks): refuted, `cex/b33_scfull_closed_h8.json`.
- From the frontier: BCertW, BCertK, STCm, TCJ2 (§329); local-Tb forms of BCert (§330, s330_*); R1Fix is a
  restatement (§330).

## Hard constraints

- BCert uses Tb at B, λ(B) and c ⊔ d (§330). Any proof of CycleCert must use Tb at a pair-join.
- NoFix has no model in W0, so the route lives in W0 without NoFix, where fix-free sinks exist.
- Sink, not closed set: SC-full is false.
- `[Finite α]` is needed for any Lean statement about sinks.

## Formalization order

1. Move `TwoCycleLpp.lean` into lean/Mordor and add it to the build. Keep `lastHigh_meet_Z`,
   `atomLanding_closed_fixFree`, `lpp_twoCycle_R1` and `lpp_twoCycle_mixed`. The lpp-certificate lemmas can stay as
   conditional lemmas with refuted hypotheses.
2. **STC_split** ([Finite α]): STC ⟺ AllAtomSink ∧ NoAtomCycle≥3. Inputs: `fixFree_closed_kbad` (no fix-free singleton
   sink), `atomLanding_closed_fixFree`, `land_not_le`, the connector argument.
3. **sinkCert_certAtom**: SC_min ⟹ CertAtom (needs the frontier's "NoFix ⟹ the colours form a fix-free closed set";
   check whether ColourGain enters). Then M_C ∈ Z for atom cycles, from `lastHigh_meet_Z`.
4. The lead's hypothesis map (exact), then NoLineSink and AtomDown as separate columns, then a proof attempt of
   NoLineSink modelled on `noClosedCycle`.

No sorry, no new axioms.

## Expected report

One verdict per programme:
- **AllAtomSink**: provisional → pushed or refuted. Report AtomDown and NoLineSink separately.
- **NoAtomCycle≥3**: provisional → pushed or refuted.
- **SC_min**: normal form (ladder rung), once steps 2–3 are in Lean.
- **LppCert family**: refuted (banked). Its Lean lemmas count as true facts.

Ladder updates:
- STC ⟺ AllAtomSink ∧ NoAtomCycle≥3.
- STC ∧ BCert ⟹ SC_min ⟹ CertAtom.
- SC_min ⟸ AllAtomSink ∧ CycleCert.

## Frontier corrections

1. **R2 has a J ∈ Z sub-regime (R2z)**. The non-mixed R2 instance at H 12 on s281's lattice has c ⊔ d ∈ Z of height 2,
   non-exiting, with B a third μ-fixed atom not below c ⊔ d. "J ∈ Z" occurs in R1, mixed and R2, so it is not a regime
   marker. Add it to §331's regime list and to the bank.
2. **STC is two rungs**: STC ⟺ AllAtomSink ∧ NoAtomCycle≥3 [paper A1.3; Lean `atomLanding_closed_fixFree` for the
   closedness of atom cycles]. "No measure named" applies only to AllAtomSink.
3. **SC_min is a missing rung**: STC ∧ BCert ⟹ SC_min ⟹ CertAtom, and SC_min ⟸ AllAtomSink ∧ CycleCert. The route
   does not need STC in full. The closed-set form SC-full is refuted (bank it).
4. **Vacuity map counts depend on the standing extras**. With `noUnb noPJ`, k5 (planted 8 4 9 8 5) has 2-cycle models
   on 4/8 lattices (BWv), against §330's 1/8 with the extras kept. So BCert's k5 entry "0/8" covers one 2-cycle
   lattice, not four. Push BW at k5 with noUnb noPJ.
5. **`twoCycle_B_Z` generalises**: any two rows landing at distinct atoms have their last-high meet in Z
   [P `lastHigh_meet_Z`]. Record it with `twoCycle_B_Z`.
6. **R1 detail**: on R1, lpp(c ⊔ d) = B = c ⊔ d [P `lpp_twoCycle_R1`]. On mixed, lpp(c ⊔ d) = c ⊔ d ≠ B
   [P `lpp_twoCycle_mixed`].
7. **Corpus coordinates** (maximum antichain): width corpus 8–10, H10 8–12, H11 9–12, k5 5–9, s281's lattice 11. The
   frontier quotes no widths for these corpora; add them to the room vector.
