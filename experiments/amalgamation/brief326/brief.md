# Brief run 31 (frontier-only): KHint is a per-sink statement; the defect sits one landing step out of the sink's frontier

## Repository and pin
/home/user/mordor at dd30027 (HEAD, read-only). Research log docs/rounds/26-v3.7.md §34.3z³²²–³²⁵, just before
"## 34.4 The dialgebra and duality theorems". Lean: lean/Mordor/{WalkHinge,SelfWalk,SelfExist,SelfStar,LocalCG,LocalSink,
PinWorld,NoTriangle,PLSTrap,FrontierWalk}.lean. Brief directory (everything below is relative to it):
`/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run50/brief/`.

## Mission
Stop locating the defect per pair, per edge or per edge-family of the colour digraph K. Work in one **sink of K** at a
time. Inside a sink a K-edge bad pair now exists by a theorem. Follow the rows of that pair's **frontier corners one landing
step out**: that is where NoFix and D_p act, and in W0 it lies outside the sink.

## Frontier (results used; open target; definitions)
- Definitions as in the frontier file §1. L has finite height and F is monotone in both arguments. φ = F(⊥,·) and
  Z = φ⁻¹(⊥). λ(x) is the first element of height ≤ 2 on row x's descent ⊤, F(x,⊤), ….
- A **colour** is an atom of Z that is a φ-value. K(c) is the set of colours ≤ λ(c), and c → c′ is a K-edge iff c′ ∈ K(c).
- A **bad pair** is a pair of colours with K(c) ∩ K(c′) = ∅. A **K-edge bad pair** is a bad pair joined by a K-edge in
  either direction.
- A set S of colours is **forward-closed** if c ∈ S and e ∈ K(c) imply e ∈ S. A **sink** is a minimal nonempty
  forward-closed set.
- μ-fixed atom q: λ(q) ∉ Z and φ(λ(q)) = q. NoFix means there is none. **Cert1 row**: z ∈ Z, λ(z) ∉ Z and φ(λ(z)) ≤ z.
- **Frontier of (c, c′)**: the staircase u_j ⊓ v_k of the two descents. Its PJ corners are λ(c), λ(c′), and the low
  meets u_j ⊓ v_k with j, k ≥ 1, u_j and v_k high, and both index parents high (as in uhb_probe UHB). A **link** is
  φ(Y) for a high corner Y whose two index successors are low (`frontier_link`).
- Worlds:
  - **W0**: a(⊥) = ⊥, R₂ tight, h(⊤) ≥ 3. Every row of Z lands with Tb.
  - **W⁺** (§309): every Z row lands; Tb and ColourGain hold at every non-PJ row of Z.
  - **NoStar**: no star configuration (uhb_probe `star`).
- **Used, proved in Lean**: `certAtom_of_kHint`, `selfStarLand_exists`, `star_W0`, `localColourGain`,
  `fixFree_closed_bad`, `land_capture`, `land_not_le`, `exit_atom`, `exitLine_atomLanding`, `prefixed_above_atomLandings`,
  `frontier_link`, `hinge`, `exists_pendant`, `noClosedCycle`.
- **Open target**: KHint in W0 ∧ NoFix, i.e. no K-edge bad pair. Its relaxed form is KClose (W⁺ ∧ NoFix ∧ NoStar: D_p at
  the joins of all K-edge bad pairs excludes K-edge bad pairs; two encodings).

## Ladder audit (new Lean in `SinkKHint.lean`, compiled against leanw = dd30027; standard axioms only, no sorry; log `SinkKHint.compile.log`)
1. **`certAtom_of_kHint` uses KHint only inside a forward-closed set.** In its proof, NoFix enters at three points:
   ColourGain (through `colourGain`), the exit colours, and the walk. Each is local to a K-closed set:
   - `localColourGain` puts any failure of ColourGain at a μ-fixed colour below λ(x).
   - The exit colour lies below λ(x).
   - Walk targets and star witnesses τ ≤ λ(c) are colours below a landing.

   Instantiating `selfStarLand_exists` with `Col := S` gives the following theorems:
   - **`fixed_in_of_closedKHint`** [P]: W0 with S nonempty and forward-closed, and every K-edge pair inside S sharing a
     colour, implies that some member of S is μ-fixed.
   - **`certAtom_of_closedKHint`** [P]: **CertAtom ⟸ ClosedKHint**. ClosedKHint asks this of ONE forward-closed S. It is
     strictly weaker than KHint (S = all colours) and than ClosedHint (`certAtom_of_closedHint`).
   - **`fixFree_closed_kbad`** [P] (LocalKHint): in W0, every nonempty forward-closed set without a μ-fixed member
     contains a **K-edge** bad pair with both members in S. This sharpens `fixFree_closed_bad`.
2. **Consequences.**
   - In W0 ∧ NoFix, every sink of K contains a K-edge bad pair. The "forward propagation" asked for is a theorem in this
     form: the K-closure of any colour contains a K-edge bad pair.
   - The target is equivalent to excluding K-edge bad pairs from **one** sink of our choice (`certAtom_of_closedKHint`).
   - With `fixFree_closed_kbad`, FixReach restricted to K-edge bad pairs is equivalent to FixReach and to SinkFix (paper,
     two lines): a K-edge bad pair inside a fixed-free sink contradicts KFixReach, and conversely every closure contains a
     sink.
3. **The 2-cycle base is not local, in W0 itself.** Bank `s318_reachfix_w0_s281` (= s281; |L| 59, H 12, width 11, k 2) is a
   W0 model in which:
   - λ(2) = 5 and λ(5) = 2 (atom landings). {2, 5} is a **fixed-free sink**, and (2, 5) is a K-edge bad pair.
   - The only μ-fixed atom is colour 4, outside the sink.
   - The frontier of (2, 5) is 5 – 13 – 11 – 2, with links 5, **4**, 2. The corners 11 = 2∨4 and 13 = 4∨5 are PJ rows that
     satisfy D_p. Both exit at 14 with exit colour 4 ≤ 11, 13: they are **Cert1 rows**.
   - Hence:
     - (a) No argument local to a sink, or to the K-closure of the pair, can exclude the 2-cycle. NoFix must be used at
       rows outside the sink. In s281 these are the frontier corner rows, one landing step out.
     - (b) §311's "2-cycle closes per pair without NoFix" is refuted when Tb/ColourGain are imposed only at the two
       2-cycle colours (`probes/cyc2check.py`; `cex/b31_cyc2local_s281.json`). See Frontier corrections, item 1.
4. **Staircase corners are closed and prefixed**:
   - [P] `desc_meet_closed`, `desc_meet_prefixed`. Every frontier is therefore a path of closed, prefixed low elements
     linked by nonzero φ-values. `hinge`, `exists_pendant` and `noClosedCycle` apply to its corners, and so does every
     lemma that needs "prefixed low": `phi_low_colour`, `exitLine_atomLanding` and `prefixed_above_atomLandings`.
   - [P] `staircase_exit_atom`: a corner above an atom landing d that leaves Z exits with exit colour d.
   - [P] `staircase_above_twoCycle`: a corner above both atoms of a 2-cycle lies in Z.
5. **Rungs that are the target in other words.** SinkKHint for a fixed sink is the target restricted to that sink. It is
   useful only as the place where the proof lives, not as a rung.

## Reuse
- WalkHinge.lean: `selfStarLand_exists`, `certAtom_of_kHint`, `hinge`, `exists_pendant`, `noClosedCycle`.
- SelfStar.lean: `star_W0`, `selfStar_land`.
- LocalCG.lean: `localColourGain`. LocalSink.lean: `fixFree_closed_bad`, `closedHint_fixed_in`.
- PinWorld.lean: `meetLink`, `exitLine_atomLanding`, `prefixed_above_atomLandings`, `twoCycle_join_desc`,
  `twoCycle_join_late`, `desc_mono_row`.
- FrontierWalk.lean: `frontier_link`, `frontier_link_le`, `frontier_link_Z`. ThinColour.lean: `land_capture`,
  `join_of_two_atoms`, `phi_low_colour`.
- New (this brief): `SinkKHint.lean`.

## Lead programme: SKUL (SinkKUHB + one landing step)
- **Candidate (conjectural).** Work in W⁺ ∧ NoFix ∧ NoStar with ColourGain at the colour rows. For every nonempty
  forward-closed colour set S (equivalently, every sink of K), there are a K-edge bad pair {c, c′} ⊆ S and a PJ z on the
  frontier of (c, c′) such that one of the following holds:
  - λ(z) ≤ z; or
  - λ(z) is a PJ w with λ(w) ≤ w.
- **Conditional payoff (proof).**
  1. Assume W0 ∧ NoFix. The colour rows have ColourGain (`colourGain`). Every Z row lands with Tb, so W⁺ holds.
  2. No star configuration exists (`star_W0`: the uhb star is exactly its hypothesis). So the model lies in SKUL's world.
  3. Colours exist, by ColourGain at row ⊥. Take S = any sink: by `fixFree_closed_kbad` it contains a K-edge bad pair.
     SKUL then gives a PJ w ∈ Z with λ(w) ≤ w, which contradicts `land_not_le`.
  4. Hence W0 ∧ NoFix is empty: **CertAtom**. The same holds with S = all colours. The per-sink form is where the proof
     should be built.
- **Placement.**
  - SKU (frontier PJs only) ⟹ SKUL ⟹ "KUHB+L" (S = all colours) ⟹ CertAtom (paper, above).
  - Sink join form SKC (D_p at joins of K-edge bad pairs inside S) is **refuted**. Global KClose (joins anywhere) holds
    (§324). SKUL and KClose are incomparable.
  - SKUL ⟸ UHB? No: UHB is about all bad pairs and is global.
- **Testability**: finitely refutable. **Hypothesis world**: W⁺ ∧ NoFix ∧ NoStar; models V0P 20/30 H6, 8/10 H8 k4,
  5/5 width.
- **Counterexample anatomy.** A closed S whose K-edge bad pairs have frontier PJs and frontier landings that are all
  D_p-clean, while the violator lies elsewhere. There are two shapes:
  - **(i)** A transient violator two or more landing steps from the sink's frontier. SKU's counterexample has it one step
    out.
  - **(ii)** A second sink.

  Room dimensions:
  - k (colours below one PJ; the SKU counterexample needs k = 3 at 17 = 4∨7);
  - width;
  - the number of sinks (V2S: **no** model with two disjoint closed sets on the width corpus, 0/5, so shape (ii) has not
    been reached);
  - the constant "one landing step" (push to two steps owed);
  - H (lpath, H 10–12).
- **Mode**: signature inversion (sink, not pair or edge-family; follow rows out of the sink) plus set-aside reversal.
  SinkClose was refuted in §312 at width. Its violators were at λ of a bad-pair-free sink (SU) or at a PLS self-colour
  landing off every sink. Both are star configurations, excluded here by NoStar. By `fixFree_closed_kbad`, W0 ∧ NoFix
  has no bad-pair-free sink at all.
- **Limit.** It still locates the defect in a family (one sink's frontier plus one landing step). The constant 1 may need
  to grow. Shape (ii) is untested.
- **Decisive open step, named: TwoCycleCorner** (the base of SKUL in W0 form).
  - Statement: in W0, if colours c ≠ d have λ(c) = d and λ(d) = c, then some interior frontier corner z of (c, d) is a
    Cert1 row, so its exit colour is μ-fixed (`exitFixed_of_dom`).
  - Why it is the base: on the samples, 17/20 sinks of the H6 V0P models are such 2-cycles. In s281 the Cert1 corners
    are 11 and 13. In the SKU counterexample the sink's corner 17 lands at the violator.
  - Tools: `desc_meet_prefixed`, `staircase_exit_atom` (an exiting corner above d exits with colour d),
    `staircase_above_twoCycle`, `twoCycle_join_late`, `meetLink`, `land_capture`.
  - The general sink after the base has **no named measure**. Frontier length was among the measures refuted in §311;
    do not reuse it.

## Other programmes
**B. TwoCycleFC (W0, NoFix dropped).**
- Candidate: every 2-cycle of atom landings has an interior frontier corner that is a Cert1 row.
- Payoff: no 2-cycle sink in W0 ∧ NoFix, which is the base of the lead.
- Calibrated mutant TCJ ("the join c∨d is a Cert1 row") is refuted by s281 (join of height 4).
- Status: **samples only**. The bank holds one W0 2-cycle (s281, H 12), which passes. The tester columns V2C/TCF/TCJ
  are written and bank-replayed, but **no exact run** was made (budget). The hypothesis may be **vacuous** below H ≈ 12:
  none of the 64 distinct stored W0 models with a μ-fixed atom other than s281 contains a 2-cycle. First run: V2C on
  H6, H8 k4 and width. If V2C has no model there, the statement is `needs direct proof`, with relaxation W0 minus Tb at
  the corner rows.

**C. ClosedKHint normal form (Lean, done).**
- `certAtom_of_closedKHint`, `fixFree_closed_kbad`. Verdict expected: `normal form` (strictly weaker sufficient
  condition), install as is.
- Next micro-step: a W⁺ version (`Col := S` in `selfStarLand_exists` + `selfStar_land` with D_p at the star landing
  only). It states "in W⁺ ∧ NoFix ∧ NoStar every sink contains a K-edge bad pair", the per-sink KEdge. The ingredients
  are all proved; only the assembly is owed.

**Refuted in this brief (do not repeat):**
- KFL / KFLc / KFF: per-pair location of the μ-fixed atom on a K-edge bad pair's frontier (links, or below a corner).
- KUP: per-pair frontier closure for K-edge pairs.
- SKC: sink join form.
- SKU: sink frontier without the landing step.

## Probe scripts (`probes/`)
- `kfl_probe.py` is generated by `make_kfl_probe.py` from a copy of uhb_probe.py (dd30027). Every anchor is asserted to
  match once. Run it from `runs/` with `PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation`
  and the flags `noNF noCG`: worlds are switched on per column, and the default NoFix/ColourGain are off. `ONLY=lo-hi`
  splits a corpus.
  - Encoding: the uhb one-hot F and iterates, plus gated worlds w0, cg, nf, wp, nst.
  - fx[q] is forced true for every μ-fixed q.
  - Per pair: nl (no fixed link), dpf (D_p at frontier PJs), dpl (dpf plus D_p at λ(z) when it is a PJ).
  - The set variables s(c) (forward-closed, nonempty) and t(c) (a second disjoint closed set) are as documented in the
    docstring.
  - Every SAT model is replayed by `check31.py`, plain Python over the full table, written from the statements.
  - `kfl_probe_r1.py` is the version used for run 1.
- Definitional analysers (no SAT; samples only): `kan.py` (colours, λ, K, bad pairs, stars, NoFix), `frfix.py` (FF/FC/FL),
  `cyc2check.py` (§311 localized 2-cycle), `sinkfix.py` (fixed-free closed sets), `bridge.py`, `cyc2fc.py`,
  `replay31.py`, `mkcex.py`.

## Report lines (5 exact runs; outputs in `runs/r*.txt`)
```
KFL  | planted 6 5 3 30 3 (exact; H6 |L|15-25 k3) | ∃F, SAT = KFL fails | W0−NoFix: V0K 20/30 | 3/30 | FLA 3/30, KFH 3/30 -> refuted (cex/b31_kfl_h6, |L|22)
KFLc | same run | SAT = fails with ColourGain | 20/30 | 2/30 | -> refuted (cex/b31_kflc_h6, |L|25; also refutes KFF)
KUP  | same run | SAT = per-pair K-frontier closure fails | W+∧NF∧NoStar: V0P 20/30 | 11/30 | UP 11/30 -> refuted (cex/b31_kup_h6, |L|17)
SKC  | planted 6 5 3 30 3 (exact, run 2) | SAT = sink join form fails | 20/30 | 4/30 -> refuted (cex/b31_skc_h6, |L|18); H8k4 4/10; width 1/5
SKU  | planted 6 5 3 30 3 (exact, run 2) | SAT = SKU fails | 20/30 | 0/30 | SKC 4/30, KP 20/30 -> holds with power
SKU  | planted 8 4 7 10 4 (exact, run 3; H8 k4 |L|18-39) | 8/10 | 0/10 | SKC 4/10, KP 8/10 -> holds with power
SKU  | planted 8 7 11 8 3 maxn 40 (exact, run 4; width 7-9, |L|28-36) | 5/5 | 1/5 | -> REFUTED (cex/b31_sku_width_h8, |L|32, H8, width 8, k3)
SKUL | planted 8 7 11 8 3 maxn 40 (exact, run 5) | SAT = SKUL fails | 5/5 | 0/5 | SKU 1/5 (run 4), SKC 1/5, KP 5/5 -> holds with power (lead)
SKUL | H6 and H8 k4: SKUL failure ⊆ SKU failure, so 0/30 and 0/10 follow from runs 2-3; mutant SKC 4/30, 4/10 -> holds with power
KJ (KClose, reference) | runs 2-3 one-hot | 0/30, 0/10 (agrees with §324)
V2S (room: two disjoint closed sets) | width run 4 | 0/5 -> shape (ii) of the anatomy NOT reached
```
Pushes owed for SKUL: lpath 10 4 5 6 6 maxn 40 (H 10); planted 8 4 9 8 5 (k 5); a corpus with two sinks (V2S > 0);
"one landing step" → two (to see whether the constant has room); a second, independent encoding (down-set, ks_probe
style).

## Already failed (frontier list, plus this brief)
- Every located family of §308–§325: per-pair UHB, SinkClose/SinkAll (width), KP, KJs/KJn, K123/KX, DD halves,
  StarClose variants, FixHint (bank s318_fixhint_k4), pure-W0 ReachFix (s281), W0 + CG ⟹ hint (s318_w0cg_hint_h6).
- This brief: KFL/KFLc/KFF, FLA, KFH, KUP, SKC, SKU (cex/), and the §311 localized 2-cycle closure (s281).

## Hard constraints
- **Sharpness**:
  - NoFix is needed: W0 without NoFix has K-edge bad pairs (s318_w0cg_hint_h6, H6).
  - It is needed **outside the sink**: s281's fixed-free 2-cycle sink.
  - ZT is needed in `noClosedCycle` (s324_cpoly_noZT).
- **Design rules**:
  - hint uses NoFix beyond ColourGain (§318).
  - Proofs use D_p at PJ rows chosen globally (§308).
  - New, from s281 and the SKU counterexample: **the defect of a sink sits at rows of its frontier corners, one landing
    step out**. In W0 without NoFix it is a Cert1 corner; in W⁺ it is a corner whose landing self-lands.

## Formalization order
1. Install `SinkKHint.lean` as is. It imports Mordor.WalkHinge and Mordor.LocalCG, has no sorry, and uses standard
   axioms. Add `certAtom_of_closedKHint` to the ladder.
2. Assemble the W⁺ per-sink KEdge (`Col := S` in `selfStarLand_exists`).
3. Prove TwoCycleCorner in W0, smallest case first: the frontier d – z – c with a single interior corner z = c∨d of
   height 2. `staircase_above_twoCycle` gives z ∈ Z; then use `twoCycle_join_late` plus `meetLink` at row z's leave step.
4. Prove TwoCycleCorner with two interior corners (the s281 shape).

## Expected report
One verdict per programme:
- A (SKUL): `provisional` → `new conjecture` once pushed.
- B (TwoCycleFC): vacuity first.
- C: `normal form` [P].

Re-run the SKU/SKUL probes in an independent encoding before formalizing.

## Frontier corrections
1. **§311 "2-cycles close per pair … and without NoFix 0/15" (new conjecture, one encoding)**: it is refuted by bank
   s318_reachfix_w0_s281 / s281 if "Tb and ColourGain only at the bad colours" means the two 2-cycle colours.
   - In that model: Tb and CG hold at 2 and 5; the frontier PJs 11 and 13 satisfy D_p; a(⊥) = ⊥, ZT and n1 hold.
   - If the phrase means every colour of every bad pair, s281 lies outside, because CG fails at the fixed colour 4,
     which is in the bad pairs (2,4) and (4,5).
   - The worker must pin the wording and move or delete the rung. The H 8 corpora had no room (s281 is H 12).
2. **"2-cycle of atom landings as the base case"**: W0 admits it (s281). No W0-local argument at the pair or its
   K-closure can close it. Record this in the hard constraints.
3. **FixReach (provisional, weak)**:
   - Of 64 distinct stored W0 models with NoFix failing (bank plus this brief's dumps), exactly one (s281) has a
     fixed-free forward-closed colour set, and s281 fails ColourGain at 4.
   - So FixReach-with-CG has, as far as stored models show, no model of its premise. Add it to the vacuity map: "bad pair
     whose K-closure has no μ-fixed atom — no stored model below H 12".
   - KFixReach ⟺ FixReach ⟺ SinkFix (via `fixFree_closed_kbad`).
4. **Ladder additions** [P, this brief]: `certAtom_of_closedKHint`, `fixFree_closed_kbad`, `fixed_in_of_closedKHint`,
   `desc_meet_closed`, `desc_meet_prefixed`, `staircase_exit_atom`, `staircase_above_twoCycle`.
5. **Room vector additions**: the number of sinks of K (V2S found no two-sink model in W⁺ ∧ NoFix ∧ NoStar on the width
   corpus), and the landing distance of the violator from a sink's frontier.
6. **Frontier §325**: "the defect moves FORWARD along K-edges to a cycle of K" is a samples claim. The SKU
   counterexample (width) has the violator upstream (λ(2) = 8, transient), reached from the sink by row 17's landing. On
   the H6 samples the violator is the join of a K-edge bad pair in 20/20 models and lies in the sink's frontier family
   in 20/20.
7. **Runtime**: kfl_probe encodes in 55–330 s per lattice at |L| 32–39 (H8). Budget split runs (`ONLY=`).
