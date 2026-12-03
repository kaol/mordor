# Brief run 27 (frontier-only): the one-defect world, and the defect dichotomy

## Repository and pin

- Repository `/home/user/mordor` (kaol/mordor), pinned at **5494f31** (§34.3z³¹⁵). The checkout was read-only throughout.
- Brief directory: `/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run40/brief/`, which holds:
  - this file;
  - `PinWorld.lean` (compiles against the leanw copy of 5494f31);
  - `probes/`, `runs/` and `cex/`.
- Lean: `PinWorld.lean` compiles with `lake env lean` and has no `sorry`. `#print axioms` gives only propext,
  Classical.choice and Quot.sound for all five exported theorems.

## Mission

Stop putting the missing W0 fact on a family named in advance. Instead, use only one defective row, so the defect
cannot move. Then ask which configuration that row must carry. Finally, reduce the target to proving that such a
configuration exists. Half of the configurations found are already refuted in W0 by a Lean theorem (`pls_W0`).

## Results in one paragraph

**The pinned world adds nothing new.** Commission idea (ii) asked for a world where D_p is dropped at exactly one row.
The stored W⁺ models already live there. Of the 580 stored models with base, NoFix, and Tb and ColourGain at the
colour rows (`probes/census.py`), 517 have exactly one row of Z failing Tb, 58 have two and 5 have three. In the
one-defect models that row is also the D_p violator.

**Re-testing the located families with exactly one defect.** In this "one-defect world" W0^(1) I re-tested the located
families that failed in W:
- every banked refutation since §310 is a multi-defect model;
- even so, SinkClose and the 2-cycle per-pair closure **still fail at width** with a single defect (exact,
  |L| 32, H 8, width 7);
- the 2-cycle-join pin fails at H 6 (exact, |L| 18, width 4);
- per-pair closure, JoinPin, PinHint and BadSelfAtDefect are refuted by stored one-defect models.

So the defect really does move. It is not an artefact of W's extra slack.

**What the bank shows instead (samples only).** In every stored one-defect model the defect has one of two shapes:
- it is the landing of a colour in **PLS configuration**, which is the hypothesis of `pls_W0`;
- or it is the **join of a bad pair**.

This covers all 515 hint-failing one-defect models of that census. They include the models dumped by this brief's
exact runs, some of which have room in width.

**The lead.** The W⁺ form of that dichotomy is the lead, **DD**: in W⁺ ∧ NoFix with hint failing, D_p fails at a
bad-pair join or at a PLS landing. CertAtom ⟸ DD has a paper proof (§Lead). DD's half-families are each refuted by
stored models. **The exact probe of DD is owed.** My five runs went to its predecessors (Pin2, PinSink, Pin2F), whose
counterexamples produced DD. Its encoding is built and self-tested against 13 stored models.

## Frontier (used, checked at source)

**Definitions.** All are as in frontier §1 and checked in `docs/rounds/26-v3.7.md` §34.3z³¹²–³¹⁵.
- L has finite height, F is monotone in both arguments, φ = F(⊥, ·) and Z = φ⁻¹(⊥).
- λ(x) is the first element of height ≤ 2 on row x's descent from ⊤.
- **Colour**: an atom of Z that is a φ-value. K(x) is the set of colours below λ(x). The colour digraph K has an edge
  c → e when e ≤ λ(c).
- **Bad pair**: K(c) ∩ K(c′) = ∅.
- **D_p at m**: λ(m) ≰ m.
- **W, W⁺**: as in §308 and §309. W⁺ = W + every row of Z lands + Tb at every non-PJ row of Z ≠ ⊥ + ColourGain at every
  non-PJ row of Z.
- W0 ∧ NoFix ⊆ W⁺ ∧ NoFix. This uses `certAtom_of_boundedAtoms` (colours are unbounded), `certAtom_of_thin` (a PJ
  exists), `colourGain` and `tb_of_tight`.

**New definitions used here.**
- **One-defect world W0^(1)**: W⁺ ∧ NoFix, plus Tb and ColourGain at every pair-join row of Z except at most one row m*
  (the defect). It contains W0 ∧ NoFix.
- **Frontier of a bad pair (c, c′)**, as in `uc_probe.check`: the two landings, plus the interior corners
  u_j ⊓ v_k (1 ≤ j < i(c), 1 ≤ k < i(c′)) whose two meet parents are high.
- **PLS configuration of a colour c₀**: c₀ ≤ λ(c₀) = m ∈ Z, and c₀ ≤ λ(τ) for every high-column φ-atom τ ≤ m with
  τ ≠ c₀. This is exactly the hypothesis that `pls_W0` (PLSTrap.lean) refutes in W0. Its proof uses, among the
  height-2 rows, only D_p at m (`land_not_le hk2 hmR`).
- **PLSL**: the set of such landings m. **BJ**: the set of joins c ⊔ c′ (of height 2, in Z) of bad pairs.

**Lean results used (checked at source).**
- `certAtom_of_hint`, `pls_W0`, `plsTrap`, `first_high_step`, `exists_leave` (PLSTrap.lean).
- `crossAtom`, `selfLand`, `selfPair`, `twoSelf_absurd` (SelfLand.lean).
- `kSelf`, `kSelf_absurd` (KSelf.lean).
- `certAtom_of_closedUniv`, `certAtom_of_closedHint` (SinkHint.lean).
- `frontier_link` (FrontierWalk.lean).
- `land_not_le`, `exit_atom`, `land_capture`, `join_of_two_atoms`, `phi_low_colour`, `colourGain`.

**Exact open target.** CertAtom (some atom of Z is μ-fixed) on the open branch: N ≥ 2, colours unbounded, |𝒜| ≥ 3,
non-thin. Live rung: ClosedHint in W0 ∧ NoFix. Live W-route: UHB ⟸ UBS ⟸ InteriorClose ∧ SelfClose, with StarClose ⟹
SelfClose.

## Ladder audit

1. **These placements hold as stated.** The audit re-derived each from the statements:
   - `certAtom_of_closedHint`: its hypotheses match SinkHint.lean.
   - UBS ⟹ UHB: UBS's family is contained in UHB's.
   - InteriorClose ∧ SelfClose ⟹ UBS: each case's family is contained in UBS's.
   - StarClose ⟹ SelfClose: star(c₀) is contained in the self-containing bad pairs' interiors.
2. **A free rung, "ClosedHint ⟹ PLS configuration", read off the proof of `certAtom_of_closedUniv`.** Take the Helly
   colour e of a bad-pair-free forward-closed set S. Either λ(e) ∉ Z, and then the exit branch of `certAtom_of_closed`
   gives a μ-fixed atom outright. Or λ(e) ∈ Z, and then e is in PLS configuration, because universality over S covers
   C′(λ(e)) ⊆ K(e) ⊆ S.
   - Under NoFix this gives: **CertAtom ⟸ PLSExist ⟸ ClosedHint**, where PLSExist means "some colour is in PLS
     configuration".
   - PLSExist is refuted in W0 by `pls_W0`, so it has content only in a relaxation. There it is **false**: 289 stored
     one-defect models have no PLS configuration (bank `s309_dpl_wplus_h6`).
   - This is why DD needs its join half.
   - Formalizing the rung is one lemma: the body of `certAtom_of_closedUniv` with the `pls_W0` call turned into an
     existential.
3. **StarClose's quantifier.** `uc_probe` SP4 is `any(...)` over the selected c₀. A SAT result means *some* c₀ has a
   clean star plus all self-landings. So the statement that holds is "for **every** bad self-colour c₀, D_p on
   star(c₀) ∪ (all bad self-landings) ⟹ ⊥". The frontier's "ONE bad self-colour c₀" should read "any choice of c₀"
   (correction C3).
4. **What `pls_W0` gives.** It is a ¬(PLS configuration) theorem and does not export τ. The commission's reading
   ("turns D_p at m = λ(c₀) into τ ≠ c₀ below m with c₀ ≰ λ(τ)") is its proof: `crossAtom` at row m's leave step,
   followed by `plsTrap`. Any reuse must call those two lemmas (correction C4).
   - Paper addition: the same τ has m ∉ desc(τ). Otherwise `crossAtom` from τ at the same step gives a second atom
     t₂ ≠ τ of m below s, so m = τ ⊔ t₂ ≤ s, a contradiction. This is the `kSelf` argument.

## Reuse

| what | where |
|---|---|
| `pls_W0`, `plsTrap`, `first_high_step`, `exists_leave`, `certAtom_of_hint` | `lean/Mordor/PLSTrap.lean` |
| `crossAtom`, `selfLand`, `selfPair`, `twoSelf`, `twoSelf_absurd`, `certAtom_of_closed` | `lean/Mordor/SelfLand.lean` |
| `kSelf`, `kSelf_absurd`, `certAtom_of_colourUniv`, `exitColour_univ_of_meet` | `lean/Mordor/KSelf.lean` |
| `certAtom_of_closedUniv`, `certAtom_of_closedHint` | `lean/Mordor/SinkHint.lean` |
| `frontier_link`, `frontier_link_le`, `frontier_link_Z` | `lean/Mordor/FrontierWalk.lean` |
| `land_capture`, `join_of_two_atoms`, `phi_low_colour` | `lean/Mordor/ThinColour.lean` |
| **new**: `desc_mono_row`, `meetLink`, `exitLine_atomLanding`, `prefixed_above_atomLandings`, `twoCycle_join_desc`, `twoCycle_join_late` | `brief/PinWorld.lean` |

What the new lemmas say:
- **`meetLink`** is the (Y)-step of `plsTrap` stated alone, with only ZT used. Let y ≥ q have a high descent element
  r = w_K followed by s, and let row q's descent u reach a low element. At the last b with r ⊓ u_b high, the next meet
  P = r ⊓ u_{b+1} is low and ⊥ ≠ φ(r ⊓ u_b) ≤ F(q, r ⊓ u_b) ≤ s ⊓ P. It is the engine shared by `plsTrap`, `crossAtom`
  and any frontier walk.
- **`twoCycle_join_desc` / `twoCycle_join_late` (W0).** Take a 2-cycle λ(c) = d, λ(d) = c. Then row c ⊔ d stays above
  c ⊔ d up to index min(i, i′). If c ⊔ d ∈ Z has height 2, it lands strictly later, so it leaves ↑(c ⊔ d) at a high
  element, where `meetLink` applies from both c and d.
- **`prefixed_above_atomLandings`.** A prefixed low element above two distinct atom landings lies in Z (by capture).

## Lead programme: DD, the defect dichotomy (signature inversion through the pinned world)

**Candidate (conjectural).** Let F be in W⁺ ∧ NoFix with a bad pair. Then D_p fails (λ(m) ≤ m) at some row m ∈ Z of
height 2 that is either
- (J) the join c ⊔ c′ of a bad pair (c, c′), or
- (P) the landing m = λ(c₀) of a colour c₀ in PLS configuration.

Equivalent existence form, since a (P) row self-lands in W⁺ by the `pls_W0` argument: if D_p holds at every bad-pair
join in Z, then some colour is in PLS configuration.

**Conditional payoff (proof).** Assume W0 and NoFix.
1. If hint holds, `certAtom_of_hint` gives a μ-fixed atom, a contradiction. So a bad pair exists.
2. W0 ∧ NoFix ⊆ W⁺ ∧ NoFix (Frontier), so DD yields m ∈ Z of height 2 with λ(m) ≤ m.
3. But every row of Z = R_1 satisfies `land_not_le`: λ(m) ≰ m. Contradiction.

Hence **CertAtom ⟸ DD**. In case (P) one can instead cite `pls_W0` directly. ∎

**Placement.** CertAtom ⟸ DD. DD is not nested with UBS or UHB:
- BJ need not lie on any frontier (§311: at H 8 the 2-cycle frontier c–m₁–m₂–d misses c ⊔ d);
- PLSL includes landings of non-bad self-colours and excludes non-universal bad self-colours.

Its half-families are refuted (below), so neither half alone is a rung.

**Why it is not a located family in the failure signature's sense.** Its (P) half is defined by the hypothesis of a
Lean theorem, not by a pair, star, sink or window. It is the configuration `certAtom_of_closedHint` already routes
through (audit item 2). The (J) half is where the open mathematics is.

**Testability**: finitely refutable. **Hypothesis world**: W⁺ ∧ NoFix ∧ hint fails, which has models on every corpus
(VH = uc_probe PH). No relaxation is needed.

**Counterexample anatomy.** A model would need a self-landing row that is neither a bad-pair join nor a PLS landing,
with every bad-pair join and every PLS landing clean. On the samples, interior frontier corners that are not joins
never self-land in W⁺. The room that could host one: width (frontier corners off the joins appear at H 8 with width
≥ 7) and k ≥ 3 (joins of different pairs coincide).

**Evidence.** All of it is **samples only**; the exact probe is owed.
- Bank replay (`probes/census.py`) over every distinct stored model in bank/, direct308–315, brief309, brief312 and
  this brief's exact dumps, restricted to base + NoFix + Tb and ColourGain at the colour rows: DD holds on **573 of
  573** hint-failing models (513 one-defect, 55 two-defect, 5 three-defect).
- `probes/dd_replay.py`, without the ColourGain filter, finds exactly 2 failures, both in
  `direct310/uc_UHB_planted_6_5_3_30_3_noCG.json` (#17, #18). ColourGain fails at the colour rows there, so they lie
  outside W⁺.
- The half-families are each refuted by stored W⁺ models; the self-test below shows which.

**Mode**: signature inversion, by way of the pinned world plus a Lean-configuration classification.

**Limit.** DD does not say *which* join self-lands. A W0 proof of (J) still needs an argument that sees all bad pairs
at once. DD shrinks the needed family from all frontier corners (UHB) to joins plus PLS landings; it does not remove
the family.

**Decisive open step: BadJoin.** In W⁺ ∧ NoFix with no colour in PLS configuration, some bad pair (c, c′) has
J = c ⊔ c′ ∈ Z with λ(J) = J. Two directions:
- *Proof direction (2-cycle sub-case first; 207 of the 282 one-defect defects not explained by PLS or kSelf are 2-cycle joins, `explain_anat.py`).* Take J ∈ Z
  of height 2 (`twoCycle_join_late`). Let K be the leave index of row J from ↑J, r = w_K and s = w_{K+1} ≱ J.
  Apply `meetLink` from c and from d.
  - If both meets reach J and C(J) = {c, d}, Tb at c and d forces d ≤ s and c ≤ s, so J ≤ s. Contradiction (paper).
  - The open cases are |C(J)| ≥ 3, or a meet stopping at a low element of row c's tail below J. There the frontier
    corners of (c, d) appear (the H 8 c–m₁–m₂–d shape). W0 at those corners, which W⁺ supplies, is what must close it.
  - **Order for a descent:** the length of row J's tail after min(i, i′), or the number of frontier corners of (c, d).
- *Refutation direction.* Search the width and k ≥ 4 corpora with the DD column.

## Programme B: Lean, the 2-cycle join (mode: genuine W0 proof attempt, idea (i))

**Candidate (conjectural): TwoCycleW0.** In W0, there are no colours c ≠ d with λ(c) = d and λ(d) = c. NoFix is not
assumed; §311's localized world holds without it.

**Payoff.** It excludes the 2-cycle sinks of the pure-atom regime (AtomCycle for length 2, §311). It is also the (J)
case of DD for 2-cycles **when J ∈ Z**.

**What is proved** (PinWorld.lean): `twoCycle_join_desc`, `twoCycle_join_late`, `meetLink`, and
`prefixed_above_atomLandings`. The last puts a low prefixed c ⊔ d into Z.

**Facts against a local proof** (exact, this brief): the join need not be a pair-join at all. In `cex/b27_pin2_join_h6`
(|L| 18, H 6, width 4) the join has height 3, and the single defect is elsewhere: on another bad pair's join or a PLS
landing. In `cex/b27_pin2f_width_h8` a 2-cycle sink has a *clean* frontier in a one-defect model, because the defect is
used by a bad-pair-free sink (the SU case). So **TwoCycleW0 has no proof local to the 2-cycle**. Its contradiction may
live in another sink. Programme B is worth pursuing only for the sub-case where J ∈ Z and K has a unique sink. That
holds in 175 of the 177 ClosedHint-failing stored one-defect models; the other 2 have no sink (samples).

**Decisive open step**: the |C(J)| ≥ 3 / tail-meet case above.

**Status**: `needs direct proof`; no candidate run beyond the refutations of its pinned forms.

## Programme C: the pinned world (idea (ii)). Verdict: refuted as a rescue of located families

| statement in W0^(1) (one defect) | result | counterexample (|L|, H, width, N, k) |
|---|---|---|
| PinHint / PinClosedHint: ClosedHint survives one defect | refuted, bank replay | `bank/s309_hint_wplus_h8` (23, 8, 5, 2, 2) → `cex/b27_pinhint_bank_h8` |
| UP1: the defect lies on every bad pair's frontier (per-pair) | refuted, bank replay | `bank/s309_breakland_h6` (18, 6, 4, 2, 2) → `cex/b27_perpair_pinned_bank_h6` |
| Pin2: a 2-cycle (c, d) pins the defect at c ⊔ d | **refuted, exact** H 6 (4/30) | `cex/b27_pin2_join_h6` (18, 6, 4, 2, 2): the join has height 3 |
| Pin2F: a 2-cycle pins the defect to its own frontier | **refuted, exact** width (1/5); held H 6 0/30, H 8 k 3 0/15, H 8 k 4 0/10 | `cex/b27_pin2f_width_h8` (32, 8, 7, 2, 3): ClosedHint holds, the defect is λ(Helly) |
| PinSink: the defect lies on a bad-pair frontier inside every sink with a bad pair | **refuted, exact** width (1/5); held H 6, H 8 k 3, H 8 k 4 | `cex/b27_pinsink_width_h8` (32, 8, 7, 2, 3): **ClosedHint fails**, unique sink {4, 7} (clean 2-cycle); the defect is λ(2), 2 a self-colour on the tail 2 → 3 → {4, 7} in PLS configuration |
| JoinPin: with ClosedHint failing, the defect is a bad-pair join | refuted, stored model | `direct314/uhb_UHL_planted_6_5_3_30_3.json#15` (22, 6, 6, 2, 2) → `cex/b27_joinpin_bank_h6`: the defect is a PLS landing |
| BadSelfAtDefect (idea (i) locally: bad self-colours exist only at the defect) | refuted, stored model | `direct315/uc_V0_planted_6_5_3_30_3_selfBad.json#9` (18, 6, 4, 2, 2) → `cex/b27_badselfatdefect_bank_h6`: bad self-colour 4 lands at 6, Tb holds there |

**Diagnosis.** The located families fail in W0^(1) at the same coordinates as in W. In particular, the §312 width
lattice refutes SinkClose and SinkAll again with a single defect. So the failure signature is not caused by W's
relaxation. The defect sits where a Lean configuration (PLS) or a bad-pair join puts it, and both can lie outside any
family named in advance. That observation is DD.

## Probe scripts

All are in `probes/`. Run them from `runs/` with
`PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation`.

**Testers**
- **`make_pin_probe.py` → `pin_probe.py`**: copies `uc_probe.py` at 5494f31 and adds anchored patches. Each anchor is
  asserted to match exactly once.
- **The pinned world** (guard `pin1`): W⁺ plus Tb and ColourGain at every pair-join of Z except at most one row
  carrying a `pin` variable (pairwise exclusive). Guard `pin0` allows no pin.
- **Cycle selectors**: `cy2` selects a 2-cycle (λ(c) = d, λ(d) = c); `cy3` selects a 3-cycle.

**Columns** (SAT = the column has a model):

| column | what it asserts | SAT means |
|---|---|---|
| V2 | W + 2-cycle | — |
| PV2 | pin1 + 2-cycle | hypothesis models of Pin2 |
| P2 | PV2 + pin ≠ join | Pin2 fails |
| MJ | W + 2-cycle with J a PJ and D_p at J | W-form of "TwoCycle at the join" fails |
| PV3 | pin1 + 3-cycle | hypothesis models |
| P3 | PV3 + pin ∉ any of the 3 joins | — |
| M3 | PV3 + pin ≠ c₁ ⊔ c₂ | degenerate: with k = 3 all joins coincide |
| P0 | pin0 (= W0 ∧ NoFix ∧ extras) | sanity: CertAtom fails |
| SB1 | pin1 + a sink with a bad pair | hypothesis models of PinSink |
| PS1 | SB1 + pin off every frontier of a bad pair inside that sink | PinSink fails |
| MUP | pin1 + hint fails + pin off a selected bad pair's frontier | per-pair closure fails (mutant; nearest refuted relative, bank cex one-defect) |
| P2F | pin1 + selected 2-cycle + pin off its frontier | Pin2F fails |
| VH | W⁺ + hint fails | hypothesis models of DD |
| DD | VH + D_p at every bad-pair join in Z and at every PLS landing | DD fails |
| DDJ, DDP | DD's half-families | each half fails (mutants) |

- The PLS indicator is forced true by the configuration, through auxiliaries "φ(X) = t ≤ m, t ≠ c₀, c₀ ≰ λ(t)".
- Every SAT model of a new column is replayed by `pin_replay` (on top of `pin_check.profile`) together with
  `uc_probe.check`'s W/W⁺ flags. The replay is definitional and independent of the encoding. A mismatch aborts.

**Self-test**
- **`dd_selftest.py`** is an encoding self-test, **not a search**. It fixes F to a stored model by unit assumptions and
  compares SAT for VH, DD, DDJ and DDP with `pin_replay`.
- Result: 13 stored models, 52 evaluations, **0 mismatches**. DDJ is SAT (fails) on 8 of the 13 and DDP on 4, so both
  half-family mutants are falsified by stored models.

**Replay and anatomy scripts** (samples only, over stored models)
- `pin_check.py` is the one-defect profile.
- The bank-replay anatomy scripts are `bank_replay_pin.py`, `defect_anat.py`, `sink_anat.py`, `join_anat.py`,
  `front_anat.py`, `self_anat.py`, `explain_anat.py` and `dd_replay.py`.
- `make_cex.py` writes `cex/` and re-checks every model before writing it.

### Report lines (5 exact runs)

Runs:
1. Run 1: H 6, half corpus, part 0 of 2: lattices #0, 2, …, 28. Pin2-family columns.
2. Run 2: H 6, full corpus.
3. Run 3: H 8 k 3.
4. Run 4: H 8 k 4.
5. Run 5: width, `planted 8 7 11 8 3 maxn 40`, the 5 lattices with |L| ≤ 40.

Run files are in `runs/`: `r1_h6_p0.txt`, `r2_h6_p*.txt`, `r3_h8k3_p*.txt`, `r4_h8k4_p*.txt` and
`r5_width_p*.txt`, with model dumps `pin_<COL>_<corpus>_p<part><tag>.json`. Run 2's dumps with suffix `_p0`
overwrote run 1's dumps of the same columns (P2, PV2, P0). Run 1's console output is intact, and the run 1 Pin2
counterexample was re-found by run 2.

Corpus coordinates:

| corpus | \|L\| | H | width | k |
|---|---|---|---|---|
| H 6 | 15–25 | 6 | 4–7 | 3 |
| H 8 k 3 | 23–38 | 8 | 4–9 | 3 |
| H 8 k 4 | 18–39 | 8 | 4–9 | 4 |
| width | 28–36 | 8 | 7–9 | 3 |

```
Pin2  | planted 6 5 3 30 3 (exact, run 2; run 1 half: 2/15) | exists F in pinned world with a 2-cycle whose join is not the pinned row; SAT = Pin2 fails
      | PV2 20/30 | P2 4/30 | mutant MJ (W, D_p at join) 0/15 (run 1) -> refuted (cex b27_pin2_join_h6)
Pin2F | H6 (exact) | SAT = Pin2F fails | PV2 20/30 | P2F 0/30 | mutant P2 4/30 -> holds with power
      | H8k3 (exact) | PV2 14/15 | P2F 0/15 | P2 11/15 -> holds with power
      | H8k4 (exact) | PV2 8/10 | P2F 0/10 | P2 4/10 -> holds with power
      | width (exact) | PV2 5/5 | P2F 1/5 | P2 2/5 -> refuted (cex b27_pin2f_width_h8)
PinSink | H6 (exact) | SAT = PinSink fails | SB1 20/30 | PS1 0/30 | mutant MUP (per-pair, pinned) 19/30 -> holds with power
        | H8k3 (exact) | SB1 14/15 | PS1 0/15 | MUP 14/15 -> holds with power
        | H8k4 (exact) | SB1 8/10 | PS1 0/10 | MUP 8/10 -> holds with power
        | width (exact) | SB1 5/5 | PS1 1/5 | MUP 5/5 -> refuted (cex b27_pinsink_width_h8; ClosedHint fails there)
CycJoin3 (P3) | H6 half (exact, run 1) | PV3 2/15 | P3 0/15 | mutant M3 0/15 (degenerate) -> silent
P0 (= CertAtom in W0∧NoFix∧extras) | H6 0/30, H8k3 0/15, H8k4 0/10, width 0/5 (exact) -> sanity passed (no mutant: it is the target)
DD    | all four corpora: NOT RUN (budget spent) -> silent; bank replay 573/573 (samples); encoding self-test 0/52 mismatches
```

## Pushes owed

- **DD (lead), exact: all four corpora first.** Use columns `VH,DD,DDJ,DDP`, e.g.
  `python3 ../probes/pin_probe.py VH,DD,DDJ,DDP planted 8 7 11 8 3 maxn 40 part I P`. DDJ and DDP are the calibrated
  mutants; each half is refuted by stored models.
- **DD, further pushes**: H 10 (`planted 10 4 3 10 3 maxn 36`), k 5 (`planted 8 4 9 8 5`), width 9–11
  (`planted 8 9 13 8 3 maxn 44`) and N ≥ 4.
- **DD, second encoding**: by the worker, from the statement (one-hot, as `uhb_probe.py`).
- **CycJoin3**: silent (its mutant is degenerate at k = 3). Not worth a push.

## Already failed (do not repeat)

- Everything in frontier §4 and the refuted list of §2.
- **Located families in the one-defect world (this brief, Programme C):** per-pair (UP1), 2-cycle join (Pin2), 2-cycle
  per-pair (Pin2F), sink frontier (PinSink, including with ClosedHint failing), bad-pair join alone (JoinPin, i.e.
  DDJ), PLS landings alone (PLSExist / DDP), PinHint, BadSelfAtDefect.
- Restating DD as "D_p at bad-pair joins" or "D_p at PLS landings" alone: each half is refuted by stored models.
- **Measures and orders.** §311 shows extremal pair measures fail, so do not propose an extremal choice inside BJ.

## Hard constraints and design rules

- Width is mandatory (§312). This brief's width counterexamples are one-defect models, so **every relaxation used for
  a located statement must be run at width even when all other rows are W0**.
- **Design rule (new, samples; `census.py` scope, 515 hint-failing one-defect stored models).** The single defect is
  a PLS landing or a bad-pair join.
  - When ClosedHint holds, it is a PLS landing in all 192 cases (consistent with the Lean proof of
    `certAtom_of_closedHint`).
  - When ClosedHint fails (323 cases): 289 bad-pair joins, 13 PLS landings, and 21 that are both.
  - In `explain_anat.py`'s wider scope (no ColourGain filter), 207 of the 282 defects that are not explained by PLS or
    kSelf are joins of 2-cycles of atom landings, and 75 are other bad-pair joins.
  - Interior frontier corners that are not joins never carry the single defect in the samples.
- **Sample observation (`sink_anat.py`).** Of the 177 ClosedHint-failing one-defect stored models, 175 have exactly
  one sink of K; the other 2 have none.
- Every statement here fails when R_2 tightness is dropped entirely (frontier §7).

## Formalization order

1. The audit's free rung (item 2): `pls_of_closedHint`. Under W0, a bad-pair-free forward-closed colour set gives
   either a μ-fixed atom or a colour in PLS configuration. This is the body of `certAtom_of_closedUniv` with the
   `pls_W0` call made an existential conclusion.
2. Install `PinWorld.lean`: `desc_mono_row`, `meetLink`, `exitLine_atomLanding`, `prefixed_above_atomLandings`,
   `twoCycle_join_desc`, `twoCycle_join_late`. All compile against 5494f31 with standard axioms only.
3. DD's payoff, `certAtom_of_DD`. State DD in W0 form as a hypothesis: "a bad pair ⟹ some bad-pair join in Z or some
   PLS landing has λ(m) ≤ m". The proof is `certAtom_of_hint` + `land_not_le`; it is short.
4. The 2-atom-join sub-case of BadJoin: |C(J)| = 2, both meets reach J. `meetLink` twice + Tb at c and d + J ≤ s.
5. Only then: the |C(J)| ≥ 3 / tail-meet case.

No `sorry` and no new axioms.

## Expected report

One verdict per programme, in the skill's taxonomy:
- **DD**: provisional / refuted, after the exact runs.
- **B (TwoCycleW0 / BadJoin)**: conditional lemma or needs direct proof.
- **C (pinned world)**: refuted. Confirm by re-running P2, P2F and PS1 in an independent encoding.
- **The audit rung**: normal form if formalized.

Each verdict comes with its ladder update.

## Frontier corrections

- **C1.** The relaxation of commission idea (ii) is already populated. Of the 580 stored models with base, NoFix, and
  Tb and ColourGain at the colour rows (bank + direct308–315 + brief309/312 + this brief's dumps), **517 have exactly
  one** row of Z failing Tb, which is also their unique D_p violator. They are W0 minus Tb at one row. Add to §1 (W⁺) and §9 (vacuity map: the one-defect world has models on
  every corpus).
- **C2.** Every banked refutation since §310 is a **multi-defect** model:
  - s311_twocycle_join_h8: Tb fails at 3, 6, 11; 4 rows of Z do not land;
  - s311_cyc3_perpair_h8;
  - s312_sinkclose_width_h8, s312_sinkall_width_h8: Tb fails at 8, 17; 6 rows of Z do not land;
  - s312_nstep_*, s312_maxsumall_h8;
  - s315_*: 2 Tb-defects plus non-landing rows.
  - "In W every model has exactly one D_p violator" (§308) is true for D_p only.
  - This brief re-refutes SinkClose and the 2-cycle per-pair closure **with one defect** at the same width lattice, so
    the conclusion "the defect moves" stands. Record the one-defect counterexamples (cex/b27_*).
- **C3.** StarClose / SP4 holds "for every bad self-colour c₀" (uc_probe SP4 is `any` over c₀), not for "ONE" c₀ (§2).
- **C4.** `pls_W0` is a ¬(PLS configuration) theorem. The τ it uses is internal (from `crossAtom` + `plsTrap`).
  Statements "pls_W0 turns D_p at λ(c₀) into τ …" should cite those two lemmas.
- **C5.** §311's "TwoCycle at the join refuted" world and the stored samples misled. The 2-cycle's join need not be a
  pair-join (exact, H 6, height-3 join, cex/b27_pin2_join_h6). The bank's 126/126 "join of height 2, defect at the
  join" is a corpus artefact.
- **C6.** Per-pair closure stays refuted with one defect: `bank/s309_breakland_h6` is a one-defect model.
- **C7.** Bad self-colours with a clean Z-landing exist in one-defect models
  (`direct315/uc_V0_planted_6_5_3_30_3_selfBad.json`#9). So "bad self-colours cannot exist in W0 ∧ NoFix" has no proof
  local to the self-colour's landing; `pls_W0`'s universality hypothesis is essential.
- **C8.** New ladder fact (audit item 2): under NoFix, ClosedHint ⟹ some colour is in PLS configuration. So CertAtom ⟸
  PLSExist ⟸ ClosedHint, with PLSExist false in the one-defect relaxation (289 stored one-defect models whose defect is a bad-pair join only; `census.py`).
- **C9.** Room vector §6: add "number of defective rows" as a dimension of the relaxed worlds. W/W⁺ models reach 3 Tb
  defects plus up to 6 non-landing rows; refutations should report it.
- **C10.** The DD failures in `direct310/uc_UHB_planted_6_5_3_30_3_noCG.json` (#17, #18) show that ColourGain at the
  colour rows is needed for DD. Recorded under "design rules" as a hypothesis-profile item, one encoding, samples.
