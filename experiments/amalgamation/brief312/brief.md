# Brief run 26 (frontier-only, adjoint-math-research v1.0): the sink of the colour digraph

Briefer: an outside, fresh context. Every claim below is labelled **[P]** (Lean, standard axioms only), **[paper]**,
**[exact, one encoding]** (this brief's tester, every SAT model replayed by a definitional checker) or **[samples]**
(replay of stored models; never evidence).

## 0. Repository and pin

- `/home/user/mordor` at **c1f9281** (HEAD). I read it read-only; `git status` was clean when I finished.
- Research log: `docs/rounds/26-v3.7.md` §34.3z³⁰⁸–³¹¹, which sit just before "## 34.4 The dialgebra and duality
  theorems".
- Lean: `lean/Mordor/{PLSTrap,PairMeet,FrontierWalk,NoTriangle,KSelf,SelfLand,ThinColour,PairTrap}.lean`.
- Testers: `experiments/amalgamation/uc_probe.py`, `cyc_probe.py`, `planted_lat.py`.
- Bank: `experiments/amalgamation/bank/`.
- Everything this brief produced is in `/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run36/brief/`,
  called `BRIEF/` below:
  - `brief.md` (this file);
  - `SinkHint.lean` and `SinkHint.compile.log`;
  - `probes/`: `make_sink_probe.py`, the generated `sink_probe.py`, and `anat36.py`;
  - `runs/`: logs `r1`–`r5`, every SAT model as `sk_*.json`, and the voided crash logs in `runs/void/`;
  - `cex/`: three counterexamples.

## 1. Mission

Do not choose in advance where the defect sits. Let the configuration's own terminal dynamics choose: W0 provably forces
a bad pair into every **sink component of the colour digraph**. Argue about a whole sink at once, never about one pair,
one landing or one cycle-pair fixed beforehand.

## 2. Frontier (what this brief uses, restated)

### Setting and target

- L is a finite lattice. F : L → L → L is monotone in both arguments. φ = F(⊥,·) and Z = φ⁻¹(⊥).
- Row x descends from ⊤: ⊤, F(x,⊤), F(x,F(x,⊤)), …
- λ(x) is the first element of height ≤ 2 on that descent (the *landing*), at index i(x).
- **W0** (with h(⊤) ≥ 3):
  - a(⊥) = ⊥, i.e. ⊥ is the gfp of φ;
  - ZT: Z has heights ≤ 2;
  - n1;
  - (T) at every row of Z:
    - Ta: no upper cell at a high column; equivalently the row lands (`ta_iff_lands`);
    - Tb: no lower cell F(x,y) ≤ x at a high column y.
- **CertAtom** (the open target): some atom q ∈ Z with λ(q) ∉ Z and φ(λ(q)) = q.
- **NoFix** = ¬CertAtom. Work is in contradiction mode.

### Objects

- **Colour**: an atom of Z that is a φ-value.
- **K(x)**: the colours below λ(x).
- **Bad pair**: colours c ≠ c′ with K(c) ∩ K(c′) = ∅.
- **hint**: there is no bad pair.
- **Pair-join (PJ)**: a height-2 element of Z above two colours.
- **D_p at m**: m lands and λ(m) ≰ m. Tb at a height-2 row of Z gives D_p (`land_not_le`).
- **Frontier of a bad pair (c,c′)** (§310, as encoded in `uc_probe.check`). Write u_j = (F c)^j ⊤ and
  v_k = (F c′)^k ⊤. The frontier is {λ(c), λ(c′)} together with the low meets u_j ⊓ v_k with 1 ≤ j < i(c) and
  1 ≤ k < i(c′) whose two index parents (j−1,k) and (j,k−1) are high. Consecutive corners share the link φ(Y) of an
  inner high corner Y: `frontier_link` [P].
- **World W** (§308): the relaxed world used for contradiction-mode tests.
  - a(⊥) = ⊥, ZT, n1, h(⊤) ≥ 3.
  - Colours are unbounded in Z, and some PJ exists.
  - Colour rows land, with Tb and ColourGain (CG: a colour below λ(c) and not below c).
  - PJ rows land.
  - NoFix.

  W0 ∧ NoFix ⊆ W on the non-thin, unbounded branch. In W, every model has exactly one D_p violator, a self-landing PJ
  [samples, §308].

### Results used

All [P] unless marked otherwise.

- `certAtom_of_hint`.
- `certAtom_of_pairMeet`.
- `helly_landings`.
- `certAtom_of_colourUniv` + `pls_W0`.
- `certAtom_of_closed`.
- `certAtom_of_thin`, `certAtom_of_boundedAtoms`.
- `colourGain`, `exit_atom`, `land_bot_lt`, `land_not_le`.
- `frontier_link` (`_le`, `_Z`).
- `selfLand`, `selfPair`, `crossAtom`.
- The lead chain UHB ⟹ UH ⟹ UC ⟹ hint, provisional:
  - UHB is one encoding;
  - UC is two encodings at H 6–8 only (see C4).

### Exact open target before this brief

hint in W0 ∧ NoFix.

### Exact open target after this brief

**ClosedHint**: some nonempty K-forward-closed set of colours is pairwise K-intersecting. In contradiction mode: W0 ∧
NoFix ∧ "every sink component of K contains a bad pair" ⟹ ⊥. The reduction is §3, A1, proved in Lean.

## 3. Ladder audit

### A1. Misplaced rung, a free result [P]

**The rung "UnivCol ⟹ CertAtom" asks for far more universality than it uses.**

In `certAtom_of_colourUniv` (KSelf.lean), with PLS supplied by `pls_W0`, the universal colour c₀ is used at only three
kinds of colour:
1. at c₀ itself (c₀ ≤ λ(c₀));
2. at the crossAtom atoms φ(X) ≤ λ(c₀), X high (inside `pls_W0`), when λ(c₀) ∈ Z;
3. at the exit atom φ(λ(c₀)) ≤ λ(c₀) (`land_bot_lt`), when λ(c₀) ∉ Z.

All of these lie in K(c₀). Hence `BRIEF/SinkHint.lean`, which compiles against leanw @ c1f9281 with no sorry.
`#print axioms` gives propext, Classical.choice and Quot.sound.

- `certAtom_of_closedUniv` (W0): let S be a set of colours closed under c → e (e a colour below λ(c)), and c₀ ∈ S a
  colour below the landing of every colour row **in S**. Then CertAtom.
- `certAtom_of_closedHint` (W0): let S be a nonempty forward-closed set of colours whose members' landings pairwise share
  a colour. Then CertAtom. The proof: `helly_landings` on the family indexed by S, the Helly colour lies in S by closure,
  then `certAtom_of_closedUniv`.

Ladder update:
- `CertAtom ⟸ ClosedHint ⟸ hint`. The second implication takes S = all colours.
- Contradiction form: **in W0 ∧ NoFix every sink strongly connected component of the colour digraph K
  (c → e iff e ∈ K(c)) contains a bad pair.** A minimal nonempty forward-closed set is a sink component.
- In words: hint is needed only for the pairs inside one sink.

### A2. The W-form of A1 [paper + exact]

Rerun the proof of A1 in W instead of W0. The only use of W0 beyond W is D_p at m = λ(e), where e is the Helly colour of
S:
- `pls_W0` uses Ta and `land_not_le` at m. Every other row it touches is a colour row, and W has Tb and landing there.
- The exit branch yields a μ-fixed atom, which W's NoFix excludes.

So **SU** holds: in W, a sink with no bad pair forces λ(e) to be a PJ failing D_p.

Theorem check (exact; column SU, with the mutant SUm that drops D_p at λ(e)):

| corpus | SUm (hypothesis models) | SU |
|---|---|---|
| H 6 | 20/30 | 0/30 |
| H 8, k 3 | 14/15 | 0/15 |
| H 8, k 4 | 8/10 | 0/10 |

Consequence for the W anatomy [samples, 1251 models; at most one sink with a bad pair in every one]: the unique violator
is either λ(Helly colour) of a bad-pair-free sink (527 models), or it lies on a frontier of a bad pair inside the sink
(724/724 models that have one). This replaces the walk anatomy of §310 §4.

### A3. Re-derived placements (no change)

- UHB ⟹ UH ⟹ UC ⟹ PairSelf-for-hint ⟹ hint (W0 ∧ NoFix). Each step is a family inclusion; I checked them in
  `uc_probe.check`:
  - UHB's family: `bnd ∪ bl`;
  - UH's family: `hh ∪ bl`;
  - UC's family: all corners with j ≤ i, k ≤ i′.
- hint ⟺ PairMeetZ [P]. hint ⟺ UnivCol [P `helly_landings`].
- §311's "2-cycle closes per pair" is exactly the lead (§5) restricted to sinks with |S| = 2 in the pure-atom regime. A
  2-cycle λ(c) = d, λ(d) = c has K(c) = {d} and K(d) = {c}, so it is a sink, and its only bad pair is (c,d).
- §311's refuted 3-cycle per-pair closure is the lead's mutant restricted to |S| = 3.

### A4. Equivalence test

ClosedHint is not hint in other words: it is strictly weaker as a hypothesis, since a sink is a sub-family. In the
pure-atom regime, however, ClosedHint always fails: sinks are μ-cycles, and every pair in a μ-cycle is bad. There the
target is still AtomCycle, now read as "a cycle sink cannot exist".

## 4. Failure signature (recomputed) and inversion

### The refuted routes

- Located D_p families: Dj, DpL, DpUp, DpT, PairSelfLoc, the located union, JoinDp, BreakLand.
- Per-pair families: per-pair CornerDp, per-pair UHB (UP), TwoCycle-at-join, 3-cycle per-pair.
- Neighbourhood and extremal families: μ-adjacent pairs [samples], extremal pair measures [samples].
- This brief adds two:
  - NStep, the one-step K-neighbourhood of a pair (refuted exactly);
  - MaxSumAll, the maximal landing-height sum (refuted by a stored model).

### What they share

Each route fixes, by a rule that is *local to a landing or to a pair chosen beforehand*, the family of PJs where the
missing W0 hypothesis is imposed. The family is not closed under the move that the defect actually makes. That move,
read off the samples:
- a clean pair P = (c,c′) hands the defect to a pair Q sharing a colour with P;
- Q's other colour lies in K(c) ∪ K(c′), or further along K.

So the defect walks forward along the colour digraph until it can go no further. Every located family is a finite
window on that walk, and height (or a longer cycle) moves the defect out of the window.

### Inversion

Impose the hypothesis on a family that is **closed under forward K-moves and minimal with that property: a sink
component**. Justify it by a theorem that W0 forces a bad pair there (A1), not by samples. Inside a sink the defect has
nowhere to escape to. The question becomes one about a strongly connected, closed object: a cycle argument, not a
descent.

## 5. Reuse

All in `lean/Mordor/`:

| Lemma | File |
|---|---|
| `helly_landings`, `sharedAtom`, `noTriangle_core` | NoTriangle.lean |
| `certAtom_of_colourUniv`, `kSelf` | KSelf.lean |
| `certAtom_of_closed`, `selfLand`, `selfPair`, `crossAtom`, `twoSelf` | SelfLand.lean |
| `plsTrap`, `pls_W0`, `first_high_step`, `exists_leave`, `certAtom_of_hint` | PLSTrap.lean |
| `frontier_link`, `frontier_link_le`, `frontier_link_Z` | FrontierWalk.lean |
| `colourStair`, `land_capture`, `join_of_two_atoms`, `certAtom_of_thin` | ThinColour.lean |
| `colourGain`, `certAtom_of_boundedAtoms`, `pairStair` | PairTrap.lean |
| `exit_atom`, `land_bot_lt`, `land_not_le`, `tb_of_tight`, `ta_iff_lands` | LateParent.lean, section `Landing` |
| `exists_first_low` | StairB1.lean |
| `certAtom_of_closedUniv`, `certAtom_of_closedHint` | BRIEF/SinkHint.lean (new) |

## 6. Lead programme: SinkClose

### Candidate lemma (conjectural, contradiction mode, world W)

Let L be a finite lattice and F monotone with W. Let K be the colour digraph (c → e iff e is a colour below λ(c)), and
let S be a sink strongly connected component of K: S is nonempty, closed under →, and any two members reach each other.

If S contains a bad pair, then some bad pair (b, b′) with b, b′ ∈ S has a pair-join m on its frontier with λ(m) ≤ m
(m is self-landing).

### Conditional payoff, SinkClose ⟹ CertAtom [paper; every step is a Lean lemma]

Assume W0 ∧ NoFix.
1. If the colours are bounded in Z, `certAtom_of_boundedAtoms` applies. If no PJ exists, `certAtom_of_thin` applies.
   Either way NoFix is contradicted, so W holds:
   - colour and PJ rows land (`ta_iff_lands`);
   - Tb holds at the colour rows (`tb_of_tight`);
   - CG holds (`colourGain`).
2. D_p holds at every PJ (`land_not_le`, since PJ ∈ Z = R₁).
3. The colours are finite and nonempty (`colourGain` at row ⊥). Every colour has an out-edge (CG). So K has a sink
   component S.
4. By `certAtom_of_closedHint` (A1) and NoFix, S contains a bad pair.
5. SinkClose gives a self-landing PJ on a frontier, contradicting step 2. ∎

For Lean, the existence of a sink needs a finiteness hypothesis on the colours; see C6.

### Placement

- CertAtom ⟸ ClosedHint ⟸ **SinkClose** (in W0 ∧ NoFix).
- SinkClose ⟹ the 2-cycle per-pair closure (§311).
- PairSelf ⟸ SinkClose ∧ SU [paper].
- SinkClose and UHB are incomparable in W. SinkClose's D_p family is a sub-family of UHB's on the branch where a sink
  has a bad pair; UHB covers all bad pairs, but its conclusion needs every bad pair.
- SinkClose is a new rung strictly lower than the UHB route on that branch.

### Classification

- Testability: finitely refutable.
- Hypothesis world: W ∧ (a sink with a bad pair). This is column SB, and it has models wherever W ∧ ¬hint does (below).
  It is not vacuous, so no relaxation is needed.

### Counterexample anatomy

A W-model in which a sink S contains a bad pair and the unique self-landing PJ lies off every frontier of the bad pairs
inside S. For example, it could lie on the frontier of a pair with a *feeder* colour outside S (like colour 4 of
`s311_cyc3_perpair_h8`), or be λ(e) of another sink.

This needs at least 3 colours (sink plus feeder) and H ≥ 6, where W has models. The C3 branch (sink = atom-landing
cycle of length ≥ 3) needs ≥ 3 colours in one cycle. At H ≤ 8 only 3-cycles occur: every C3 and M3 model has |S| = 3.

### Mode and limit

- Mode: ladder audit (A1) + signature inversion.
- Limit: SinkClose does not say *which* pair inside S is dirty. One K-step around a chosen pair is not enough (NStep is
  refuted below). In the pure-atom regime it is AtomCycle, which is still open.

### Decisive open step: **SinkWalk**

No descent order is known, and the two this brief tried are refuted:
- MaxSumAll: a stored model has a clean maximiser (`cex/cex_maxsumall_h8.json`);
- NStep: refuted exactly.

So the step should be a **cycle argument on the closed object**, in two named parts.

**(i) CycleSwitch (base case, pure-atom sinks).** S is a cycle c₁ → c₂ → … → c_k → c₁ of atom landings, with k ≥ 2.
The frontier of (c_i, c_{i+1}) runs from λ(c_i) = c_{i+1} to λ(c_{i+1}) = c_{i+2}. Concatenating these for
i = 1…k gives a **closed walk** W_C through c₂, c₃, …, c₁. Consecutive corners share a nonzero φ-link of a high corner
(`frontier_link`).

To prove: some switch corner z of W_C, a PJ carrying two distinct links a ≠ a′, has λ(z) ≤ z. The tools:
- Tb at the cycle colours and at the links;
- the PLSTrap two-meet at the last high meet before z;
- `selfLand` (a PJ on the descent of one of its colours q, with q ≤ λ(z), is self-landing).

For k = 2, W_C is one frontier traversed both ways; per-pair closure holds there [exact, §311, one encoding].
For k = 3 the per-pair version is refuted (`s311_cyc3_perpair_h8`) and the union holds with power at H 8 (column C3,
§9). So the argument must use the *whole* closed walk. A proof that uses only one frontier repeats the signature.

**(ii) MoveCycle (general sinks).**
- For a bad pair P = (c,c′) ⊆ S, a *move* P ⇝ Q goes to a bad pair Q ≠ P with Q ⊆ N(P) = {c,c′} ∪ K(c) ∪ K(c′). By
  closure, Q ⊆ S.
- [samples: 139/139] every clean bad pair inside a sink has a move. Untested exactly; call this **MoveBad**.
- In W0 every pair is clean. MoveBad plus finiteness then give a cycle of moves P₁ ⇝ … ⇝ P₁ inside S.
- SinkClose follows from MoveBad ∧ **NoMoveCycle**: in W0 there is no cycle of bad pairs under moves.
- On pure-atom sinks NoMoveCycle is exactly CycleSwitch: the moves follow μ.
- Order: none needed. The finite closed move graph replaces the measure.

## 7. Other programmes

### P2. ClosedHint (normal form; proved this brief)

- Candidate: A1, `certAtom_of_closedHint` [P].
- Payoff: it is the payoff.
- Placement: CertAtom ⟸ ClosedHint ⟸ hint.
- Testability: needs no test in W0. Its W-form SU is a theorem check [paper + exact 0/55 lattices].
- Mode: ladder audit.
- Limit: no gain in the pure-atom regime (A4).
- Open steps:
  - install the file;
  - a Lean corollary `sink_has_bad` (W0 ∧ NoFix ⟹ every nonempty forward-closed set of colours contains a bad pair);
  - optionally a local-hypothesis Lean version of `pls_W0` so that SU becomes [P] in W.
- Expected verdict: `normal form`.

### P3. CycleClose = AtomCycle through the cycle's union (the commission's test case)

- Candidate: in W, a sink S that is a cycle of atom landings, |S| ≥ 2, with D_p at the frontier PJs of all pairs inside
  S, is impossible.
- Payoff: it is SinkClose on pure-atom sinks. With P2 it closes the pure-atom regime: hint, and with it CertAtom, there.
- Placement:
  - SinkClose ⟹ CycleClose;
  - CycleClose(k = 2) = the §311 2-cycle closure;
  - CycleClose ⟹ AtomCycle in W0 ∧ NoFix.
- Testability: finitely refutable. The branch has models at H 8 (C3: 6/15 and 2/10), and the H 6 branch is silent
  (mutant M3 0/30).
- Room: only cycle length 3 is reached. Length ≥ 4 needs ≥ 4 colours in one atom cycle, so push with more atoms (k ≥ 5)
  or H ≥ 10.
- Decisive step: CycleSwitch (§6).
- Expected verdict: `provisional` → push.

### Refuted here (not programmes; see §10)

NStep and MaxSumAll.

## 8. Probe scripts (encodings in words)

### `probes/make_sink_probe.py` → `probes/sink_probe.py`

The script copies `experiments/amalgamation/uc_probe.py` and asserts that each replacement anchor occurs exactly once.
It adds the columns below, each with guard letters disjoint from uc_probe's. The base encoding is uc_probe's down-set
encoding of W.

The sink is encoded as follows:
- one root r (exactly one, by an at-most-one constraint);
- inS ⊆ colours, forward-closed under KK(c,e) (colour e ≤ λ(c));
- two rankings of depth |atoms|: every member reaches r, and r reaches every member.

Hence S = cl(r), and S is a sink component.

The other ingredients:
- **Bad pairs inside S.** For existence they are a two-sided "actually bad" selector. For imposing hypotheses they are
  a forced flag (bad ∧ both in S ⟹ flag).
- **Frontier PJs.** Exactly uc_probe's UHB frontier (landings, plus low meets of two high descent elements with both
  index parents high), forced from the flag.
- **D_p.** uc_probe's `dp`.

Columns:

| column | SAT means |
|---|---|
| SB | W ∧ ¬hint ∧ a sink with a bad pair (hypothesis models) |
| SK | SB + D_p at every frontier PJ of every bad pair inside S: SinkClose fails |
| SK1 | per-pair inside a sink, the mutant (the nearest refuted relative: UP and the 3-cycle per-pair); `s311_cyc3_perpair_h8` is a model |
| C3 / M3 | SB / SK1 with every colour of S landing at an atom and \|S\| ≥ 3 |
| NB / N3 | D_p on frontiers of the bad pairs inside N(P) for a selected bad pair P inside S |
| SUm / SU | a sink with no bad pair / plus a universal colour e ∈ S with D_p at λ(e) |

Checks on the encoding:
- Every SAT model is replayed by the extended definitional `check`, which computes the sinks by plain reachability;
  a mismatch aborts.
- **Cross-check (new).** `xfile` loads stored models of the same corpus (§309–§311 dumps). For every stored model, each
  column it satisfies must be SAT on its lattice. This guards against an over-strong encoding producing a false UNSAT.
  No assertion fired in any run.
- Each lattice line prints |L|, H, width and k (the most atoms under one height-2 element).

Usage, with cwd = `BRIEF/runs` and PYTHONPATH = `experiments/amalgamation:experiments/separation`:

`python3 ../probes/sink_probe.py SB,SK,SK1 planted 8 5 5 15 3 [part I P] [xfile STORED.json]`

### `probes/anat36.py` [samples only]

Replays stored W-type models (the §308–§311 dumps, bank, brief309 runs, and this brief's dumps). For each model it
computes K, its sinks, bad pairs inside sinks, the violators, and the statistics quoted here: sinkIn 724/724, nb2All,
moveOK 139/139, MaxSum.

### Corpus coordinates reached

| corpus | lattices | \|L\| | H | width | k |
|---|---|---|---|---|---|
| `planted 6 5 3 30 3` | 30 | 15–25 | 6 | 4–7 | 3 |
| `planted 8 5 5 15 3` | 15 | 23–38 | 8 | 4–9 | 3 |
| `planted 8 4 7 10 4` | 10 | 18–39 | 8 | 4–9 | 4 |

Sink size reached: |S| = 3 on the C3 branch. N = 2–3.

## 9. Report lines

Budget: 5 exact runs (r1–r5). Each run is one corpus, split into parts, all columns in one invocation. Two crashed first
attempts of r1 are void (§12); they produced no table.

```
SK (SinkClose)  | planted 6 5 3 30 3 (exact) | per lattice ∃F; SAT = W, a sink with a bad pair, D_p on all its
                  bad pairs' frontier PJs | SB 20/30 | SK 0/30 | SK1 12/30 -> holds with power (|L| 15–25, H 6, k 3)
SK (SinkClose)  | planted 8 5 5 15 3 (exact) | same | SB 14/15 | SK 0/15 | SK1 14/15 -> holds with power (|L| 23–38, H 8, k 3)
SK (SinkClose)  | planted 8 4 7 10 4 (exact) | same | SB 8/10 | SK 0/10 | SK1 7/10 -> holds with power (|L| 18–39, H 8, k 4)
SK on C3 branch | H 6 | C3 2/30 | SK 0 | M3 0/30 -> silent
SK on C3 branch | H 8 k 3 | C3 6/15 | SK 0 | M3 5/15 -> holds with power (cycle length 3 only)
SK on C3 branch | H 8 k 4 | C3 2/10 | SK 0 | M3 2/10 -> holds with power (cycle length 3 only)
SU (W-form of closedHint; theorem check) | H 6 / H 8 k 3 / H 8 k 4 (exact) | SAT = sink without bad pair and D_p
                  at λ(Helly colour) | SUm 20/30, 14/15, 8/10 | SU 0/30, 0/15, 0/10 | mutant = SUm (dropped
                  hypothesis: certifies only that the branch is populated) -> consistent with the paper proof
NB (NStep)      | planted 6 5 3 30 3 (exact) | SAT = one-step K-neighbourhood of a bad pair in a sink is clean |
                  SB 20/30 | NB 1/30 | SK1 12/30 -> refuted (cex/cex_nstep_h6.json, |L| 25, H 6)
NB (NStep)      | planted 8 5 5 15 3 (exact) | same | 14/15 | NB 1/15 | SK1 14/15 -> refuted (cex/cex_nstep_h8.json, |L| 38)
N3 (NStep, C3 branch) | H 6: C3 2/30 | 0 | M3 0 -> silent; H 8 k 3: C3 6/15 | 0/15 | M3 5/15 -> holds with power
V0 (W ∧ ¬hint)  | 20/30, 14/15, 8/10: equal to SB on every lattice, so every hint-failing lattice also has a model
                  with a bad pair inside a sink
MaxSumAll       | stored models (samples) | 4/270 mixed sinks have a clean maximiser -> refuted (cex/cex_maxsumall_h8.json)
```

Bank replay (before any search), all banked W-type models (s302–s311):
- SK is false on every one; so is NB.
- SK1 is true on `s309_breakland_h6` and `s311_cyc3_perpair_h8`, which calibrates the mutant.
- SU is false on every one.

### Pushes owed (SK, CycleClose)

- **Height.** H 10 (`planted 10 4 3 10 3`) and H 12 (`planted 12 4 4 6 3`).
- **Width.** `planted 8 7 11 8 3`, |L| ≤ 40.
- **N.** `Nge 3`, `Nge 4`.
- **Sink size and cycle length.** |S| ≥ 4, atom cycles of length ≥ 4. This dimension has not been reached; it needs
  more colours.
- **Second, independent encoding.** One-hot, in the style of `cyc_probe.py`.

## 10. Already failed (do not repeat)

Per frontier §4 and §2:
- Located D_p families: Dj, DpL, DpUp, DpT, PairSelfLoc (`s308_pairselfloc_h8`), the located union
  (`s308_locunion_h8`), JoinDp (`s309_joindp_h8`), BreakLand (`s309_breakland_h6`).
- Per-pair CornerDp (`s309_percornerdp_h5`).
- hint, DpL, DpUp and PairSelfLoc in W⁺ (`s309_*`).
- Per-pair UHB (UP, 19/30 H 6).
- TwoCycle at the join (`s311_twocycle_join_h8`).
- 3-cycle per-pair closure (`s311_cyc3_perpair_h8`).
- μ-adjacent pair family and extremal pair measures [samples].

New in this brief:
- **NStep**: one K-step around a bad pair inside a sink is not closed. The defect sits two K-steps away, on λ(3) in the
  sink 2→4→5→3→2 (`cex/cex_nstep_h6.json`).
- **MaxSumAll** as a descent order (`cex/cex_maxsumall_h8.json`).

The two-step neighbourhood holds on 1251/1251 samples. It is a longer window of the same located shape, and I do not
propose it.

## 11. Hard constraints

- Every statement fails once R₂ tightness is dropped.
- In W the only gap from W0 is D_p, failing at exactly one PJ.
- §310 profile: hint's proof uses a(⊥) = ⊥, NoFix, CG at the bad colours, and Tb at colours below frontier corners.
  Unboundedness is inert.
- A1 adds: universality is consumed only inside K(c₀).
- Sharpness, branch g: the top-layer statements fail there. I did not check whether this affects sinks; the models
  reached here have N = 2 (234 SAT models) or N = 3 (17).
- Lean's setting is finite *height* (`NoChain α (H+1)`), not finite cardinality (C6).
- Design rule (§308): D_p at a PJ chosen globally. The sink is that choice.

## 12. Formalization order

1. Install `SinkHint.lean` (imports `Mordor.FrontierWalk`; add `import Mordor.SinkHint` to `Mordor.lean`). It compiles
   as is.
2. `sink_has_bad`: by_contra on `certAtom_of_closedHint`.
3. `certAtom_of_sinkClose` (conditional lemma).
   - SinkClose is a hypothesis, stated for **minimal** nonempty forward-closed colour sets. These are the sink
     components, and they exist given `[Finite α]` or a finite colour set.
   - The frontier condition is in the index form of `FrontierWalk.lean`.
   - The contradiction comes from `land_not_le`.
4. Only after an independent second encoding of SK: CycleSwitch for k = 2 (§311's per-pair 2-cycle), then k = 3.

No sorry, no new axioms.

Process record:
- The first r1 attempt crashed on its first SAT replay: the check caught SB as "no sink with a bad pair". The cause was
  an encoding bug: two roots were allowed, which lets S exceed a sink. It is fixed by an at-most-one-root constraint.
  The void logs are kept in `runs/void/`.
- No run hit its CPU cap. All runs finished within the 590 s cap per part.

## 13. Expected report (worker)

One verdict per programme, from the section 6 taxonomy:

| programme | expected verdict and ladder update |
|---|---|
| A1 / P2 | `normal form` [P], with the ladder update CertAtom ⟸ ClosedHint ⟸ hint |
| Lead SinkClose | `provisional` → push (§9) in an independent encoding; then a direct round on SinkWalk |
| P3 CycleClose | `provisional`, cycle length 3 only |
| NStep | `refuted` (bank both cex) |
| MaxSumAll | `refuted` (bank) |

## 14. Frontier corrections

- **C1 (misplaced rung).** "UnivCol ⟹ CertAtom (certAtom_of_colourUniv + pls_W0)" uses universality only on
  K(c₀) ∪ {c₀}. The correct rung is ClosedHint (`certAtom_of_closedHint` [P, this brief]). The ONLY OPEN STATEMENT moves
  from hint to ClosedHint, i.e. "every sink of K contains a bad pair" is impossible in W0 ∧ NoFix.
- **C2 (pure-atom regime).** hint *always* fails there: a constant μ ≡ e would give μ(e) = e, against CG. So "hint fails
  ⟺ μ non-constant" is vacuous, and "hint there ⟺ AtomCycle" means "the regime is empty in W0 ∧ NoFix". Sinks there
  are the μ-cycles, ClosedHint also fails, and AtomCycle = SinkClose on pure-atom sinks.
- **C3 (missing from the ladder and buckets).** The §311 results appear only as narrative:
  - the pure-atom reduction [paper];
  - the 2-cycle per-pair closure [one encoding, provisional].

  Neither is on the §2 ladder, and the second is missing from the Unverified bucket. Place both under SinkClose (§6).
- **C4 (UC encodings).** "UC: TWO encodings … H 6–12": the brief encoding ran at H 6–8 only, so two-encoding agreement
  holds at H 6–8.
- **C5 (room vector).** Add the colour-digraph dimensions:
  - sink size |S|;
  - atom-cycle length (all C3 models at H ≤ 8 have length 3);
  - number of sinks with a bad pair (≤ 1 in all 1251 samples).
- **C6 (finiteness).** §1 says "L finite (`NoChain α (H+1)`)". NoChain bounds chain length, not cardinality (GroundCut
  `def NoChain`). Statements that need a sink component (a minimal forward-closed set) need `[Finite α]` or a finite
  colour set in Lean. `certAtom_of_closedHint` itself needs neither.
- **C7 (stale signature).** §4's "Failure signature" paragraph is from §285–§291. The current signature (located D_p
  families, per-pair closures) lives only in §2 bullets. Replace it with §4 of this brief.
- **C8 (anatomy).** Replace "violator on the walk 230/237" (§310) with the complete W anatomy of A2: λ(Helly colour) of
  a bad-pair-free sink (SU, exact theorem check), or inside the bad-pair sink's frontier union (SK).
- **C9 (process).** The frontier says testers are run "with that cwd" (experiments/amalgamation). uc_probe and
  cyc_probe write JSON dumps into cwd, so a briefer following the note writes into the frozen checkout. State: run from a
  scratch dir with PYTHONPATH set.
