# Brief run 25: hint. Outside briefer, frontier-only

## Repository and pinned commit

- Repository: `/home/user/mordor`, commit `44c1260` (HEAD). Read-only for this brief: no file in the checkout was
  changed, and no git command that changes state was run.
- Frontier file read: `amr_run33/frontier.md`. Every item used below was checked against the source at `44c1260`:
  - `docs/rounds/26-v3.7.md` §34.3z³⁰⁴–³⁰⁸ (and §300, §302 for PairSelf, BD and BreakCornerSelf);
  - `lean/Mordor/{PLSTrap,NoTriangle,KSelf,SelfLand,ThinColour,PairTrap}.lean`;
  - `experiments/amalgamation/{hint_probe,planted_lat,bank}.py`;
  - `bank/index.json`, `bank/INDEX.md`, `bank/s30[238]_*.json`, `direct308/*.json`.
- Everything this brief wrote is under
  `/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run34/brief/`:
  - `brief.md`, this file;
  - `PairMeet.lean` and its compile log `lean_pairmeet.txt`;
  - `probes/`, the testers and the replay scripts;
  - `runs/`, the run logs `run*.txt` and every SAT model, in `bp_<column>_<corpus>.json`;
  - `cex/`, the smallest refuting models, each with its statement and room coordinates.

## Mission

Instead of fixing in advance where the single Tb defect may sit, generate the D_p family from the descents that the
hint-failing configuration itself walks, taken over **all** hint-failing pairs at once, and prove that this walk
cannot avoid the defect.

## 1. Frontier (what this brief uses)

**Definitions.**
- L is a finite lattice and F : L → L → L is monotone in both arguments. φ = F(⊥, ·). Z = {y : φ(y) = ⊥}. h is the
  height.
- Row x's descent is ⊤, F(x,⊤), F(x,F(x,⊤)), … Its landing λ(x) is the first element of height ≤ 2 on it, at index
  i(x).
- A colour is an atom c ∈ Z with c = φ(w) for some w. A pair-join (PJ) is a height-2 element of Z above two colours.
  K(x) is the set of colours below λ(x).
- **D_p at m** means λ(m) ≰ m. This is the descent form of Tb at a height-2 row. It is strictly weaker than Tb there
  (frontier correction C1).
- **W** (`hint_probe.py`, §308):
  - a(⊥) = ⊥, ZT, n1, h(⊤) ≥ 3;
  - the colours are unbounded in Z, and some PJ exists;
  - colour rows land, with Tb and ColourGain (CG);
  - PJ rows land;
  - NoFix;
  - nothing else: no D_p anywhere, and no landing or Tb at the other rows of Z.
- **W⁺** (new here) is W plus three things:
  - every row of Z lands;
  - Tb holds at every row of Z except ⊥ and the PJ rows;
  - CG holds at every landing row of Z that is not a PJ.

  Every one of these holds in W0 ∧ NoFix (`ta_iff_lands`, `tb_of_tight`, `colourGain`). W's branch conditions (some
  PJ; colours unbounded) cover all of W0 ∧ NoFix by `certAtom_of_thin` and `certAtom_of_boundedAtoms`. So
  W0 ∧ NoFix ⊆ W⁺ ⊆ W. In words, W⁺ is W0 ∧ NoFix with only Tb (and CG) at the PJ rows removed.
- **hint** (the hypothesis of `certAtom_of_hint`): any two colour rows' landings share a colour.
- **hint-failing pair**: colours c, c′ with K(c) ∩ K(c′) = ∅.

**Established and reused** (all Lean, standard axioms):
- `certAtom_of_hint` and `pls_W0`, built from `plsTrap`, `first_high_step` and `exists_leave` (PLSTrap.lean);
- `noTriangle`, `helly_landings` and `sharedAtom` (NoTriangle.lean);
- `colourStair` (its hypothesis `hnb` is D1), `land_capture` and `shadow_start` (ThinColour.lean);
- `selfLand`, `crossAtom`, `twoSelf_absurd` and `selfPair` (SelfLand.lean); `kSelf` (KSelf.lean);
- `colourGain`, `certAtom_of_topRow`, `certAtom_of_boundedAtoms` and `pairStair` (PairTrap.lean);
- `certAtom_of_thin` (ThinColour.lean);
- `land_not_le`, `tb_of_tight` and `ta_iff_lands` (section `Landing`, LateParent.lean).

**Open target.** CertAtom in W0, which is now exactly **hint in W0 ∧ NoFix** (contradiction mode).

**Failure signature (recomputed).** Every refuted route fixes a family of rows in advance and imposes W0's missing
hypothesis there. The family is fixed by its relation to ⊥, to an extremal index, to the colour-row landings, or (new
here) to a lattice join of those landings. Every model has exactly one Tb defect, a self-landing pair-join, and that
defect moves to a row outside the family as soon as height gives it room.

Three new facts sharpen the signature:
- **The other W0 hypotheses are inert for hint.** Every W0 hypothesis except Tb at the PJ rows can be added (W⁺), and
  hint fails on exactly the lattices where it fails in W: 20/30 at H 6. It still fails at H 8 (k 3 and k 4).
- **JoinDp is refuted.** JoinDp takes D_p at every PJ below J, the join of all colour-row landings. It is a collective
  family, not tied to any one landing. It holds 0/30 at H 6 and is refuted at H 8: 4/15, smallest |L| 26.
- **BreakLand is refuted.** BreakLand takes D_p at the landing of every break corner: a staircase corner in Z
  carrying a colour below λ(y) and one not. This is a superset of `colourStair`'s boundary breaks, so the
  boundary-only form is refuted too. It held on 300 of 300 stored models, but it is refuted by exact search at H 6
  (|L| 18) and at H 8. Samples are not evidence.

## 2. Ladder audit

| # | Item | Finding |
|---|---|---|
| A1 | hint vs PairMeetZ | **Normal form, proved here in Lean.** `certAtom_of_pairMeet` (`PairMeet.lean`, standard axioms): in W0, if any two colour-row landings share an **atom of Z** (not necessarily a colour), then CertAtom. The proof runs through `colourGain` (equal landings, or a landing that is an atom), `sharedAtom` (two distinct height-2 landings), and then `certAtom_of_hint`. The converse is immediate. So hint ⟺ PairMeetZ in W0 ∧ NoFix. The target no longer mentions φ-values. Equivalently, hint fails ⟺ two colour-row landings with no common atom of Z. On all 240 stored hint-failing models the two landings even meet in ⊥ (replay, samples). |
| A2 | What hint's proof must use | **Sharpened design rule.** W⁺ ∧ (hint fails) has models: 20/30 at H 6, 14/15 at H 8 k 3, 8/10 at H 8 k 4. In every model the W0 violations are confined to PJ rows: exactly one D_p violator, a self-landing PJ. In 25 of the 127 W⁺ models (all W⁺ columns), 1–2 further PJ rows fail full Tb while their descent form holds. So a proof of hint needs Tb (D_p) at PJ rows, and nothing else that W0 offers off the PJ rows helps. The located families give the same counts in W⁺ as in W: DpL 20/30 and DpUp 20/30 at H 6; PairSelfLoc 0/30 at H 6 but 4/10 at H 8 k 4 (in W it is 9/15 at H 8 k 3 and 4/10 at H 8 k 4). |
| A3 | PLS | `pls_W0` uses D_p at one **located** PJ, m = λ(c₀) (`land_not_le` at that row). So PLS is a DpL use. This is consistent: PLS is a lemma about a configuration that already contains a self-colour, and hint is not. |
| A4 | PairSelf (§300) | `new conjecture, pushed`. It gets new room in \|C(m)\| at H 8: 0/30 at planted H 6 k 3, 0/15 at H 8 k 3, 0/10 at H 8 k 4 (exact). PairSelf ⟹ CertAtom directly, without hint. hint is the contradiction-mode piece of the same picture: PairSelf-for-hint (W + D_p at every PJ + hint fails = ∅) is implied by PairSelf and by the lead. |
| A5 | "hint fails in W 28/33" vs §308's 20/30 | Different corpora. Run 2 reproduces 20/30 on §308's corpus `planted 6 5 3 30 3`. The W clauses there were copied from `hint_probe.py`, so this is **not** an independent encoding. |
| A6 | Disguised target? | hint is not the target restated in any relaxed world. It fails in W⁺ ⊋ W0 ∧ NoFix, and the world it needs (W + D_p at every PJ) is empty (PairSelf). The lead below sits strictly between the two: it is weaker than PairSelf-for-hint, and stronger than the per-pair forms refuted here. |

## 3. Reuse

- `colourStair` (ThinColour.lean) is the walk.
  - The staircase corners are D(j, k) = (F x)^[j] ⊤ ⊓ (F y)^[k] ⊤.
  - The boundary is κ(l), the first low k in column l.
  - At the boundary corner A = D(l+1, κ(l+1)), the boundary value φ(B) ≤ A, where B = D(l+1, κ(l+1)−1) is high.
  - `hnb` is used only at corners A ∈ Z carrying two colours (a **break**: one colour below λ(y), one not).
  - Corners outside Z are handled by `land_capture`.
- `first_high_step`, `exists_leave` and the (Y)/(D) two-meet argument of `plsTrap`: meet a descent with a high element
  of another row's descent; ZT kills φ at the last high meet.
- `crossAtom` and `kSelf`/`twoSelf_absurd`. The smallest W⁺ counterexample (`cex/hint_wplus_h6_min.json`, |L| 16) is
  a `twoSelf_absurd` configuration: colours 1 and 3 both land at 6 = 1 ⊔ 3. Its hint-failing pair (2, 4) lands at the
  atoms 1 and 3. The defect 6 is the corner 12 ⊓ 11 of that pair's staircase.
- `helly_landings` (pairwise ⟹ common colour) and `certAtom_of_pairMeet` (A1).

## 4. Lead programme: UnionCornerDp (UC)

**Candidate lemma (conjectural).** Let F be in W. For a hint-failing pair (c, c′), call its **staircase corners** the
meets u_j ⊓ v_k of its descent elements, where u_j = (F c)^[j] ⊤ for j ≤ i(c) and v_k = (F c′)^[k] ⊤ for k ≤ i(c′).
Suppose every pair-join that is a staircase corner of **some** hint-failing pair satisfies λ(m) ≰ m. Then no
hint-failing pair exists, so hint holds.

Contrapositive: whenever hint fails in W, some pair-join on some hint-failing pair's staircase self-lands.

**Conditional payoff (proof).** Assume W0 and ¬CertAtom.
- If no element of Z lies above two distinct colours, `certAtom_of_thin` gives CertAtom.
- If the colours are bounded in Z, `certAtom_of_boundedAtoms` gives CertAtom.
- Otherwise every clause of W holds. Colour rows land and PJ rows land (`ta_iff_lands`), colour rows have Tb
  (`tb_of_tight`) and CG (`colourGain`), and NoFix holds.
- D_p holds at **every** height-2 row of Z (`land_not_le`), in particular at every staircase PJ corner.
- So UC gives hint, `certAtom_of_hint` gives CertAtom, and this contradicts the assumption. Hence UC ⟹ CertAtom.

**Placement.**
- UC ⟹ (hint in W0 ∧ NoFix) ⟺ PairMeetZ ⟹ CertAtom.
- PairSelf-for-hint ⟸ UC ⟸ (nothing on file).
- UC strictly strengthens the refuted per-pair CornerDp: per-pair is a smaller hypothesis family with the same
  conclusion.
- UC's family contains the break corners. So BreakCornerSelf (refuted, brief302) is a sub-family relative, and BA
  below is that relative's D_p form.

**Testability:** finitely refutable.

**Hypothesis world:** W ∧ (hint fails). It has models on every corpus run (V0 column), on branches a, b and g, with
N 2–4. It is not vacuous. The W⁺ version is the column `PC`.

**Counterexample anatomy:** a W model with a hint-failing pair whose unique self-landing PJ lies on **no**
hint-failing pair's staircase.
- The violator must not be a meet of descent elements of any hint-failing pair. This needs at least 3 colours and
  2 PJs (one on the staircases with D_p, the violator off them).
- Per-pair failures occur already at |L| 15, H 5 (`cex/percornerdp_min.json`). Union failures would need two or
  more hint-failing pairs, each with all its staircase PJ corners non-self-landing.
- Room dimensions: H (staircase length, and so the number of corners), |C(m)| (planted k), width (the number of
  off-staircase PJs), N.
- Located families first failed at H 8 (|L| 26–38). The smallest coordinates for UC are unknown.

**Mode:** signature inversion, partial. The family is generated by the hint-failing configuration's own descents (the
walk `colourStair` makes), and taken over all hint-failing pairs together. The violator for one pair may sit on
another pair's staircase: on 87 of 240 stored models it is not on every bad pair's staircase.

**Limit:** this is still a family fixed before the defect is located. By the signature, it should be expected to
fail once room grows (H 10+, width M 6–7, exact N), unless the walk really captures the defect. It gives hint only. It
does not give PairSelf.

**Decisive open step: UnionClosure.** In W0 ∧ NoFix, let (c, c′) be hint-failing, and let A = w ⊔ e be a break of its
staircase (`colourStair` contrapositive, proved). The step must turn the D_p failure of row A into either a
hint-failing pair whose staircase has a self-landing PJ corner, or a smaller instance.
- Tools on file:
  - D_p at A gives a high r ≥ A on row A's descent with F(A, r) ≱ A.
  - When A is on the descent of one of its own colours q (as in PLS, where A = λ(q)), `crossAtom` from q gives a
    cross atom τ = φ(X) ≤ A below F(A, r).
  - In general, the (Y)/(D) meets of `plsTrap`, taken against the two staircase descents, are the available tools.
- From there the step needs one of the two outcomes above. Neither is shown here.
- **The order is not known.** Samples rule out the obvious descent orders. The extremal pair, taken by
  i(c) + i(c′) min or max, by max i, by min i, or by the sum of the landing heights, fails to host the violator on
  19–99 of 408 stored models (`probes/pairmeasure.py`, samples only).
- So the step is either a non-extremal closure argument (the union of corners is closed under break → cross atom →
  new hint-failing pair), or it needs an order not on file. Name it before proving.

**Status:** `provisional`, one encoding (this brief's; the W clauses are copied from `hint_probe.py`). Report lines are
in §6.

## 5. Other programmes

### P2: PairSelf, the global route to CertAtom (avoids hint)

- **Candidate** (§300, unchanged): W + D_p at every PJ has no model.
- **Payoff:** CertAtom directly (§300; `certAtom_of_thin`, `certAtom_of_boundedAtoms`, `land_not_le`).
- **Placement:** above UC (PairSelf ⟹ PairSelf-for-hint).
- **Testability:** finitely refutable. The world W has models; PairSelf is a statement about W + D_p.
- **Anatomy:** a W model with no self-landing PJ.
- **New evidence here:**
  - 0/30 at planted H 6 k 3, 0/15 at H 8 k 3, 0/10 at H 8 k 4 (column PS);
  - the calibrated mutant PairSelfLoc (M2) is SAT 9/15 and 4/10 at H 8;
  - so planted |C(m)| = 4 at H 8 is a **new pushed dimension** (§300 had tall and closure corpora only).
- **Limit:** its open steps are D1/D3 of §300 (D2′ is proved, `selfPair`).
- **Mode:** signature inversion: a set shown nonempty (some self-landing PJ) in place of a named member. Unlike hint,
  PairSelf needs no contradiction-mode relaxation, because its world W is nonempty.
- **Decisive step:** the D1 break analysis of the lead, run in world mode (no hint failure assumed). Untested in this
  brief.

### P3: Normal forms. PairMeetZ (proved) and the W⁺ boundary (refutations banked)

- `certAtom_of_pairMeet` (`PairMeet.lean`, compiled against the scratch copy of `lean/` at 44c1260; `#print axioms`
  gives propext, Classical.choice and Quot.sound).
  - Ladder line: hint ⟺ PairMeetZ (W0 ∧ NoFix).
  - Its value is that the remaining target is a statement about **meets of landings**: no two colour-row landings
    meet in ⊥ (and, when one landing is in Z, in no atom of Z).
- W⁺ is the exact relaxation for hint. The refuted statements are listed under "Already failed".
- **Verdict sought:** `normal form` for A1, and a ladder update for A2: "a proof of hint must use Tb/D_p at PJ rows;
  Ta, Tb and CG at every other row of Z are inert".

## 6. Probe scripts and report lines

**Tester `probes/brief_probe.py`.** One CaDiCaL instance per lattice. The columns are solved under assumption
literals.
- The W clauses are copied from `hint_probe.py`: one-hot monotone rows of height ≤ 2, high rows the constant ⊤,
  descent iterates, landing variables, colours, PJs, unbounded, NoFix, colour-row Tb/CG/landing, PJ-row landing.
- Each column adds guarded clauses:
  - **"hint fails"** = selector over colour pairs with no common colour below both landings (`RB` exact);
  - **D_p at m** = units ¬λ(m) = p for every p ≤ m, guarded;
  - **PS**: D_p at every PJ;
  - **JD**: upper-bound variables ub(e), meaning "e is above every colour-row landing". A forced variable bJ(m) holds
    unless some e with m ≰ e is an upper bound; D_p is applied where bJ(m) ∧ PJ(m);
  - **UC**:
    - pre(x, j) is forced when desc_0 … desc_{j−1} are all high;
    - inD(x, z) is forced when z = desc_j with pre(x, j);
    - cor(c, c′, z) is forced for z = x ⊓ y with inD(c, x), inD(c′, y);
    - bad(c, c′) is forced unless some colour lies below both landings (`both` variables imply col ∧ RB ∧ RB);
    - D_p applies where bad ∧ cor ∧ PJ;
  - **BL / BA**: brk(z) is forced when z is a corner in Z of a bad pair, carrying atoms w ≠ w′ that are colours with
    RB(y, w) ∧ ¬RB(y, w′), in either orientation.
    - BL: brk(A) ∧ λ(A) = p ∈ Z, h(p) = 2 ⟹ λ(p) ≰ p.
    - BA: D_p at A.
  - **W⁺** = guarded landing of every Z row, Tb at non-PJ Z rows other than ⊥, and CG at non-PJ landing Z rows.
- Every definition variable is only **forced true** by its condition, so the solver can never escape a hypothesis.
  Every SAT model is replayed by an independent checker (`replay`, copied into `probes/rep.py`) from the definitions:
  monotonicity, every W clause, and the column's own statement. Each SAT model is dumped to
  `runs/bp_<column>_<corpus>.json`.
- The tester prints each column's quantifier and SAT meaning, and per-lattice, per-column times.

**Runs (the budget is 5 exact runs; run 1 hit the 590 s cap and was returned).**

| run | corpus | columns | status |
|---|---|---|---|
| 1 | `file` s308_pairselfloc_h8 + s308_locunion_h8 (H 8) | all v1 | lattice 1 done (n 26); stopped at the cap on lattice 2; no dump (returned to budget; its JD/PH SATs are re-found and kept in runs 3/5) |
| 2 | `planted 6 5 3 30 3` (H 6, k 3) | V0 M1 M2 JD PV PH UC PS | complete, 88 s |
| 3 | `planted 8 5 5 15 3` (H 8, k 3) | same | complete, 2499 s |
| 4 | `planted 6 5 3 30 3` (H 6, k 3) | PV PH PL PUp PU PJ PC (W⁺ columns) | complete, 98 s |
| 5 | `planted 8 4 7 10 4` (H 8, k 4) | V0 M1 M2 PH PU UC PS | complete, 642 s |
| 6 | `file runs/corpus_bl.json` = the lattices of every V0-SAT model of runs 2, 3 (its first 4 lattices; run 3 was still going), 5, plus the two s308 bank lattices (20 at H 6, 13 at H 8); on the other lattices W ∧ hint fails has no model | V0 BA BL | complete, 345 s: V0 33/33, BA 32/33, BL 13/33 (H 6: 5/20; H 8: 8/13) |

**Process notes.**
- **Tester versions.** Runs 2 and 3 ran `probes/brief_probe_v1.py`. Run 1 ran the same file without per-column
  timing and incremental dumps. Runs 4 and 5 ran `probes/brief_probe_v2.py`, which adds the W⁺ columns. Run 6 ran
  `probes/brief_probe.py`, which adds BL/BA. Later versions only add guarded clauses and columns: the clauses of
  earlier columns are unchanged.
- **Overwritten models.** Run 4 overwrote run 2's dump files `bp_PV_planted_6_5_3_30_3.json` and
  `bp_PH_planted_6_5_3_30_3.json`: same corpus, same columns, same counts (26/30, 20/30). The kept models are
  run 4's. Run 2's PV/PH models were replayed when found but are not kept.
- **Run 1.** Its SAT models (on the s308_pairselfloc lattice) were not dumped.

**Report lines.** The room coordinates reached in every line are planted k = |C(m)| and H. On the H 8 corpora the
width (largest rank level) is 4–9. N is read off the models: 2–4. Counts are lattices with a model / lattices run.

```
UC (UnionCornerDp) | planted 6 5 3 30 3 (exact) | per lattice ∃F: SAT = W + hint fails + D_p at every PJ corner of
  every hint-failing staircase has a model (UC fails)
  room: H 6, k 3 | anatomy needs: violator off every bad staircase (unknown smallest; located families: H 8)
  hypothesis models 20/30 (branches a 6, b 10, g 4) | UC failures 0/30 | mutant M1 = DpL (refuted relative) 20/30;
  mutant BA = D_p at break corners (refuted relative, sub-family) SAT on 19 of the 20 hypothesis lattices (run 6)
  -> provisional at H 6
UC | planted 8 5 5 15 3 (exact) | same quantifier
  room: H 8, k 3 | hypothesis models 14/15 (branches a 6, b 4, g 4) | UC failures 0/15 | mutants: M1 14/15,
  M2 (PairSelfLoc, the §308 refuted relative; §308 also had 9/15 here) 9/15, BA SAT on 4 of 4 H 8 k 3 lattices run 6
  reached (BA has branch-g models at H 6 and H 8) -> provisional
UC | planted 8 4 7 10 4 (exact) | same quantifier
  room: H 8, k 4 (one step above k 3) | hypothesis models 8/10 (a 2, b 3, g 3) | UC failures 0/10 |
  mutants M1 8/10, M2 4/10, BA SAT on every hypothesis lattice of this corpus that run 6 reached
  -> provisional; pushes owed: H 10 (and H 12), width M 6–7, exact N, a second encoding
UC in W+ (PC) | planted 6 5 3 30 3 (exact) | SAT = W+ + hint fails + UC has a model | 0/30; PH (hint fails in W+) 20/30
  -> provisional at H 6 only

JoinDp (JD) | planted 6 5 3 30 3 (exact) | SAT = W + D_p at every PJ below the join J of all colour-row landings has a
  model | 0/30 (M1 20/30, M2 0/30) -> silent at H 6
JoinDp | planted 8 5 5 15 3 (exact) | same | 4/15 (branches a 2, b 2). Smallest model, |L| 26, branch b, N 2
  (cex/joindp_h8_min.json): λ(3) = λ(4) = 2 and λ(2) = 4, so J = 2 ⊔ 4 = 8 is a PJ satisfying D_p; the violator 6 is
  a staircase corner not below J. A second model, |L| 38: J = 1 ⊔ 3 joins the atom landings λ(1) = λ(2) = 3, λ(3) = 1
  -> REFUTED
JoinDp in W+ (PJ) | planted 6 5 3 30 3 (exact) | 0/30 -> silent (H 6 hides it)

BreakLand (BL) | runs/corpus_bl.json (exact; H 6 and H 8 lattices where W + hint fails has models) | SAT = W + hint
  fails + D_p at λ(A) for every break A has a model | 5/20 at H 6, 8/13 at H 8 (mutant BA 19/20, 13/13); smallest |L| 18, H 6, branch b
  (cex/breakland_min.json: the only break 6 = 2 ⊔ 4 lands at the atom 1; the violator is λ(2) = 5 = 1 ⊔ 2)
  -> REFUTED (it had held on 300/300 stored models: samples only)
hint in W+ (PH) | planted 6 5 3 30 3 / 8 5 5 15 3 / 8 4 7 10 4 (exact) | SAT = W+ and hint fails | 20/30, 14/15, 8/10
  (vacuity PV 26/30 at H 6) -> REFUTED (cex/hint_wplus_h6_min.json |L| 16; cex/hint_wplus_h8_min.json |L| 23)
DpL / DpUp in W+ (PL / PUp) | planted 6 5 3 30 3 | SAT = W+ + hint fails + DpL (DpUp) | 20/30 and 20/30 -> REFUTED
PairSelfLoc in W+ (PU) | planted 6 5 3 30 3 / 8 4 7 10 4 | SAT = W+ + DpL + DpUp | 0/30, 4/10 -> REFUTED at H 8
  (cex/pairselfloc_wplus_h8_min.json |L| 24)
per-pair CornerDp | stored W models (replay of models found by search; samples-level count) | SAT = a hint-failing
  pair whose staircase PJ corners all satisfy D_p | 87/240 stored; on the run dumps: 2 of the V0 models of run 3, 1 of
  run 5, 16 of the BA models of run 6 -> REFUTED (cex/percornerdp_min.json |L| 15, H 5, branch a)
PairSelf (PS) | planted 6 5 3 30 3 / 8 5 5 15 3 / 8 4 7 10 4 (exact) | SAT = W + D_p at every PJ has a model | 0/30,
  0/15, 0/10 | mutant M2 (PairSelfLoc) 0/30, 9/15, 4/10 -> pushed further in |C(m)| (k 4) at H 8; silent at
  H 6 (mutant has no model there)
```

**Replay-only probes (samples only; used to choose candidates, never as evidence).** Each script takes model dumps as
arguments: `probes/anat.py`, `anat2.py`, `selectors.py`, `tpoint.py`, `jhigh.py`, `corner.py`, `breaks.py`, `famsize.py`,
`pjmap.py`, `brk.py`, `borbit.py` and `pairmeasure.py`.
- `selectors.py`: global index selectors (max or min landing index, max basin, max \|C(m)\|) fail to contain the
  violator on 16–48 of 267 stored models.
- `borbit.py`: "the violator is on the μ-orbit of a break" fails on 3 of 397.

## 7. Pushes owed

- **UC:**
  - H 10 and H 12 (`planted 10 4 3 10 3`, `planted 12 4 4 6 3`);
  - width M 6–7;
  - exact N (E-flags);
  - k 5;
  - the W⁺ column (PC) at H 8;
  - a second, independent encoding (mandatory: this brief's W is a copy of `hint_probe.py`'s).
  - Runtime warning: UC's UNSAT proofs cost up to 1026 s on |L| 38.
- **PairSelf:** H 10–14 on planted corpora with k ≥ 4.

## 8. Already failed (do not repeat)

- **Located D_p families (§308)**: Dj, DpL, DpUp, DpT, PairSelfLoc and their union; refuted at H 6 or H 8.
- **New here:**
  - **JoinDp**: D_p below the join of all colour-row landings; holds at H 6, refuted at H 8.
  - **BreakLand**: D_p at the landing of every break; refuted at H 6 and H 8.
  - **Per-pair CornerDp** and its min-index form (stored models).
  - **hint in W⁺**: all of W0 ∧ NoFix except Tb at PJ rows.
  - **DpL, DpUp and PairSelfLoc in W⁺**: the W⁺ structure does not rescue a located family.
- **Earlier**: BreakCornerSelf and BD (brief302/cex), NSL, PairLocal, ⊥-anchored and orbit routes, index-extremal
  routes (MaxIdx, MaxIdx2), and the frontier's §4 list.

## 9. Hard constraints

- **Sharpness boundary.** hint fails in W⁺ (the only D_p violation is one self-landing PJ). W + D_p at every PJ is
  empty (PairSelf, pushed). A programme must tell these two apart; UC does so on every corpus run.
- **Design rule (sharpened).** A proof of hint must use Tb/D_p at PJ rows. Landing, Tb and CG at every other row of Z
  are inert for hint (A2).
- PLS used D_p only at the located PJ λ(c₀), which is fine for PLS but not for hint.
- No sorry, no new axioms. Solver output is not proof. Samples are not evidence.

## 10. Formalization order

1. `certAtom_of_pairMeet` (done here; the worker re-compiles it in the repository and checks `#print axioms`).
2. The UC payoff, `certAtom_of_unionCorner`: W0 + UC as a hypothesis ⟹ CertAtom. This is a wrapper around
   `certAtom_of_hint`, `land_not_le`, `colourGain`, `certAtom_of_thin` and `certAtom_of_boundedAtoms`.
3. The break lemma, `breakExists`, as a Lean statement: the contrapositive of `colourStair` for a hint-failing colour
   pair gives a boundary corner A ∈ Z with colours w ≤ λ(c′), φ(B) ≰ λ(c′). This is the input of UnionClosure.
4. UnionClosure, once its order or closure argument is named.

## 11. Expected report

One verdict per programme:
- **Lead UC:** provisional → pushed, or refuted (bank the model with its coordinates).
- **P2 PairSelf:** pushed further, or refuted.
- **P3:** normal form (A1), and a ladder update for A2.

Each verdict also gives:
- the ladder line;
- the independent-encoding counts beside the counts above.

## 12. Frontier corrections

- **C1. "D_p (equivalently Tb at height-2 rows of Z)" is wrong.** D_p is the descent form: Tb at m implies D_p at m,
  but not conversely. On 87 of 267 stored W models a non-violator PJ row fails full Tb while D_p holds there
  (e.g. s308_locunion row 8: λ(8) = 11 ≰ 8, with a Tb violation at column 14). Write "D_p (the descent form of Tb at
  height-2 rows)".
- **C2. "In every W model the unique D_p violator is a self-landing pair-join" is true but incomplete.** Replay
  confirms one violator in all 267 stored models, and in all new models. But 243/267 stored W models also have
  non-landing rows of Z (Ta failures at non-colour atoms and non-PJ M2 rows), which W allows. Add: in **W⁺** (every
  Z row lands; Tb and CG at every non-PJ row) the same holds, with the same counts at H 6. The remaining W0 violations
  are all at PJ rows: the defect, plus full-Tb failures with D_p intact at 1–2 further PJ rows in 25 of 127 W⁺ models.
  The defect is the only W0 violation that matters for hint (A2).
- **C3. Ladder line to add:** `hint ⟺ PairMeetZ` (W0 ∧ NoFix) [P certAtom_of_pairMeet, this brief, to be installed].
- **C4. Refuted routes to add:**
  - JoinDp: holds at H 6 (0/30), refuted at H 8 (4/15; smallest |L| 26, width 5, N 2, branch b);
    `cex/joindp_h8_min.json`.
  - BreakLand: refuted at H 6, |L| 18, branch b (`cex/breakland_min.json`), and at H 8.
  - Per-pair CornerDp: |L| 15, H 5, branch a (`cex/percornerdp_min.json`).
  - hint in W⁺: |L| 16 at H 6 and |L| 23 at H 8.
  - DpL and DpUp in W⁺: |L| 16.
  - PairSelfLoc in W⁺: |L| 24 at H 8 k 4.
  - All of these are to be banked with `bank.py coords`.
- **C5. PairSelf's room vector:** add planted |C(m)| = 4 at H 8 (0/10; mutant PairSelfLoc 4/10), and planted k 3 at
  H 6 and H 8 (0/30, 0/15; mutant 0/30, 9/15).
- **C6. Set-aside vs current world.** §8 ("relaxing Tb at the height-2 rows (W0♭): set aside … contradiction-mode
  worlds must survive N2/DMax") and §9 ("In W0♭ its NoFix models all have a witness; not a useful relaxation") are in
  tension with W being the working world since §300. W ⊇ W⁺, and W⁺ ⊆ W0♭: W⁺ drops Tb only at PJ rows.
  - State explicitly that W and W⁺ are W0♭-type relaxations, kept for hint because their models' witness is located:
    exactly one self-landing PJ.
  - State also whether W and W⁺ survive N2/DMax. This brief did not check it.
- **C7. Room vector and corpora (§10).** Add the `planted H M SEED CNT k` corpora, and the measured cost: the UC/PS
  columns take up to 1026 s per lattice at |L| 38, H 8.
- **C8. Definition of "colour".** §1 of the frontier should define a colour as "an atom of Z that is a φ-value",
  because the Lean `hint` statement requires both F ⊥ u = ⊥ and ∃ w, F ⊥ w = u. A1 shows that, for hint, the
  φ-value part can be dropped.
