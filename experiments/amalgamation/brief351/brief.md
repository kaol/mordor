# Brief run 40 (outside briefer), kaol/mordor @ fad9cc7

All paths below are relative to `/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run75/brief/`
unless they start with `lean/` or `experiments/` (then: the repository at /home/user/mordor, read-only, fad9cc7).

## Repository, pin

/home/user/mordor at fad9cc7 (HEAD), read-only; nothing in it was changed. Lean was built in the scratch copy
`scratchpad/leanw` (Lean 4.28.0). Probes ran with cwd `work/`.

## Mission

Do not cut below one w, and do not name a certifying row. Use the target row's own cell as the trap condition.
The §347–§350 traps carry a meet with a chosen bound, `λ ⊓ Φ_q(⊤) ≤ q`, which is a cut at `w = Φ_q(⊤)`. The own cell
`q ≤ F(q, λ)` does the same work with no bound.

## Frontier (used; checked at source)

- World W(k): `⊤ ∉ R_{k+1}`, `R_{k+1}` tight (every z ∈ R_{k+1} has h z ≤ k+1), `R_k` not tight, plus DiagFree(k). On-time
  q: q ∈ R_k, h q = k. `λ_k q` = the first element of height ≤ k+1 on row q's descent from ⊤. `Φ_q(y) = ⨆_{r ⋖ q} F(r, y)`
  (`phiK`, PhiBase.lean).
- Open target **ResGood(k)**, k ≥ 2 (frontier §0): some on-time q ∈ R_k is good. Equivalent forms: BackGood1 for all
  maps (`backGood1_all_of_diagFree`), and CellK (`isGood_iff_cellK`).
- `good_of_phiCert`: PhiCert ⟹ ResGood. `lateCover_of_ohBelow` / `lateCover_le_four` and `envViol_goodK_ohBelow`
  (LateCover.lean). `trap_seqK`, `line_selfLand_seqK`, `tbK`, `landK`, `phiK_trap` (PhiBase.lean). `not_good_of_ahead`
  (LateParent.lean). `diagGood_of_ohBelow`, `ohAt_lt_four` (FeederStage.lean). `phiFix_of_cellExit` (PhiBase.lean,
  needs a full base). `backGood1_one_all` (EnvViolProof.lean). `good_of_phiTransfer`, `good_restrict_phi`
  (LevelKTransfer.lean).
- Ladder before this brief (frontier §2): PhiCert [O, power in 2 encodings]; **CellFix [O, power in 1 encoding]**; "ResGood ∧
  CellFix ⟹ PhiCert" on paper only.

## Ladder audit (main result; all of it is in Lean, file `CellExit40.lean`, axioms propext, Classical.choice and Quot.sound only, no sorry)

1. **The own cell replaces the meet condition in the trap.** In `trap_seqK` the hypothesis `l ⊓ Φ_q(⊤) ≤ q` is used once,
   to get `Φ_q(y) ≤ q` at a column `y ≥ l` where `F(q, y) < l`. If instead `q ≤ F(q, l)`, then `F(q, y) ≥ F(q, l) ≥ q`
   (as `y ≥ l`). So `q ≤ F(q, y) < l` with `h l = k+1 = h q + 1` forces `F(q, y) = q`, and `tbK` forbids that at
   `h y ≥ k+2`. Lean: `trap_seqK_cell`, `line_selfLand_seqK_cell`. This is a copy of the source proofs with that
   one step changed.
2. **`landExit_of_ownCell`** (W(k): `⊤ ∉ R_{k+1}`, `R_{k+1}` tight; neither DiagFree nor OHAt is used). Let q be on time
   with its own cell `q ≤ F(q, λ)` at its first landing λ. Then `λ ≠ q` (else the step into λ is a lower cell of row q
   at a column of height ≥ k+2, against `tbK`), `h λ = k+1`, and **λ ∉ R_k**. For the last: if λ ∈ R_k, row λ lands
   (`landK`), and by the cell trap it lands first at λ. Then λ is good and ahead, against `not_good_of_ahead`.
   - `cellExit_world`: **CellExit(k)** holds: `F(q, λ) = q ⟹ λ ∉ R_k`.
   - `isGood_iff_exitCell`: **ExitCell normal form.** On-time q is good ⟺ its first landing λ exits R_k and
     `q ≤ F(q, λ)`.
3. **`phiFix_of_gap_ohBelow` (PhiGap).** Given `h q = k`, `q ≤ l`, `Φ_q(l) ≤ q`, `l ∉ R_k` and OHAt below k, we get
   `Φ_q(l) = q`. This is the step of `lateCover_of_ohBelow` without the landing configuration. As a consequence,
   `phiFix_of_cellExit_ohBelow` drops the full-base hypothesis of `phiFix_of_cellExit`.
4. **CellFix is a theorem.** `cellFix_of_cellExit_ohBelow` and `cellFix_world_ohBelow` give it given OHAt below k;
   `cellFix_world_le_four` gives it unconditionally for k ≤ 4.
5. **PhiCert ⟺ ResGood.** `phiCert_of_resGood_cellFix` is the Lean form of the paper step "ResGood ∧ CellFix ⟹
   PhiCert". A good on-time q has `q ≤ F(q, λ) ≤ λ` with `h λ ≤ k+1`, so `F(q, λ) ∈ {q, λ}`. The value q makes q
   Φ-fixed by CellFix; the value λ is a rise `q < λ ≤ a q`. Then `phiCert_of_resGood_ohBelow` and
   `phiCert_of_resGood_le_four` follow. **PhiCert is therefore ResGood restated (unconditionally for k ≤ 4)**, and
   every programme "for PhiCert" or "for CellFix" is now either settled or a restatement of ResGood.

What is still open is ResGood itself. Its sharpest form here is **ExitCell(k)**: some on-time q ∈ R_k has a first
landing λ ∉ R_k with `q ≤ F(q, λ)`. The new fact is that the exit is free (item 2). The cell is the content.

## Reuse

`trap_seqK`, `line_selfLand_seqK`, `phiK_trap`, `tbK`, `landK`, `cellK_of_good`, `isGood_of_landCell` (DiagBackGood.lean),
`isGood_iff_cellK`, `not_good_of_ahead`, `rowIter_succ_le`, `iter_antitone_of_le`, `eq_of_le_of_height_ge`,
`mem_succ_of_cell` (OrbitHeight.lean), `diagGood_of_ohBelow`, `ohAt_lt_four`, `exists_covBy_of_lt'`, `le_phiK`,
`phiK_le_row`, `le_a` (Derived.lean). For the collapse programme: `backGood1_one_all`, `not_good_of_ahead`,
`good_of_phiTransfer`, `aGood_restrict`.

## Lead programme: the own-cell trap (direction (c): CellFix directly, with no cut)

- **Candidate (as proposed):** CellExit(k). In W(k), every on-time q ∈ R_k whose first landing λ has `F(q, λ) = q` has
  λ ∉ R_k.
- **Conditional payoff, proved:** CellExit ⟹ CellFix (with OHAt below k; for k ≤ 4 unconditionally) ⟹ (with ResGood)
  PhiCert. All of these are in Lean (items 3–5).
- **Status:** the candidate itself is **proved** (`cellExit_world`), and so is its strengthening `landExit_of_ownCell`.
  The exact run (run 5) found no failure, consistent with the proof.
- **Placement:** CellExit and CellFix are theorems. ExitCell ⟺ ResGood ⟺ PhiCert (k ≤ 4) ⟺ CellK.
- **Testability:** finitely refutable as stated. It is now a theorem, so further runs are consistency checks only.
- **Hypothesis world:** W(k) (no DiagFree needed for CellExit). Hypothesis models exist on 40/40 corpus lattices
  (column CC).
- **Counterexample anatomy (before the proof):** an on-time cell landing λ ∈ R_k of height k+1 covering q. The proof
  shows that row λ would then land first at itself.
- **Mode:** ladder audit plus signature inversion: the cut/meet bound `w = Φ_q(⊤)` is removed and the cell is the trap.
- **Limit:** it does not produce the cell. ResGood = ExitCell still needs an on-time q with `q ≤ F(q, λ_q)`.
- **Decisive open step (named): CellProduction.** In W(k) ∧ DiagFree(k), produce an on-time q with
  `q ≤ F(q, λ_q)`. Equivalently, by item 2, produce one at an exiting landing.
  The cell trap gives a new necessary condition to aim at. For a good q, every landing row x ∈ R_k with x ≥ q lands
  first at λ_q (`line_selfLand_seqK_cell` applied to row q). Consequence (paper): **CommonLanding** — if two rows
  x, x' ∈ R_k above an on-time q land first at different points, then q is bad. This is a finitely testable filter on
  the candidates for q, and it was not probed here (budget spent).

## Other programmes

**B. Collapse at q (direction (a)): quotient to the interval above q.**
- *Candidate.* M_q = {⊥} ∪ ↑q, a complete sublattice for q ≠ ⊥. Let ρ(v) = v if q ≤ v and ⊥ otherwise. Define
  G(⊥, y) = ρΦ_q(y) and G(x, y) = ρF(x, y) for x ≥ q. G is monotone (asserted on every model in run 1).
  CollapseExists(k): some on-time q has CW(q) := ⊤ ∉ R^G_2 and R^G_2 tight (M_q-height ≤ 2).
- *Conditional payoff (paper):* CW(q) ⟹ q good. `backGood1_one_all` on (M_q, G) gives a G-good g ∈ R^G_1 with
  M_q-height ≥ 1. With R^G_1 tight the only candidate is the unique atom q (`not_good_of_ahead`). G-goodness of q ≥ q
  lifts to F, because row q of G is row q of F on ↑q and the descent stays in ↑q.
- *Which W0 ∧ n1 hypotheses the new map gets:* M_q has a single atom, so the bounded-atom / N = 1 part of level 1 is
  automatic. The many-atom difficulty is removed, and with it the reason level 1 was hard.
- *Status: conditional lemma (paper) + existence REFUTED.* In run 1, CW ⟹ good and CW ⟹ PhiCert-witness held on
  630/630 q (samples). No q has CW on 217/847 stored residue models. The smallest of these is identical to the banked
  **s346_phifix_h6** (|L| 18, H 6, width 5, k 2), copied with coordinates into `cex/b40_collapseExists_k2_h6.json`.
  It was replayed by a second, own stage code in run 4.
- *Variants, same verdict:*
  - The rounded collapse G = F ∨ q on [q, ⊤] gives exactly the same q as CW (630 = 630).
  - Pair collapse M = {⊥} ∪ [q, w], G(x, y) = ρ(F(x, y) ⊓ w), with side conditions q ≤ w, h w ≥ k+2, Φ_q(⊤) ≤ w,
    F(q, w) ≤ w. PW(q, w) ⟹ q good on paper, adding `good_of_phiTransfer` for the descent above w. Existence fails on
    135/847 models, including the same bank model.
  - Recursing on M_q at a higher level j ≥ 2 is no help: the lifted good element has h ≥ k+1, so it is ahead
    (`not_good_of_ahead`) and outside the target.
- *Global collapse (one base point for all of R_{k−1}): blocked.* The base row must lie below every on-time row, so its
  CertAtom output is Ψ(λ_c) = c for one monotone Ψ. The choice Ψ = ρ∘b is CKl, which is refuted (s345_ckl_h8).
  More generally, MeetCert (some on-time c with ⨅_{q on-time} F(q, λ_c) ≥ c), a necessary condition for any such
  collapse, fails on 601/847 stored models (samples).

**C. Virtual top row J (level-k JLand; directions (b) and (d)).** `J_S(y) = ⨆_{x ∈ S} F(x, y)` for S = the on-time
elements, the elements of R_k of height ≥ k, or all of R_k. The idea was to raise every non-base row to J so that the
on-time rows share one landing p.
- *Payoff (paper, checked on samples):* if J lands at p and some on-time q has Φ_q(p) = q, then q is a PhiCert witness
  (320/320).
- *Status: refuted on samples; unverified and unbanked.* For S = on-time, J lands on only 360/847 models
  (J(⊤) = ⊤ on 246). Where it lands, JPhi fails on 40/360 models. The models were not extracted. The worker should
  re-find one with an independent encoding before banking it.

**D. Envelope raise of the non-base rows (direction (b)): collapses onto the cut route.** The §350 anatomy (frontier §0)
puts the blockers of every candidate w at base rows: ⊥ in 41 cases and R_1 in 75, against 30 cases blocked by
R_k \ R_{k−1} alone. A raise of the non-base rows leaves those blockers in place.

## Probe scripts (budget: 5 runs, all spent; run 5 was the lead run and the only exact one)

- `probes/explore1.py` (run 1, **samples only**). Loads every model JSON under experiments/amalgamation with sets, F
  and k ≥ 2 (973 models), keeps those in W(k) ∧ DiagFree (847: k=2 585, k=3 230, k=4 32), and computes per on-time
  q: goodness, rise, λ_q, cell, Φ_q(λ_q), Φ_q(⊤), and the plain collapse CW(q) by brute-force stages (ivl.stagesOf on
  the sub-domain, monotonicity of G asserted).
- `probes/explore2.py` (run 2, samples). Rounded collapse, the W01 split, and ZT(q) (Z_q = {y ≥ q : Φ_q(y) ≱ q} all of
  height ≤ k+1). It writes the smallest models with no CW / RCW / ZT q.
- `probes/explore3.py` (run 3, samples). Pair collapse PW(q, w) over all admissible w.
- `probes/explore4.py` (run 4, samples, plus replay). Part A: J_S landing, JPhi, JCell, MeetCert. Part B: an
  independent re-computation of stages (least-fixed-point stage operator written from the definition, not ivl) on the
  three found models. It confirms W(2), DiagFree(2), and that CollapseExists, RCollapseExists and
  PairCollapseExists are all false.
- `probes/cx7.py` (run 5, **exact**, built by `probes/mkcx7.py` + `probes/mkcx7b.py` from a copy of
  experiments/amalgamation/direct350/pc6.py; each anchor is asserted to match exactly once). Same one-hot base
  (amalg_sat.Enc, landing LAND via the descent, Φ_q by a join chain). Columns, each SAT = a W(k) ∧ DiagFree(k) model
  with:
  - **CX:** an on-time q ∈ R_k with F(q, λ_q) = q and λ_q ∈ R_k. SAT refutes CellExit.
  - **CXm:** mutant. The hypothesis F(q, λ) = q is weakened to Φ_q(λ) ≤ q, with λ ∈ R_k. Φ_q ≤ F(q, ·), so this is
    the smallest weakening. SAT refutes the mutant.
  - **PG:** an on-time q with q ≤ λ_q, λ_q ∉ R_k and Φ_q(λ_q) < q. Expected UNSAT by PhiGap.
  - **CC:** the vacuity column, an on-time q with F(q, λ_q) = q.

  Every SAT model is replayed by brute force (ivl.stagesOf, with the world and DiagFree asserted). The CC replay also
  prints whether the cell's λ lies in R_k.
  Usage: `python3 probes/cx7.py k CX,CXm,PG CORPUS... [part i n]`.

## Report lines

Exact (run 5, `runs/run5_*.txt`):

```
CellExit (CX) | closure 6 12 9 8 (exact) | ∃ on-time cell F(q,λ)=q with λ ∈ R_k; SAT refutes
  |L| 18–29, H 5–6, width 5–11, k 2 | anatomy: cell landing λ ∈ R_k, h λ = k+1
  k=2: hyp models (CC) 8/8 | CX 0/8 | mutant CXm 8/8 -> provisional, then PROVED (cellExit_world)
CellExit (CX) | tall 8 4 1 8 (exact) | |L| 19–33, H 8, width 4–8, k 2 | 8/8 | 0/8 | 8/8 -> proved
CellExit (CX) | tall 8 6 1 8 (exact) | |L| 22–42, H 8, width 6–11, k 2 | 8/8 | 0/8 | 8/8 -> proved
CellExit (CX) | tall 10 4 1 8 (exact) | |L| 28–45, H 10, width 6–10, k 2 | 8/8 | 0/8 | 8/8 -> proved
CellExit (CX) | tall 9 4 1 8 (exact) | |L| 22–44, H 9, width 5–11, k 3 | 8/8 | 0/8 | 7/7 (CXm not run on #7, |L| 44,
  590 s cap) -> proved
PhiGap (PG) | the same five corpora (exact) | UNSAT 39/39 run (not run on k=3 #7) -> consistent with phiFix_of_gap_ohBelow
CC side output: in all 40 CC models the exhibited cell's landing lies outside R_k.
```

Samples (runs 1–4, `runs/run1_explore.txt` … `run4_explore.txt`; 847 stored W(k) ∧ DiagFree models, 4043 on-time q;
never evidence for "holds"):

```
CW(q) ⟹ q good | stored models (samples only) | 630/630 q; CW ⟹ PhiCert witness 630/630
CollapseExists | stored models (samples only) | false on 217/847 -> REFUTED (bank s346_phifix_h6; replayed twice)
RCollapseExists (F ∨ q) | same | same q-set as CW (630 = 630); false on 217/847 -> REFUTED (same model)
PW(q,w) ⟹ q good | same | 2192/2192 pairs (1562 with w ≠ ⊤); PairCollapseExists false on 135/847 -> REFUTED (same model)
ZTExists | same | false on 102/847 -> REFUTED (bank s346_violk_direct_h6 identical; cex/b40_ztExists_k2_h6.json)
J_on lands ⟹ JPhi | same | J lands 360/847; JPhi false 40/360 -> refuted (unverified, unbanked)
MeetCert | same | false 601/847 -> refuted (unverified, unbanked); blocks every base-below-all collapse
Cell landing exits (CellExit) | same | 499/499 cells exit -> bank replay passed (now a theorem)
Φ_q(λ_q) = q ⟹ λ_q ∉ R_k (PhiExit) | same | 760/760 -> now immediate from landExit_of_ownCell (Φ-fixed ⟹ own cell)
```

## Pushes owed

None for the lead, which is proved. If the worker wants a second encoding of the consistency check, re-run CX at k=4
(H 10) and at k=3 with H ≥ 10. CommonLanding (lead, decisive step) and CW_F(q) (programme B with base row F(q, ·)
instead of Φ_q, a variant not probed) still need a first probe.

## Already failed (do not repeat)

From the frontier: SelfDip, Dip ∨ Cut, CutTransfer without TopAbs, Rise ∨ Dip ∨ Cut, Rise ∨ Dip ∨ Φ-cut,
FullBaseExists, DGC, EDG, CKA, CKl, CKb, PreDiagCollapse (i), global roundings F ∨ ρ, top-anchored statements,
PhiCertB / PhiCertBr, PhiFix, ViolK_direct, BackGood(j, m ≥ 2).

New this round:
- CollapseExists, RCollapseExists and PairCollapseExists: per-q collapse to {⊥} ∪ ↑q or {⊥} ∪ [q, w] exists for some q
  (refuted by s346_phifix_h6).
- ZTExists.
- JLand(k) ⟹ JPhi (unbanked).
- MeetCert (unbanked).
- Any collapse with a single base row below all on-time rows: blocked by CKl and MeetCert.

## Hard constraints

- Frontier §7 still applies: no anchor at a top of R_k, and every transfer keeps R_{k+1} tight.
- New design rule (this brief): the exit of a good on-time q's landing is free (`landExit_of_ownCell`). A route that
  spends effort proving "λ ∉ R_k" or "Φ_q(λ) = q" proves nothing beyond ResGood. Only the cell q ≤ F(q, λ_q) carries
  content.
- New design rule: no stage-raising of the interval above q helps. A lifted good element above level 1 of M_q is ahead.

## Formalization order

1. Move `CellExit40.lean` into lean/Mordor (it imports Mordor.LevelKTransfer and Mordor.LateCover; 2 definitions and 14 theorems,
   all compiling against fad9cc7).
2. Programme B's conditional lemma: CW(q) ⟹ q good. Build {⊥} ∪ Ici q as a complete lattice, define G, and apply
   `backGood1_one_all`, `not_good_of_ahead` and the lift. Then PW(q, w) ⟹ q good with `good_of_phiTransfer`.
3. Nothing for programmes C and D.

## Expected report

- Lead: `proves` CellExit and CellFix (k ≤ 4; OHAt below k in general); `normal form` ExitCell ⟺ ResGood ⟺ PhiCert.
- B: `conditional lemma` (paper) + `refuted` existence (s346_phifix_h6).
- C: `refuted` (after the worker re-finds and banks a model).
- D: `collapses onto` the lower-cut route (§350).

## Frontier corrections

1. §2 and §0 (§346 bullet): "CellFix [O, power 1 enc]" → proved: `cellFix_world_le_four` (k ≤ 4) and
   `cellFix_world_ohBelow` (CellExit40.lean).
2. §0 (§346 bullet): "ResGood ∧ CellFix ⟹ PhiCert (paper), so PhiCert is ResGood restated if CellFix holds" → now
   unconditional for k ≤ 4 in Lean (`phiCert_of_resGood_le_four`). PhiCert is a RESTATEMENT of ResGood. The rung
   "PhiCert [O, power 2 enc]" should be merged into ResGood. NoCutPhiCert and the "Φ-cut passes ResGood down" line are
   ResGood statements.
3. `phiFix_of_cellExit` (PhiBase.lean) needs no full base: `phiFix_of_cellExit_ohBelow`. Its CellExit hypothesis is
   itself a theorem (`cellExit_world`).
4. §347 LateCover / LateCfg: the meet condition `λ ⊓ Φ_q(⊤) ≤ q` of `trap_seqK` / `line_selfLand_seqK` can be replaced
   by the own cell `q ≤ F(q, λ)` (`trap_seqK_cell`). The conclusion "λ ∉ R_k" of `lateCfg_not_mem` holds for every
   own-cell landing (`landExit_of_ownCell`).
5. Add the normal form `isGood_iff_exitCell` next to `isGood_iff_cellK`. Also: λ_q ≠ q for every on-time q ∈ R_k in
   W(k) (tbK). Landing at q itself is impossible, so `0 < i` and `h λ = k+1` in LateCfg are automatic for own cells.
6. Add to Refuted routes and the bank index: CollapseExists, RCollapseExists and PairCollapseExists (s346_phifix_h6,
   |L| 18, H 6, width 5, k 2), and ZTExists (s346_violk_direct_h6).
7. §0, §348 bullet: "Programme C (raise before cutting) not probed" → it collapses (programme D here). The §350
   blockers are base rows.
8. Level 1 vs level k: a per-q collapse uses only the single-atom (N = 1) part of level 1. Note this under Set-aside
   choices ("collapse to ↑q": its world is false on s346_phifix_h6).
9. Room vector: run 5 reached k=2 at H 5–10 (|L| ≤ 45, width ≤ 11) and k=3 at H 9 (|L| ≤ 44, width ≤ 11). No new
   dimension.
