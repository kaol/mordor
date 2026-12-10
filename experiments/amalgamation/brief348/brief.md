# Brief run 39: O2 at level k (outside briefer, frontier-only: ladder audit, then signature inversion)

## Repository, pinned commit
/home/user/mordor at 6471787 (HEAD at commission time; read-only). Lean checked in the scratch copy
`.../scratchpad/leanw` (Lean 4.28.0). All brief outputs live in `.../scratchpad/amr_run72/brief/`
(called BRIEF/ below).

## Mission
Stop naming the element that carries the certificate (a violator row, a cut, a landing). Split the residue world
by an invariant that every element either has or lacks: **some on-time row dips, or some cut restricts cleanly, or
there is no cut at all**. Then prove the no-cut world from the fact that every candidate cut fails.

## Frontier used (checked at source)
- Objects: L complete lattice, `NoChain α (H+1)`, F monotone in both arguments. `Rk F k` (Orbit.lean: `step`,
  `Rk_succ`, `Rk_down`; `Rk_mono` in Stable.lean). `a` = gfp of a row, `b` = lfp of a column (Derived.lean: `row_a`,
  `col_b`, `le_a`, `b_le`). `IsGood F p := p ≤ a F p ∨ ∃ i, (F p)^[i] ⊤ = p` (LateParent.lean).
  `phiK F q y = ⨆_{r ⋖ q} F r y` (PhiBase.lean). `succSet` (Normalize.lean). `restrictF F w` = `F x y ⊓ w` on
  `Set.Iic w` (IntervalCut.lean: `restrictF_coe`, `height_Iic`, `noChain_Iic`).
- W(k): ⊤ ∉ R_{k+1}, R_{k+1} tight (h ≤ k+1), R_k not tight. DiagFree(k): no r ∈ R_i, 1 ≤ i < k, h r ≥ i, with
  r ≤ F r r. On-time row: q ∈ R_k, h q = k, q ≠ ⊤. λ_q: first element of row q's descent from ⊤ with h ≤ k+1.
- ResGood(k): W(k) ∧ DiagFree(k) ⟹ some good g ∈ R_k, g ≠ ⊤, h g ≥ k. BackGood1 (all maps) ⟺ ResGood
  (`backGood1_all_of_diagFree`).
- Violator lemma: `envViol_goodK_ohBelow` (LateCover.lean): on-time q, R ⊆ R_k nonempty above q, w ≥ Φ_q(⊤),
  h y ≥ k+2, (⨅_{x∈R} sInf succSet F x y) ⊓ w ≤ q ⟹ IsGood F q (given OHAt below k; `lateCover_le_four` free for
  k ≤ 4). `envViol_config`: violation ⟹ good ∨ LateCfg (q lands first at λ, q < λ, h λ = k+1, λ ⊓ Φ_q(⊤) ≤ q).
- PhiCert(k): some on-time q rises or has Φ_q(λ_q) = q (`good_of_phiCert`); holds with power in two encodings
  (frontier §1). ResGood ∧ CellFix ⟹ PhiCert (paper).
- Open target as commissioned: O2 = produce a level-k violator in W(k) ∧ DiagFree(k) (or another ResGood
  certificate), via a level-k restriction induction.

## Ladder audit
1. **O2 on L has a normal form: SelfDip.** Dip(q): i ≥ 1, (F q)^[i] ⊤ high, λ = (F q)^[i+1] ⊤ first landing, and
   λ ⊓ Φ_q(⊤) ≤ q. PROVED (BRIEF/lean/Brief39.lean): `violator_of_dip` (dip is a violator with R = {q},
   w = Φ_q(⊤), y = (F q)^[i] ⊤), `good_of_dip` (dip ⟹ q good, OHAt below k), `good_of_dip_le_four` (k ≤ 4, no
   OHAt). Conversely `envViol_config` (Lean, existing) turns any violator at q into "q good" or LateCfg, whose
   meet clause is a dip at q. So "some on-time q carries a violator" sits between "some on-time q dips" and "some
   on-time q is good or dips"; the R, w, y of the violator are idle (R only needs landing rows, `hRk` is used only
   for landing). Brute force agrees: violator(q) ⟺ dip(q) on all 2837 (q, model) pairs of the stored dumps
   (samples only).
2. **SelfDip is REFUTED, exact, on every lattice of every corpus** (column NDIP: 40/40 lattices, k = 2 and 3,
   H 8–10; each model replayed by brute force for "no rise, no dip, and no violator at any on-time q" with R = all
   landing rows above q, any w ≥ Φ_q(⊤), any high y). So O2 asked *on L* is strictly stronger than ResGood and
   false. The banked `ViolK_direct` statement (brief346/work/bank.py) conjoined a full base. These models refute the
   version without it as well. A level-k violator can only come from a *changed map* (restriction or raise), never
   from F itself. O2 as written ("produce a violator") must be re-read as "produce a certificate that transfers".
3. **The restriction step is mostly proved.** `Rk_restrict_sub` (StageSub): if F x w ≤ w for all x ∈ R_m ∩ ↓w,
   then R^{F⊓w}_j ⊆ R_j for j ≤ m+1. Only the b-side uses the hypothesis: `a_restrict_le` gives a_w ≤ a
   unconditionally. `restrict_tight`, `restrict_top_not_mem`: the restriction inherits R_{k+1} tight and
   ⊤_w ∉ R^w_{k+1} when h w ≥ k+2. `aGood_restrict`: rises transfer. DiagFree is inherited (paper, one line:
   r ≤ F r r ⊓ w ⟹ r ≤ F r r, and R^w_i ⊆ R_i). The reverse inclusion R_j ∩ ↓w ⊆ R^w_j is never needed.
   Non-tightness of R^w_k is not inherited and must be part of the cut definition.
4. **"Dip ∨ Cut" (the level-k ReduceK) is REFUTED, exact** (column NCW: 39/40 lattices have a model with no rise,
   no dip and no cut). The no-cut world is the main case, not an edge case: like level 1 (`certAtom_of_noCut`), the
   induction needs a no-cut base.
5. Clauses of W(k) used. StageSub uses none. `restrict_tight` and `restrict_top_not_mem` use "R_{k+1} tight".
   `good_of_dip` uses "R_{k+1} tight" only (R_k ∋ q gives landing). Non-tightness of R_k and ⊤ ∉ R_{k+1} are used
   only to make the IH applicable, and the cut must supply them for the restriction (non-tightness by definition,
   ⊤_w ∉ by `restrict_top_not_mem`).

## Reuse
`envViol_goodK_ohBelow`, `envViol_goodK_lc`, `lateCover_le_four`, `envViol_config` (LateCover.lean);
`good_of_phiCert`, `good_of_superDesc`, `cellK_of_good`, `isGood_of_landCell`, `phiK` (PhiBase.lean);
`backGood1At_all_of_diagFree` (template for the height induction), `isGood_of_restr` (DiagBackGood.lean);
`restrictF`, `restrictF_coe`, `restrictF_iter`, `height_Iic`, `noChain_Iic`, `certAtom_of_noCut`,
`certAtom_of_reduceA_IH` (IntervalCut.lean); `not_good_of_ahead` (LateParent.lean); new:
BRIEF/lean/Brief39.lean.

## Lead programme: restriction induction with a no-cut PhiCert base (signature inversion)
- **Candidate NoCutPhiCert(k)** (conjectural): let k ≥ 2 and W(k) ∧ DiagFree(k). Suppose no on-time q rises or dips.
  Suppose also that **no cut exists**: no w ≠ ⊤ with h w ≥ k+2, F(x,w) ≤ w for every x ∈ R_k ∩ ↓w, and
  R^{F⊓w}_k containing an element of height ≥ k+1. Then some on-time q has Φ_q(λ_q) = q.
- **Conditional payoff** (ResGood(k) for all maps, by strong induction on h(⊤), from NoCutPhiCert + CutTransfer
  (programme B)). Take W(k) ∧ DiagFree(k). (i) Some on-time q rises: it is good. (ii) Some q dips: `good_of_dip`
  (Lean). (iii) A cut w exists: F_w = F ⊓ w on [⊥, w] has h(w) < h(⊤) and satisfies W(k) there:
  `restrict_tight` and `restrict_top_not_mem` (Lean), non-tight by the cut, DiagFree by inheritance. The IH gives
  an F_w-good g ∈ R^w_k, g ≠ w, h g ≥ k. Then g ∈ R_k (`Rk_restrict_sub`), g ≠ ⊤, and h g = k
  (`not_good_of_ahead` in the restriction). It is F-good by `aGood_restrict` (rise) or by CutTransfer (descent).
  (iv) No cut: NoCutPhiCert gives q with Φ_q(λ_q) = q, which is good by `good_of_phiCert`.
- **Placement**: PhiCert ⟹ NoCutPhiCert (trivial: same conclusion, extra hypotheses). NoCutPhiCert ∧ CutTransfer
  ∧ OHAt below k ⟹ ResGood(k) (above; steps (ii), (iii) in Lean except CutTransfer and the induction wrapper).
  NoCutPhiCert ⟸ ResGood ∧ CellFix (paper, via frontier). It is strictly between PhiCert and the target only if
  the no-cut hypothesis is used.
- **Testability**: finitely refutable. **Hypothesis world**: inhabited at 39/40 lattices (NCW). Not vacuous.
- **Counterexample anatomy**: a model with no rise, no dip, no cut and no Φ-fixed on-time row. The full-base
  variant (mutant) already fails at n = 19, H = 8, width 5, k = 2. The lead's anatomy is unknown, so every corpus
  dimension was pushed (H 8 → 9 → 10, width 4 → 13, |L| 19 → 49, k 2 → 3).
- **Probe status**: exact, five corpora, 0 lead failures. Calibrated mutant NoCutPhiCertB fails on 36/40 lattices.
  Bank replay: 5 banked no-cut models at k = 2, lead holds on all. Status: **provisional** (meets the evidence rule
  at k = 2, 3, H 8–10, width up to 13). Pushes owed: k = 4 (tall 10 4 at k = 4), H 11–12, width > 13, and a second
  encoding (pc3-style one-hot).
- **Anatomy observed (samples only, 14 stored no-cut, no-dip models)**: exactly one good on-time row q*, and it is
  Φ-fixed. Several other on-time rows share q*'s landing λ and have Φ_q(λ) = q* ≠ q. The certificate is the common
  Φ-image of a shared landing column, not a chosen row. (Idempotence of q ↦ Φ_q(λ_q) is refuted on samples, 48/412,
  so this is not a global map property.)
- **Mode**: signature inversion (no-cut world defined by every cut failing, the level-1 `certAtom_of_noCut` shape)
  plus ladder audit.
- **Limit**: PhiCert holds globally with power (frontier), so the zero lead failures are inherited from PhiCert.
  The run shows the world is inhabited and the mutant has power. It does not show that the no-cut hypothesis adds
  leverage. Since the no-cut world contains almost every lattice, without such leverage the verdict is
  `restatement` of PhiCert.
- **Decisive open step (named)**: **NoCutExtraction**: from "every w ≠ ⊤ with h w ≥ k+2 has some x ∈ R_k ∩ ↓w with
  F(x,w) ≰ w, or a tight R^{F⊓w}_k", produce an on-time q with Φ_q(λ_q) = q. Apply it at w = λ_q ∨ (a coatom
  chain above λ_q) for the rows sharing a landing: the failing x then lies in R_k with F(x,w) ≰ w, which is the
  level-k counterpart of the level-1 "every w above φ(⊤) is low".

## Other programmes
**A. SelfDip normal form (ladder audit).** Candidate: SelfDip (some on-time q rises or dips). Payoff: ResGood via
`good_of_dip` (PROVED). Placement: SelfDip ⟹ ViolK-on-L ⟹ ResGood, and ViolK-on-L ⟹ SelfDip ∨ ResGood
(`envViol_config`). Status: **normal form + refuted** (NDIP SAT 40/40 lattices, exact, banked). Ladder update:
the ViolK rung stays as a conditional lemma, with its existence hypothesis on L refuted. Mutant: not needed for a
refutation. Every model was replayed with the brute-force violator search.

**B. CutTransfer (descent goodness crosses a cut).** Candidate: w a cut (as above), g ∈ R^{F⊓w}_k on time with
(F_w g)^[i] w = g for some i ⟹ IsGood F g. Payoff: step (iii) of the lead. Proof sketch under **TopAbs**
(F g ⊤ ≤ w): `cellK_of_good` in the restriction gives a restricted landing v_i (h ≤ k+1) with g ≤ F g v_i. The
hcut hypothesis F g w ≤ w (g ∈ R_k by StageSub) makes v_{j+1} = F g v_j exactly. So s = (⊤, w, v_1, …) is a
super-descent (needs TopAbs at s_0 → s_1). If h v_i = k then v_i = g and g ≤ F g g (rise). Otherwise
`good_of_superDesc`. Testability: finitely refutable. Not exact-tested (budget). Samples only: at every stored
(model, w) with restricted W(k) and stage inclusion, every restricted good transfers (k2 866 cuts, k3 277, k4 44;
0 failures). Six cuts with restricted world but no inclusion fail transfer. Decisive open step: **drop TopAbs**.
Without it s_1 = w is not above F g ⊤. Either show F g ⊤ ≤ w is forced for g ∈ R^w_k on time (as `reflect_top`
does at level 1), or use the leak analysis of `reflect_of_leakStep` (ReflectTop.lean).

**C. Raise before cutting (direction (c), not probed).** Candidate: a level-k envelope raise G ≥ F that keeps every
row of R_{k−1} and raises the rows above via meets of envelopes over landing rows (the `envNv` shape). It
preserves R_j for j ≤ k, DiagFree and non-tightness, and turns a no-cut world into one with a cut. Status: needs
direct proof. It is the alternative to NoCutExtraction if that step is false. Decisive open step: monotonicity of
the raised rows and preservation of "R_{k+1} tight" (level-1 analogue `envN_hk2`).

## Probe scripts (all in BRIEF/probes; testers run with cwd BRIEF/runs)
- `rg6.py`: copy of direct347/rg5.py (ORDER encoding: P(x,y,u) ⟺ u ≤ F(x,y), exact a/b/stage encodings, descents
  order-encoded). sys.path made absolute; every patch anchor asserted to match once. New columns, each
  SAT = a W(k) ∧ DiagFree(k) model in which:
  - NDIP: no on-time q has Q(q,q) (rises) or a dip. The dip is forbidden for every first landing z (index i ≥ 1)
    and every w' with z ⊓ w' ≤ q via phiLE(q,w') ⟸ "F(r,⊤) ≤ w' for all r ⋖ q".
  - NCW: NDIP and, for every w ≠ ⊤ with h w ≥ k+2, not(hc(w) ∧ nt(w)). hc ⟸ ∀ x ≤ w, ¬(R_k(x) ∧ F(x,w) ≰ w).
    nt ⟸ some z ≤ w, h z ≥ k+1, in the restricted stage R^w_k. That stage is lower-bound encoded from restricted
    Q_w (post-fixed y ≤ w), N_w (pre-fixed x ≤ u with F(x,y) ⊓ w ≤ x) and stage rules. The lower-bound encoding
    is sound in both directions because the forbidding constraint is monotone.
  - NCP: NCW and no on-time q with Φ_q(λ_q) = q, encoded as "all F(r,λ) ≤ q and for no lower cover r' all
    F(r,λ) ≤ r'" (exact iff for AL).
  - NCPm (mutant): as NCP, forbidding only full-base Φ-fixed rows.
  Replay: every SAT model is checked by brute force (bf.py): stages, world, DiagFree, no rise/dip, no violator
  (brute-force violator search), no cut (actual F ⊓ w stages), no Φ-fixed row. Dumps are written as `rg5_*.json`
  (the tag prefix was not changed).
- `bf.py`: brute-force evaluator (Kleene a/b, stages, descents, λ, Φ, dip, violator, cuts, restrictions).
- `bank_nocut.py`, `bankreplay.py`: bank replays. `samples*.py`, `pifix.py`, `diag_*.py`: SAMPLES ONLY over stored
  dumps (anatomy, not evidence).

## Report lines
```
SelfDip (NDIP) | k2 tall 8 4 1 8 (exact) | SAT = no rise/dip/violator at any on-time q
  room: H 8, width 4–8, |L| 19–33 | anatomy: none needed (refutation)
  W(k): 8 models | candidate failures 8/8 -> refuted (banked b39_ndip_k2_h8_n19)
SelfDip (NDIP) | k2 tall 8 6, k2 tall 10 4, k3 tall 9 6, k3 tall 9 4 (exact) | failures 8/8 each -> refuted
  (k3 banked b39_ndip_k3_h9_n22)
Dip∨Cut (NCW) | five corpora (exact) | SAT = no rise, no dip, no cut
  failures 8/8, 8/8, 8/8 (k2: tall 8 4, 8 6, 10 4); 8/8 (k3 tall 9 6); 7/8 (k3 tall 9 4) -> refuted (banked b39_ncw_*)
NoCutPhiCert (NCP; lead) | k2 tall 8 4 1 8 (exact) | SAT = no-cut, no-dip world without a Φ-fixed on-time row
  room: H 8, width 4–8, |L| 19–33 | anatomy unknown
  no-cut world: hypothesis models 8 | lead failures 0 | mutant NoCutPhiCertB failures 8 -> provisional
NoCutPhiCert | k2 tall 8 6 1 8 (exact) | H 8, width 6–11, |L| 22–42 | models 8 | lead 0 | mutant 7 -> provisional
NoCutPhiCert | k2 tall 10 4 1 8 (exact) | H 10, width 6–10, |L| 28–45 | models 8 | lead 0 | mutant 6 -> provisional
NoCutPhiCert | k3 tall 9 6 1 8 (exact) | H 9, width 8–13, |L| 30–49 | models 8 | lead 0 | mutant 8 -> provisional
NoCutPhiCert | k3 tall 9 4 1 8 (exact) | H 9, width 5–11, |L| 22–44 | models 7 | lead 0 | mutant 7 -> provisional
NoCutPhiCert | bank replay (exact per model) | k2: 5 no-cut models, lead 0 failures, mutant 0 failures
CutTransfer | stored dumps (samples only) | 0 failures at 1187 restricted-world cuts with inclusion -> silent
```
Exact-run budget: 5 used (runs 1–5 above; a one-lattice smoke test of run 1 is included in run 1). The earlier
passes over stored dumps and the bank replays are labelled samples only or bank replay, and are not evidence.

## Already failed (do not repeat)
ViolK_direct and SelfDip on L (no violator at any on-time q, any R, w, y). Dip ∨ Cut (no-cut world inhabited).
Restriction with world but without stage inclusion (transfer fails, samples). Idempotence of q ↦ Φ_q(λ_q).
Full-base PhiCert in the no-cut world. Strong cuts F(w,⊤) ≤ w (absent in 15/17 banked k = 2 models). The frontier
list: roundings, top anchors, PhiCertB/Br, PhiFix, DGC, EDG, CKA, CKl, FullBaseExists.

## Hard constraints
Axioms: propext, Classical.choice, Quot.sound only (no `ohAt_lt_five`, no native_decide); no sorry. Use
`good_of_dip_le_four` for k ≤ 4, and `good_of_dip` with OHAt below k in general. Testers must never run with cwd in
the checkout. Sharpness: SelfDip and Dip ∨ Cut fail at H 8, width 5, n 19.

## Formalization order
1. Done here: `violator_of_dip`, `good_of_dip`, `good_of_dip_le_four`, `a_restrict_le`, `aGood_restrict`,
   `Rk_restrict_sub`, `restrict_tight`, `restrict_top_not_mem` (BRIEF/lean/Brief39.lean, axioms checked).
2. `diagFree_restrict` (inheritance), `restrict_nontight` from the cut definition.
3. CutTransfer under TopAbs (`good_of_superDesc` with s = (⊤, w, v_1, …)).
4. The induction wrapper `resGood_of_cut_or_noCutPhiCert` (copy `backGood1At_all_of_diagFree`).
5. NoCutExtraction (open).

## Expected report
One verdict per programme. Lead: provisional / restatement-of-PhiCert unless NoCutExtraction uses the no-cut
hypothesis. A: normal form + refuted. B: conditional lemma (under TopAbs) or open. C: open.

## Frontier corrections
1. O2 "the only open step" overstates it. A violator on L is refuted everywhere, not on 91/263 (NDIP 40/40 exact).
   With `envViol_config`, ViolK-on-L is SelfDip in other words. Record SelfDip as refuted and ViolK as a conditional
   lemma whose hypothesis must come from a changed map.
2. The refuted ViolK_direct conjoined a full base. The base-free version fails as well, on the same lattices.
3. The violator's R, w and y are idle: R = {q}, w = Φ_q(⊤), y = the last high descent element are the extreme
   choices (`violator_of_dip`).
4. O2's sample note "R^{F_w}_j ⊆ R_j fails on 1387 pairs" is about arbitrary w. Under F(x,w) ≤ w for x ∈ R_m ∩ ↓w
   the inclusion holds up to m+1 (`Rk_restrict_sub`, Lean). The reverse inclusion is irrelevant.
5. Add to the ladder: Dip ∨ Cut [R, b39_ncw_*]; NoCutPhiCert [provisional, one encoding, k 2–3, H 8–10, width ≤ 13];
   CutTransfer [open, samples only].
6. The level-1 dip analogue also fails on 15/61 banked W0 models, which is consistent with level 1 needing
   restriction. Note it beside EnvViolFix.
7. Bank the six files BRIEF/cex/b39_*.json (statement, coordinates and on-time anatomy in each).
