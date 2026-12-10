# Brief run 37 — BackGood1 / RestartGood above level 1 (frontier-only, ladder-audit first)

## Repository / pin
kaol/mordor at **d565c99** (`/home/user/mordor`, read-only; HEAD message "§34.3z³⁴³: CertAtom is a theorem"). Lean scratch
build `scratchpad/leanw` (synced to d565c99). Everything below cites source names; nothing here is in the repository.

Files of this brief (all under `scratchpad/amr_run68/brief/`):
- `DiagBackGood.lean` — **compiles against d565c99, no sorry, `#print axioms` = propext, Classical.choice, Quot.sound**
  (`cd leanw && lake env lean ../amr_run68/brief/DiagBackGood.lean`). 276 lines, 23 declarations.
- `probes/resgood.py` (the search tester), `probes/check.py` (independent definitional replay), `probes/replay.py` (bank
  replay), `probes/width.py` (corpus coordinates). `runs/` (raw outputs + SAT models), `cex/` (three counterexamples).

## Mission
Stop reading level k ≥ 2 through level-1 objects one stage at a time. **Carry level k down to level 1 wholesale by a
stage collapse that is a right inverse of the §34.3z²⁵⁷ stage lift, prove the transfer, and isolate the exact residue the
collapse cannot reach** — then attack only that residue.

## Frontier (checked at source)

**Definitions** (Lean names). L complete lattice, `NoChain α (H+1)`, h = `height H`. F monotone in both arguments.
a(x) = gfp F(x,·) (`a`), b(y) = lfp F(·,y) (`b`). R_0 = ↓⊥, R_{k+1} = `step F R_k` = ↓(R_k ∪ a(R_k) ∪ b⁻¹(R_k)) (`Rk`,
Orbit.lean). Stage k tight: ∀ z ∈ R_k, h(z) ≤ k. `IsGood F p` := p ≤ a(p) ∨ ∃ i, (F p)^[i] ⊤ = p (LateParent.lean:4712).
Diagonal: r ≤ F(r,r). Pre-diagonal: F(p,p) ≤ p.
- `BackGood1 F H` (LateParent.lean:5016): ∀ k, ⊤ ∉ R_{k+1} → R_{k+1} tight → ∃ g ∈ R_k, k ≤ h(g), g ≠ ⊤, IsGood g.
- `RestartGood F H` (4745): ∀ k, ⊤ ∉ R_{k+2} → R_{k+1} tight → R_k not tight → ∃ p ∈ R_{k+1}, h(p) = k+1, IsGood p.
- Chain to the top target: `restartGood_of_backGood1` → `topGood_of_restartGood` → `tightIC_of_restartGood` →
  `cutMaps_of_restartGood` (`CutMaps F`, Cut.lean) at edge-height ≤ H.

**Established, used here.** `certAtom_all`, `goodAtom1_all`, `backGood1_one_all` (EnvViolProof.lean; universe-polymorphic
in β : Type u — any interval subtype of α qualifies). `topGood_succ`, `descChain_of_good`, `good_of_descChain`,
`not_good_of_ahead`, `base_good_of_DL`, `dl_of_rowDesc`, `le_diag_of_a` (OrbitHeight.lean). **§34.3z¹⁵⁷ interval
machinery** (IntervalOrbit.lean, HeightInduction.lean): `restr`, `diagPostInv` ([m,⊤] is F-invariant when m ≤ F m m),
`Rk_restr` (r ∈ R_i ⟹ R^G_j ⊆ R_{i+j}), `restr_a_le`, `b_le_restr`, `chainTo_val_Icc`, `noChain_Icc_top`, `noChain_mono`.

**Exact open target (after this brief's Lean):** `ResGood` — BackGood1 at levels k ≥ 2 **on the diagonal-free residue with
R_k non-tight** (definition in the lead). Everything above it on the ladder follows in Lean.

## Ladder audit (re-derived from the cited lemmas; P = Lean at d565c99, B = Lean in this brief's DiagBackGood.lean,
paper = short derivation given, O = open, R = refuted)

| statement | status after `certAtom_all` | derivation |
|---|---|---|
| GoodAtom1, Cert1, CertAtom | **P** | `goodAtom1_all`, `cert1_of_certAtom`, `certAtom_all` |
| BackGood1 at k = 0 | **B** `backGood1At_zero` | ⊥ is good, ⊥ ≠ ⊤ from ⊤ ∉ R_1 |
| BackGood1 at k = 1 | **P** `backGood1_one_all` | |
| BackGood1 at k ≥ 2, R_k tight | **B** `topGood_of_backGood1_below` | free given BackGood1 at all levels < k (per-level copy of `topGood_of_restartGood`) |
| BackGood1 at k ≥ 2, a diagonal r ∈ R_i, i ≤ h(r), 1 ≤ i < k | **B** `backGood1At_of_diag` | interval collapse to level k − i (lead) |
| BackGood1 at k ≥ 2, residue | **O** = ResGood | the whole remaining content of BackGood1: `backGood1_all_of_diagFree` |
| RestartGood index 0 | vacuous | R_0 is always tight |
| RestartGood index 1 | **B** `restartGood_one_all` | `restartGoodAt_of_backGood1At` at k = 1 |
| RestartGood index k ≥ 2 | **O**, ⟸ BackGood1 at k (**B** `restartGoodAt_of_backGood1At`) | converse NOT known (correction 1) |
| Cut at edge-height ≤ H (`cutMaps_of_restartGood`) | **O**; ⟸ ResGood for all maps (**B** `cutMaps_all_of_diagFree`) | |
| TightIC at stage k ≤ 2 | paper (P-assemblable) | stage 2: R_1 tight → tower; else `restartGood_one_all`; `ic_of_good` |
| TightIC at k ≥ 3 | **O** (needs RestartGood at the last restart index ≥ 2) | |
| GoodBase(0) / GoodBase(1) | trivial / **B** `goodBase_one_all` | h(⊤) > 3 and R_2 tight ⇒ ⊤ ∉ R_2; `not_good_of_ahead` makes it on time |
| GoodBase(j ≥ 2) | **O**, ⟸ BackGood1 at j (**B** `goodBaseAt_of_backGood1At`) | GoodBase is BackGood1 minus the case h(⊤) = j + 2 |
| SingletonLower at index k ≤ 2 | paper | needs a good top of R_{k+1}; last restart index ≤ k − 1 ≤ 1 → `restartGood_one_all` + `topGood_succ` |
| SingletonLower at k ≥ 3 | **O** (reduces to RestartGood at index 2..k−1) | `singletonLower_of_restartGood` |
| MixedBase index 1 | paper | ⟸ BackGood1(1): `descChain_of_good` + `dl_of_rowDesc` give the DL pair |
| MixedBase index k ≥ 2 | **O**, ⟸ BackGood1 at k (same derivation), ⟹ RestartGood (`restartGood_of_mixedBase`) | |
| MinLevel(2, m) with R_2, R_3 tight | paper | `minLevel_of_goodBase` uses only its j = 1 instance = `goodBase_one_all` |
| MinLevelW at k ≥ 2 (R_{k+1} tight only) | **O**, moot (SingletonLower ⟸ RestartGood) | |
| FeedChain (k ≥ 2), bq, sublemma S | **O**, **moot** | names m′ as chain top; not implied by goodness; superseded by `singletonLower_of_restartGood` |
| EntryCert (§256, paper only) | O, moot | |
| D1, A3, DLGood, ExactlyOne (R_1 non-tight), DPartner, DepthExchange | O, **moot** | level-1 universal/uniqueness forms; their only payoff (GoodAtom1) is proved |
| **BackGood(j, m), m ≥ 2** (§257) | **R** — (1,2) H6, (1,3) H8, (2,2) H9; lifts to every j ≥ 1 by the stage lift | cex/ (this brief) |
| DiagTop (OrbitHeight.lean) | R at level 1 (§34.3z¹⁴⁰ residue) | — |
| **DiagTopK** (residue level 2 has an on-time-or-ahead diagonal element of R_k) | **R** (H8, \|L\| 19) | cex/b37_diagtopk_tall8_h8.json |
| **AheadGood** (residue, R_{k−1} non-tight: some e ∈ R_{k−1}, h(e) ≥ k, is good) | **R** by replay | cex/b37_backgood12_closure6_h6.json: R_1 ∋ 4, 6 (h = 2), both bad; the good elements 5, 7 of R_2 are new |

**Equivalence check.** ResGood (for all maps, all k ≥ 2) ⟺ BackGood1 (for all maps): one direction is restriction, the
other `backGood1_all_of_diagFree`. So ResGood is a **normal form** of the target (the diagonal case and the tight case are
removed by proof), not a new mechanism. CertAtomK (programme B) is strictly stronger than BackGood1 at its level
(`good_of_certAtomK`; its mutant with the base row frozen at ⊥ fails everywhere), so it is not a restatement.

## Reuse
`restr`, `diagPostInv`, `Rk_restr`, `restr_a_le`, `b_le_restr`, `chainTo_val_Icc`, `noChain_Icc_top`, `noChain_mono`,
`one_le_H_of_ne_bot`, `one_le_height_of_ne_bot` (IntervalOrbit / HeightInduction); `backGood1_one_all` (EnvViolProof);
`topGood_succ`, `not_good_of_ahead`, `base_good_of_DL`, `dl_of_rowDesc`, `rowIter_succ_le`, `eq_of_le_of_height_ge`,
`le_diag_of_a`, `restartGood_of_backGood1`, `cutMaps_of_restartGood` (LateParent); `mem_one_iff` (Normalize).

## Lead programme A — the diagonal stage collapse, and its residue

**Proved part (B, DiagBackGood.lean).** For r ≤ F(r,r) the restriction G = `restr (diagPostInv hd)` to [r, ⊤] has
R^G_j ⊆ R_{i+j} when r ∈ R_i (`Rk_restr`), h(r) + h_G(x) ≤ h(x) (`height_val_Icc`), the same row descents from ⊤ and
a_G ≤ a, so G-good ⟹ F-good (`isGood_of_restr`). Hence
- `backGood1At_of_diag`: r ∈ R_i, i ≤ h(r), r ≤ F r r, BackGood1 at level k for G ⟹ BackGood1 at level i + k for F.
- `backGood1At_of_diag_pred`: a diagonal r ∈ R_{k}, h(r) ≥ k ⟹ BackGood1 at level k + 1 outright (level-1 theorem in the
  interval).
- `backGood1At_all_of_diagFree` (strong induction on the level; base `backGood1_one_all`; tight levels by
  `topGood_of_backGood1_below`): BackGood1 for every map ⟸ ResGood; `cutMaps_all_of_diagFree`: Cut for every map ⟸ ResGood.
- In the residue: `a_bot_of_diagFree` (a(⊥) = ⊥, so R_1 = Z by `mem_one_iff`), `not_rise_of_diagFree` (no x ∈ R_i,
  i + 1 < k, i ≤ h(x), with x < a(x)). So every on-time good element of R_1..R_{k−2} is **descent-good and pre-diagonal**
  (F(p,p) ≤ F(p,c) = p, c the descent predecessor), never a-good.
- The stage lift L′ = 1 ⊕ L always puts the diagonal base ⊥_L into R′_1 (F′(⊥_L,⊥_L) = F(⊥,⊥) ≥ ⊥_L): lifted models
  leave the residue. The collapse is the lift's right inverse, and level-1 counterexamples cannot lift into the residue.

**Candidate (conjecture) ResGood(k).** For every complete lattice of height ≤ H, every monotone F and every k ≥ 2: if
⊤ ∉ R_{k+1}, R_{k+1} is tight, R_k is not tight, and `DiagFree F H k` (no r ∈ R_i with 1 ≤ i < k, i ≤ h(r),
r ≤ F(r,r)), then some g ∈ R_k with g ≠ ⊤ and h(g) ≥ k is good (by `not_good_of_ahead`, then h(g) = k).

**Conditional payoff (Lean, B):** ResGood ⟹ BackGood1 ⟹ RestartGood ⟹ CutMaps for every map
(`backGood1_all_of_diagFree`, `cutMaps_all_of_diagFree`).
**Placement:** ResGood ⟸ BackGood1 (restriction) and ⟸ CertAtomK (`good_of_certAtomK`); ResGood ⟹ BackGood1 globally.
**Testability:** finitely refutable (stage form). **Hypothesis world:** the residue; it has models on every corpus run
(vac 8/8, 8/8, 7/7, 8/8). Not vacuous. **Counterexample anatomy:** unknown; it must have a(⊥) = ⊥, no on-time diagonal in
R_1..R_{k−1}, R_k non-tight, and it cannot be a stage lift. **Mode:** set-aside reversal (§340 set aside upper intervals
[a, ⊤] with F ⊔ a; the *diagonal* upper interval needs no rounding, so its stages embed exactly) + signature inversion
(carry a whole level down instead of reading level k through one named base). **Limit:** the collapse needs a diagonal
base; DiagTopK is refuted, so it cannot be iterated at level k itself, and the residue is genuinely non-diagonal.

**Decisive open step (named): PreDiagCollapse.** In the residue the only on-time good bases below level k − 1 are
pre-diagonal descent-good p (F(p,c) = p, c ≥ p the descent predecessor). For such p ∈ R_i, i ≤ h(p), the rounded map
G = F ⊔ p on [p, ⊤] satisfies (paper, short): a_G(p) = p (the G-descent of row p from ⊤ equals the F-descent up to p,
then F(p,p) ⊔ p = p); R^G_1 = {y ≥ p : F(p,y) ≤ p} ⊆ R_{i+1}; b_G ≥ b; **G = F on [p,⊤] × [c,⊤]** (F(z,v) ≥ F(p,c) = p);
hence G-goodness reflects to F-goodness for every z ≥ c. Open: (i) R^G_2 ⊆ R_{i+2} (fails only through a_G(z) for
z ∈ R^G_1 whose F-descent drops below c), (ii) the good atom that `backGood1_one_all` returns for G can be taken ≥ c (or
reflects anyway). (i)+(ii) at i = k − 1 give ResGood(k) by the same transfer as `backGood1At_of_diag`.

**Evidence (exact, briefer's encoding only → `provisional`).** See report lines R1–R4: RG 0 failures on 31 residue
lattices (k = 2 at H 5–6, H 8, width ≤ 11; k = 3 at H 9); calibrated mutants: BG = BackGood one stage down (nearest
refuted relative, banked here) fails 3/8, 5/8, 8/8, 2/7; RGa (a-good only) fails 8/8, 8/8, 8/8, 7/7. Also RG on the
whole R_2-non-tight world (DiagFree dropped, = BackGood1(2)'s open case): 0/8 (R5).

## Programme B — route C at level k: the certificate CertAtomK

**Which level-1 lemma breaks, exactly.** Route C's objects are keyed to the single base row ⊥: `mem_one_iff` (R_1 = Z
needs R_0 = {⊥} and a(⊥) = ⊥), φ = F(⊥,·), ZT/Tb/Ta from R_2 tight at heights 1/2, `trap_seq` (hypotheses `hZT`, `hq :
height q = 1`, `hlφ : l ⊓ F ⊥ ⊤ ≤ q`), `envN` and `fixed_of_raise` (`G ⊥ = F ⊥`). In the level-k residue, a(⊥) = ⊥ still
holds (`a_bot_of_diagFree`) and R_1 = Z, but **(1)** the target lives at R_k, generated by many rows of R_{k−1}; **(2)** at
k = 2, Z = R_1 ⊆ R_3 has heights ≤ 3 and Tb at rows of Z only forbids lower cells at columns of height ≥ 4: ZT and Tb are
shifted one height, so `trap_seq`'s rigidity step (`eq_of_le_of_height_ge` between heights 1 and 2) is the first lemma
that fails; **(3)** the certifying base row is not ⊥: the mutant C2b (row ⊥) fails on every corpus.

**Candidate (conjecture) CertAtomK** (`CertAtomK`, B): at k ≥ 2, if ⊤ ∉ R_{k+1}, R_{k+1} tight and R_k not tight, some
q ∈ R_k with h(q) = k and some row r ∈ R_{k−1} with r ≤ q satisfy F(r, λ_k(q)) = q, where λ_k(q) is the first element
of height ≤ k + 1 on the row-q descent from ⊤ (`(F q)^[i] ⊤` with all earlier indices of height > k + 1).
At k = 1 with r = ⊥ this is `CertAtom`.
**Conditional payoff (Lean, B):** `isGood_of_landCell` (q ≤ F(q, λ) with λ on q's descent and R_{k+1} tight ⟹ q good:
`base_good_of_DL` if h(λ) = k + 1, else λ = q), `good_of_certAtomK`, `cutMaps_all_of_certAtomK` (CertAtomK on the
residue for all maps ⟹ Cut for all maps). **Placement:** CertAtomK ⟹ ResGood at its level; not implied by it.
**Testability:** finitely refutable. **World:** R_k non-tight (with or without DiagFree; both have models).
**Mode:** signature inversion (the certificate row is a *variable* of R_{k−1}, not the fixed ⊥). **Limit:** gives no
construction of r; the level-1 proof chose r = ⊥ for free. **Decisive open step: BaseRow** — choose r(q) ∈ R_{k−1} below
q from the stage history of q (q ≤ a(x), or b(y) ∈ R_{k−1} for some y ≥ q), and prove the height-shifted trap
(`trap_seq` with Z heights ≤ k + 1, Tb above k + 1) along that row.
**Evidence (exact, one encoding → provisional):** C2 0/8 (H8), 0/7 (k = 3, H9), 0/8 (width ≤ 11), 0/8 (DiagFree
dropped); mutant C2b 8/8, 7/7, 8/8, 8/8. Bank replay CK(2) 0/28, CK(3) 0/2.

## Programme C — induction on k through R_{k−1}: collapses onto the lead (negative results)

Candidate it needed: the step "goodness at R_{k−1} certified by the later tight stage R_{k+1}" = **BackGood(k−1, 2)**,
then pass it up through the non-tight R_k (`topGood_succ` unavailable; `good_of_coverDL` only for maximal covers).
**Refuted:** BackGood(1,2) (|L| 18, H 6, width 5, pattern R_0..R_4 = TnnTn, inside the residue), BackGood(1,3) (|L| 19,
H 8), BackGood(2,2) (|L| 29, H 9). Alternatives also dead: AheadGood (replay), DiagTopK (|L| 19, H 8). What survives
is Lean: tight levels are free given lower levels (`topGood_of_backGood1_below`). **Verdict suggested: `collapses onto
A`** (the only open induction case is the residue ResGood; no lower-stage goodness may be assumed there).
Hard constraint derived: **goodness cannot be certified backwards across a non-tight stage** — a proof of ResGood must
produce its good element in R_k itself from the tightness of R_{k+1} (in samples it is new in R_k \ R_{k−1}).

## Probe scripts (encoding in words)
`probes/resgood.py k CORPUS [part i n] [nodf] [cols …]` — one CaDiCaL encoding per lattice (`amalg_sat.Enc`: F one-hot
monotone, A = a(x) exact gfp, B = b(y) exact lfp, r[k][z] = z ∈ R_k), world clauses: ⊤ ∉ R_{k+1}; no z of height > k+1
in R_{k+1}; some z of height > k in R_k; DiagFree(k): for 1 ≤ i < k and every x ≠ ⊤ with h(x) ≥ i, x ∈ R_i ⟹ F(x,x) ∈
{v : x ≰ v} (flag `nodf` drops it). Row descents from ⊤ are unrolled H + 1 steps (one-hot per index). Columns are
selector-guarded clause groups solved one at a time: **vac** (world only); **RG** (every g ≠ ⊤, h(g) ≥ k: g ∈ R_k ⟹
not a(g) ≥ g and the descent never equals g) — SAT refutes ResGood; **RGa** mutant (only a-goodness forbidden);
**BG/BGa** the same at R_{k−1}, h ≥ k − 1 (BackGood(k−1, 2)); **DT** (no on-time-or-ahead diagonal in R_k); **C2**
(for all q with h(q) = k, rows r ≤ q, z of height ≤ k+1: ¬(q ∈ R_k ∧ r ∈ R_{k−1} ∧ z = λ_k(q) ∧ F(r,z) = q), λ via
"index i holds z, index i−1 holds a high element"); **C2b** the same with r = ⊥. Every SAT model is replayed with
`rstages.stages`/`a_of` and an explicit descent (assertion on mismatch). `probes/check.py` re-derives a model from
scratch (lattice, monotonicity, a, b, stages, heights, goodness) and evaluates BackGood1(k), BackGood(j,m), DiagFree,
RestartGood. `probes/replay.py` evaluates the same statements on every stored `{sets, F}` model.

## Report lines (5 exact runs; corpora `tight_probe.lattices`; width = exact largest antichain)

```
R1 closure 6 12 9 8 (exact), level 2 | |L| 18–29, H 5–6, width 5–11, residue
   ResGood: ∀ residue model ∃ good g∈R_2, h≥2 (SAT = refutes) | vac 8/8 | RG 0 | RGa (a-good only) 8 | BG (BackGood(1,2)) 3
   -> provisional (ResGood); BackGood(1,2) REFUTED (cex |L| 18, H 6)
R2 tall 8 4 1 8 (exact), level 2 | |L| 19–33, H 8, width 4–8, residue
   vac 8/8 | RG 0 | RGa 8 | BG 5 | DT 8 (DiagTopK REFUTED) | C2 0 | C2b (row ⊥) 8 -> ResGood, CertAtomK provisional
R3 tall 9 4 1 8 (exact), level 3 (one step above) | 7 of 8 lattices: |L| 22–34, H 9, width 5–9; #7 (|L| 44, width 11)
   stopped at the 590 s cap | vac 7/7 | RG 0 | RGa 7 | BG (BackGood(2,2)) 2 | C2 0 | C2b 7
   -> provisional; BackGood(2,2) REFUTED (|L| 29, H 9)
R4 tall 8 6 1 8 (exact), level 2, width push | |L| 22–42, H 8, width 6–11 | vac 8/8 | RG 0 | RGa 8 | BG 8 | C2 0 | C2b 8
R5 tall 8 4 1 8 (exact), level 2, DiagFree DROPPED (BackGood1(2)'s whole open case; sharpness of the residue)
   vac 8/8 | RG 0 | RGa 8 | C2 0 | C2b 8   (C2 does not need DiagFree on this corpus)
Bank replay (no search; 648 files: bank/, experiments/amalgamation/*.json, run-1 models): BackGood1(2) 0/206,
   BackGood1(3) 0/77, BackGood1(4) 0/5, ResGood(2) 0/28, ResGood(3) 0/2, CertAtomK(2) 0/28, CertAtomK(3) 0/2,
   RestartGood(1) 0/135, RestartGood(2) 0/12; BackGood(1,2) 4/206 failures — all four are this brief's run-1 models.
Stage patterns of vac models (samples only): k=2 nnT 14, TnT 2 (R_1 R_2 R_3); k=3 nnnT 4, TTnT 1, TnnT 1.
```
Power per branch: the BG relative fails on both k = 2 corpora with R_1 non-tight models; no branch was found where the
residue has models but neither mutant fails. Room not reached: H ≥ 10 at k = 2, width ≥ 10 at k = 3, k = 4, descent
length as its own dimension (not measured).

## Pushes owed
ResGood and CertAtomK: an independent encoding (worker) on R1–R4; then H 10–12 at k = 2 (roomy / lpath corpora), k = 3
at width ≥ 10 (tall 9 6), k = 4 at H ≥ 10, and the tall 9 4 1 8 #7 lattice (|L| 44) with a longer cap.
Branch split owed: R_1 tight vs non-tight (TnT vs nnT) as separate columns.

## Already failed (do not repeat)
- Carrying goodness back from a later tight stage across a non-tight one: BackGood(j, m ≥ 2) (cex/, this brief).
- A diagonal element of R_k in the residue (DiagTopK); ahead elements of R_{k−1} as the good element (AheadGood).
- The literal level-1 certificate at level k (row ⊥): C2b fails everywhere.
- From the log: HS (§256), pureA/stage shortcuts (§255), local rules for GoodBase(1) (§248–§250), the successor route of
  §257 §2 (fails at every level), every ⊥-anchored location at N ≥ 2 (level 1), cut-naming routes (§341).

## Hard constraints
- Sharpness: BackGood(1,2) fails ⟹ any proof of the residue must use R_{k+1}'s tightness at R_k directly.
- Residue statements do not lift: the stage lift adds a diagonal base. Probe each level separately (not "lowest level
  suffices" — that rule holds for plain stage statements such as BackGood(j,m), whose failures do lift).
- `not_good_of_ahead`: with R_{k+1} tight, any good g ∈ R_k with h(g) ≥ k is on time.
- Design rules on file (level 1) stay: never test a conclusion that is the target in other words (§339).

## Formalization order
1. Copy DiagBackGood.lean into lean/Mordor (imports `Mordor.EnvViolProof`, `Mordor.HeightInduction`), build.
2. Audit lemmas as Lean: TightIC at stage 2, SingletonLower at index ≤ 2, MixedBase at index 1, MinLevel(2,m) with R_2,R_3
   tight (all one-liners from `restartGood_one_all`, `goodBase_one_all`, `descChain_of_good`, `minLevel_of_goodBase`'s
   proof at j = 1).
3. PreDiagCollapse facts: a_G(p) = p, R^G_1 ⊆ R_{i+1}, G = F on [p,⊤] × [c,⊤], reflection for z ≥ c.
No sorry, no new axioms.

## Expected report
One verdict per programme: A (normal form proved + ResGood provisional/pushed/refuted), B (CertAtomK), C (collapses
onto A; BackGood(j,m≥2) refuted and banked), with ladder updates.

## Frontier corrections
1. "BackGood1 (equivalently RestartGood) at k ≥ 2": only RestartGood(k) ⟸ BackGood1(k) per level
   (`restartGoodAt_of_backGood1At`); the converse is not known. Cut needs only RestartGood.
2. Ladder line "Cut ≤ H ⟸ … ⟸ BackGood1(1) [P] ⟸ GoodAtom1 [O]" is stale: GoodAtom1 is P; RestartGood(1), GoodBase(1)
   are now P (B); TightIC(≤ 2), SingletonLower(≤ 2), MixedBase(1) are paper-proved; replace "…" by the audit table.
3. §0 "placement against certAtom_all is unaudited" → audited (table above).
4. BackGood (j, m ≥ 2) (§257 "open, no counterexample"): **refuted** — (1,2) |L| 18 H 6 width 5; (1,3) |L| 19 H 8;
   (2,2) |L| 29 H 9. §257's five (1,2) corpora had smallest mutant model |L| 10: they lacked room (|L| ≥ 18 needed).
5. "GoodBase(2) and BackGood (2,2) had no counterexample on small corpora": BackGood(2,2) is refuted at H 9 (tall 9 4 1 8);
   GoodBase(2) itself is not refuted (it follows from BackGood1(2), RG 0 on R1–R5).
6. Set-aside reversal: §340's "upper intervals [a, ⊤] with F ⊔ a: n1 fails, IH vacuous" concerns rounded intervals at
   level 1; the unrounded diagonal interval (`diagPostInv`, §157) carries level 1 to every level (B).
7. Stage lift rule: "the lowest level is where probes have power" holds for plain stage statements, not for statements
   restricted to the residue (lifts exit it).
8. Room vector additions: level k (2, 3 reached), stage pattern, DiagFree; |L| ≤ 42 at k = 2, H 9 at k = 3.
9. FeedChain, bq, S, MinLevelW(k ≥ 2), D1/A3/DLGood/ExactlyOne/DPartner/DepthExchange: mark moot (no payoff left).
