# Brief run 38: a virtual base row in place of a named row (frontier only: ladder audit, then signature inversion)

## Repository and pin

/home/user/mordor at fe97d14 (HEAD, §34.3z³⁴⁵). Nothing in the checkout was modified. Every tester ran from
`brief/runs/`.

Brief directory: `/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run70/brief/`.
All relative paths below are relative to it.

| Path | Content |
|---|---|
| `PhiBase.lean` | 23 declarations. Compiles against `Mordor.DiagBackGood` in the leanw scratch copy. No sorry. Axioms: propext, Classical.choice, Quot.sound. |
| `probes/rg4.py` | Exact tester. |
| `runs/` | Logs and JSON dumps. |
| `cex/` | 9 banked models. |
| `work/` | Brute-force helpers and the sample scripts. |

## Mission

Make the good element of R_k come out of an object built from all the rows at once, so that no row is named.
That object is **Φ_q(y) = ⨆_{r ⋖ q} F(r, y)**, the join of the rows of all lower covers of q. On top of it, run the
level-1 violator trap along the meet of the shifted descents of all rows of R_k above q.

## Frontier (checked at source)

### Definitions

- L is a complete lattice with `NoChain α (H+1)`. F is monotone in both arguments.
- a(x) = gfp F(x,·), b(y) = lfp F(·,y).
- R_0 = ↓⊥ and R_{k+1} = ↓(R_k ∪ a(R_k) ∪ b⁻¹(R_k)) (`Rk`).
- `IsGood F p` := p ≤ a p ∨ ∃ i, (F p)^[i] ⊤ = p (LateParent.lean:4712).
- λ_k q := the first element of height ≤ k+1 on row q's descent from ⊤.
- "On time" means h(q) = k for q ∈ R_k.
- W(k) := ⊤ ∉ R_{k+1}, R_{k+1} tight, and R_k not tight.

### Results used

- **Level 1 (Lean):** `certAtom_all`, `backGood1_one_all` in EnvViolProof.lean. The mechanism is `envViol_fixed_gen` and `trap_seq`: a meet of shifted descents of all lines above a violating atom.
- **Reduction:** `backGood1_all_of_diagFree` and `cutMaps_all_of_diagFree` (DiagBackGood.lean).
- **Top-target chain:** CutMaps ⟸ RestartGood ⟸ BackGood1, all levels.
- **Sufficient condition:** `CertAtomK` with `good_of_certAtomK` and `cutMaps_all_of_certAtomK`.
- **Toolbox:** `not_good_of_ahead` (LateParent.lean:4510), `isGood_of_landCell` (DiagBackGood.lean:190), `mem_succ_of_cell` (OrbitHeight.lean:121), `base_good_of_DL`, `dl_of_rowDesc`, `rowDesc_reaches_a`, `a_le_iter`, `iter_antitone_of_le`, `rowIter_succ_le`, `succSet` (Normalize.lean).

### Exact open target

**ResGood(k), k ≥ 2:** from W(k) and DiagFree F H k, conclude that there is a good g ∈ R_k with g ≠ ⊤ and
h(g) ≥ k. Then h(g) = k by `not_good_of_ahead`.

## Ladder audit (all items proved in `PhiBase.lean` unless marked paper)

**A1. CellK is the target in other words.** `cellK_of_good`, `isGood_iff_cellK`.
- In W(k), every good q ∈ R_k with q ≠ ⊤ has q ≤ F(q, λ_k q). No height hypothesis is needed.
- Conversely, `isGood_of_landCell` makes an on-time q with this cell good.
- So ResGood(k) ⟺ CellK(k) := ∃ q ∈ R_k, h q = k, q ≤ F(q, λ_k q). This is a **restatement**: put it on the ladder as one.
- Proof idea:
  - In the rise case, every descent element is ≥ a q ≥ q.
  - In the meet case, the descent reaches q at some index m. The landing index i satisfies i < m, because i = m would put the lower cell F(q, s_{m−1}) = q at a column of height ≥ k+2, which `tbK` forbids. So s_{i+1} ≥ q.

**A2. The row of CertAtomK is not used by its own payoff.**
- `good_of_certAtomK` (DiagBackGood.lean:213) discards `r ∈ R_{k−1}`. Its destructuring pattern is `obtain ⟨q, hqR, hq, r, -, hrq, …⟩`.
- It uses only F(r, λ) ≤ F(q, λ).
- So CertAtomK = CellK + "the cell is carried by one row of R_{k−1}". The row is extra content that the proof never needs.
- Every "choose the row" route therefore proves more than the target. This is the failure signature seen from the ladder.

**A3. Maximality in CKmox is free once the landing exits.** `certK_up`.
- If λ_k q ∉ R_k and F(r, λ) = q, then F(r′, λ) = q for every r′ ∈ R_{k−1} with r ≤ r′ ≤ q.
- Hence CKx ⟹ CKmx and CKox ⟹ CKmox. CKmox ⟺ CKox (the other direction is trivial).
- **Audit answer:** "r maximal" is provable from CertAtomK plus "λ_k q ∉ R_k". I found no derivation of "λ_k q ∉ R_k" itself (StayBad, below).

**A4. A rise one stage down settles the level.** `good_of_rise_pred`.
- Hypotheses: x ∈ R_{k−1}, x ≤ a x, h(a x) ≥ k, ⊤ ∉ R_{k+1}. Then a x is a good element of R_k of height ≥ k.
- This extends `not_rise_of_diagFree` to i = k−1. In the contradiction world, no row of R_{k−1} rises to height ≥ k.

**A5. From an exiting cell to Φ-fixed, with full base.** `phiFix_of_cellExit`.
- Hypotheses: every lower cover of q is in R_{k−1}, F(q, l) = q, and l ∉ R_k. Then Φ_q(l) = q.
- So CKx at a full-base q ⟹ PhiCert (below).

**A6. Where PhiCert sits (paper).**
- PhiCert ⟹ ResGood is proved (`good_of_phiCert`).
- ResGood ∧ CellFix ⟹ PhiCert. Proof: by A1 a good on-time non-riser q has q ≤ F(q, λ) ≤ λ. Then F(q, λ) ∈ {q, λ} by height. F(q, λ) = λ would make λ = a q, a rise. So F(q, λ) = q.
- CellFix(k) := F(q, λ_k q) = q ⟹ Φ_q(λ_k q) = q.
- CellFix returned UNSAT at k = 2, 3, 4, but the run is **silent**: it has no mutant of its own.
- **Disclosure:** if CellFix is a theorem, PhiCert is a restatement of ResGood. Its value is then the form that the trap mechanism outputs (A7), not extra strength. PhiCert's exact runs are not independent evidence: they follow from §344's ResGood runs together with CF being UNSAT.

**A7. The level-1 trap transfers to level k with φ ↦ Φ_q.** `phiK_trap`, `trap_seqK`, `line_selfLand_seqK`, `envViol_goodK`.
- ZT/Tb become **TK** (`tbK`): with R_{k+1} tight, a row of R_k has no lower cell at a column of height ≥ k+2. This comes from `mem_succ_of_cell`.
- Landing becomes **TaK** (`landK`): every row of R_k lands at height ≤ k+1.
- "Z heights ≤ 2" becomes "R_{k+1} heights ≤ k+1".
- At level 1, Φ_c = F(⊥, ·) = φ, since ⊥ is the only lower cover of an atom.

## Reuse

| Source | Names |
|---|---|
| DiagBackGood.lean | `DiagFree`, `CertAtomK`, `good_of_certAtomK`, `isGood_of_landCell`, `cutMaps_all_of_diagFree`, `backGood1_all_of_diagFree`, `not_rise_of_diagFree`, `a_bot_of_diagFree` |
| EnvViolProof.lean | `trap_seq`, `line_selfLand_seq`, `idx_lt_of_le_desc`, `envViol_fixed_gen`, `certAtom_all` |
| RaiseLift.lean | `envN`, `ReduceN`, `certAtom_of_reduceN_IH`, `fixed_of_raise` |
| IntervalCut.lean | `restrictF`, `certAtom_of_reduceA_IH`, `certAtom_of_noCut` (level-1 restriction induction on h(⊤)) |
| LateParent.lean | `not_good_of_ahead`, `base_good_of_DL`, `dl_of_rowDesc`, `rowDesc_reaches_a`, `a_le_iter`, `iter_antitone_of_le`, `rowIter_succ_le`, `ownCell_of_good` (level 1 only; `cellK_of_good` generalises it) |
| OrbitHeight.lean | `mem_succ_of_cell` |
| SideEntry.lean | `mem_succ_of_a` |
| Normalize.lean | `succSet` |

New (PhiBase.lean, namespace `Mordor.OrbitHeight`):
- `phiK`, `phiK_le_row`, `le_phiK`, `phiK_mono`
- `exists_covBy_of_lt`, `exists_covBy_of_lt'`
- `tbK`, `landK`, `phiK_trap`, `trap_seqK`, `line_selfLand_seqK`
- `good_of_superDesc`, `isGood_of_phiFix`
- `PhiCert`, `good_of_phiCert`, `cutMaps_all_of_phiCert`
- `idx_lt_of_le_descK`, `envViol_goodK`
- `certK_up`, `good_of_rise_pred`, `phiFix_of_cellExit`, `cellK_of_good`, `isGood_iff_cellK`

## Lead programme: level-k route C on the virtual base row Φ_q

### Candidate

**PhiCert(k)** (conjectural; Lean def `PhiCert`): in W(k) with DiagFree(k), some q ∈ R_k with h q = k either
rises (q < a q) or is Φ-fixed, meaning Φ_q(λ_k q) = q.

The proof route goes through the sufficient condition **ViolK(k)**: some on-time q ∈ R_k rises, or q has these four things:
- all its lower covers in R_{k−1};
- a nonempty set R of rows of R_k above q;
- some w ≥ Φ_q(⊤);
- some y with h(y) ≥ k+2 and (⨅_{x∈R} sInf succSet F x y) ⊓ w ≤ q.

### Conditional payoff (proved)

- `good_of_phiCert`: PhiCert gives a good element (by `isGood_of_phiFix`, then `isGood_of_landCell`).
- `cutMaps_all_of_phiCert`: PhiCert at all k ≥ 2 on the residue gives CutMaps for every map.
- `envViol_goodK`: ViolK's second disjunct makes q good, with Φ_q of the landing fixed.
  - Proof: s_t := ⨅_{x∈R} (F x)^[t + J x − H] ⊤ is a super-descent of row q. It is the meet of the shifted descents of **all** rows in R, so no row is chosen.
  - Take the first index where s drops to height ≤ k+1. ΦTrap gives Φ_q(z) = q one step above it.
  - `line_selfLand_seqK` makes the landing of row q equal to Q.
  - If Φ_q(Q) < q, a lower cover r has the lower cell F(r, Q) ≤ r. Since r ∈ R_{k−1}, Q ∈ R_k is ahead and self-landing, which `not_good_of_ahead` forbids.

### Placement

- ViolK ⟹ PhiCert∨good ⟹ ResGood [P].
- CKx at a full-base q ⟹ PhiCert [P `phiFix_of_cellExit`].
- ResGood ∧ CellFix ⟹ PhiCert [paper, A6].
- PhiCert is incomparable in form with CertAtomK: Φ-fixed does not name a row, and CertAtomK does not need all covers.

### Testability, hypothesis world, mode, limit

- **Testability:** PhiCert is finitely refutable, in the stage form at fixed k.
- **Hypothesis world:** W(k) ∧ DiagFree. It has models on every corpus lattice. The no-riser branch (NR) is populated on every lattice.
- **Mode:** signature inversion (a set of rows, not a member) plus a ladder audit.
- **Limit:** the hfull hypothesis, and the fact that no violator is constructed. Both are named below.

### Counterexample anatomy

A W(k) model with no on-time riser, in which every good on-time q has a lower cover r ∉ R_{k−1} with F(r, λ_k q) ≤ r. This
needs a "late" lower cover: r ∈ R_k \ R_{k−1} with h(r) = k−1.

On stored samples such covers arise mostly from b⁻¹:

| Generated by | Height h(r) − k = −1 | Height h(r) − k = −2 |
|---|---|---|
| b only | 139 | 3 |
| a and b | 42 | — |
| a only | 2 | — |

They exist already at k = 2, H 8, |L| 19. The full anatomy is unknown.

### Decisive open steps

**O1 (BaseGap): remove `hfull` from `envViol_goodK`.**
- The conflict is exact. ΦTrap needs the join over **all** lower covers: in `phiK_trap` the cover r below Φ only needs r ∈ R_k for `tbK`. The final stage step needs the cover below Φ_q(Q) to be in **R_{k−1}**, so that Q ∈ R_k.
- At level 1 the only cover is ⊥ ∈ R_0, so the two coincide.
- O1 is necessary, not cosmetic. On `cex/b38_PhiCertBr.json` (|L| 19, H 8, width 4, k 2) there is no riser. The only good on-time q is Φ-fixed, and it has a lower cover outside R_1, so no full-base q can be certified. The same holds on 17 of the 263 stored models.
- Wanted statement: in W(k) ∧ DiagFree, if r ⋖ q with q on time in R_k, r ∈ R_k \ R_{k−1}, h(Q) = k+1 and q < Q, then F(r, Q) ≤ r forces a good element of R_k. This is a lemma about late lower covers, untested.

**O2 (ViolK existence): a level-k ReduceN.**
- A direct violator on L itself fails: ViolK with R and w extremal fails on 91 of 263 stored models. Banked as `cex/b38_ViolK_direct.json`, |L| 18, H 6, width 5, k 2.
- So, as at level 1, it has to come from restriction induction on h(⊤): an analogue of `certAtom_of_reduceN_IH` / `certAtom_of_reduceA_IH` with F_w = F ⊓ w on [⊥, w], plus a noCut analogue.
- Samples only (`work/a17.py`, 2245 (model, w) pairs with h(w) ≥ k+2):

| Statement | Result |
|---|---|
| R_j ∩ ↓w ⊆ R^{F_w}_j | fails on 67 pairs |
| R^{F_w}_j ⊆ R_j | fails on 1387 pairs |
| Some proper lower cut inherits W(k) | 218 of 263 models |

- So the IH is usually available, but its good element need not lie in R_k. The decisive step is the **transfer of goodness from F_w to F across k stages**. At level 1 this was Z_w versus Z.

### Exact runs (all five spent here)

Tester `probes/rg4.py`, columns described under Probe scripts. Each lattice ran through the 6 columns; columns 3–6
count lattices with failures.

| Run | k | Corpus | \|L\| | H | Width (Dilworth) | vac | NR | PC | PF (mutant) | CF | SB |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 2 | tall 8 4 1 8 | 19–33 | 8 | 4–8 | 8/8 | 8/8 | **0** | **8/8** | 0 | 0 |
| 2 | 3 | tall 9 6 1 8 | 30–49 | 9 | 8–13 | 8/8 | 8/8 | **0** | **8/8** | 0 | 0 |
| 3 | 2 | tall 10 4 1 8 | 28–45 | 10 | 6–10 | 8/8 | 8/8 | **0** | **6/8** | 0 | 0 |
| 4 | 2 | closure 6 12 9 8 | 18–29 | 5–6 | 5–11 | 8/8 | 8/8 | **0** | **8/8** | 0 | 0 |
| 5 | 4 | tall 10 4 1 8 | 28–45 | 10 | 6–10 | 8/8 | 8/8 | **0** | **8/8** | 0 | 0 |

- Every SAT model was replayed by brute force inside the tester: asserts per column, Kleene iteration for a and b, stages by definition.
- Bank replay: PC held on all 263 stored W(k) ∧ DiagFree models (pool of verdict344, direct345 and bank s344_*/s345_*).
- Two single-lattice smoke tests (tall 8 4, #0 and #1, k = 2) duplicate run-1 instances.
- Disclosure: the brute-force sample analyses `work/a1–a17.py` on the stored models ran in addition to the 5 exact runs. They are labelled "samples only" throughout.

## Other programmes

**P2. Global canonical rounding or quotient collapse (direction (b)). Refuted.**
- Candidate: G(x, y) = F(x, y) ∨ ρ(x) (V1), or F(x, y) ∨ (ρ(x) ⊓ y) (V2). Here ρ(x) is the join of the elements of R_{k−1} below x, either all of them or only the on-time ones. G makes every base row G-diagonal without naming one. The claim is that G satisfies W(k)'s ⊤/tightness and that G-goodness transfers to F.
- Failures on the 263 stored models:

| Part | Failures | Banked |
|---|---|---|
| World, V1-on | 244 | `cex/b38_RoundV1on_world.json` |
| World, V2-on | 244 | `cex/b38_RoundV2on_world.json` |
| Transfer, V1-all | 253 | `cex/b38_RoundV1all_transfer.json` |

  All three banked models: |L| 18, H 6, width 5, k 2.
- Reason: rounding by the base lifts R^G_{k+1} above height k+1. Tightness is the sharpness boundary (mutant RGo), so the rounding crosses it.
- The per-row rounded interval [r, ⊤] with F ∨ r is lossy as well (samples):
  - its W0 world is absent for 962 on-time r;
  - universal transfer fails for 147 of the 541 r where w1 holds.

**P3. Extremal statements anchored at the non-tight tops of R_k (direction (c)). Refuted.**
- "Some t ∈ R_k with h t = k+1 has a good lower cover" fails on 202 of 263 (`cex/b38_TopCoverGood.json`, |L| 18, H 6, width 5).
- "A good g lies below λ_k t for some top t" fails on 46 of 263 (`cex/b38_GoodBelowTopLanding.json`, |L| 19, H 8, width 4).
- "Every top has a good cover", "every top's landing is shared by a good element" and "every top's landing is above a good element" fail on 233, 147 and 82 (samples, not banked).
- The non-tight tops do not locate the good element. They are the wrong anchor, and the same signature in another place: the top replaces the row.

**P4. Induction on h(⊤) via lower cuts (direction (d)).** This is the lead's O2. Its status is the a17 diagnostic above: samples only, open.

**Mutant.** PhiFix(k) (PhiCert without the rise alternative) is refuted.
- Exact: it fails on 38 of 40 corpus lattices across runs 1–5.
- Banked as `cex/b38_PhiFix.json`, |L| 18, H 6, width 5, k 2. It is the smallest of the 39 PF models dumped.

**PhiCertB** (rise or Φ-fixed, both restricted to full-base q) is refuted.
- It fails on 32 of 263 stored models: `cex/b38_PhiCertB.json`, |L| 19, H 8, width 5.
- PhiCertBr (riser anywhere, or a Φ-fixed full-base q) fails on 17 of 263: `cex/b38_PhiCertBr.json`.

## Probe scripts

**`probes/rg4.py`** is a copy of direct345/rg3.py with sys.path set to absolute repo paths. Each anchor of the patch was asserted to match exactly once.
- Order encoding: P(x, y, u) ⟺ u ≤ F(x, y), with principal-ideal and monotonicity constraints.
  - a is encoded through post-fixed points.
  - b is encoded through pre-fixed points.
  - Stages are encoded by definition.
  - Descents of candidate rows are order-encoded with exact values.
- World: W(k) ∧ DiagFree(k).
- Helpers:
  - `Bv(r, z, c)` ⟺ F(r, z) ≤ c.
  - `fixv(q, z)` ⟺ Φ_q(z) = q, encoded as: every lower cover r has F(r, z) ≤ q, and for every lower cover j of q some lower cover r has F(r, z) ≰ j.
- Columns. Each column is satisfied by a model of the world with the property given:

| Column | SAT means | Role |
|---|---|---|
| `vac` | the world alone | hypothesis models |
| `NR` | no on-time riser | populates the no-rise branch |
| `PC` | no on-time q rises or is Φ-fixed | refutes PhiCert |
| `PF` | no on-time q is Φ-fixed | refutes PhiFix; the calibrated mutant |
| `CF` | some on-time q has F(q, λ) = q and Φ_q(λ) ≠ q | refutes CellFix |
| `SB` | some good on-time q has λ_k q ∈ R_k | refutes StayBad |

- Usage: `python3 rg4.py k COLS CORPUS [nodf] [r1T|r1n] [part i n]`, with cwd = `runs/`.

**`work/lib.py`** is an independent brute-force context (`Ctx`, `Sub`, `rounded`). `work/pool.py` builds `work/pool.json` with 264 stored models, 263 of them in W(k) ∧ DiagFree. `work/bank.py` re-evaluates every banked statement by brute force and writes `cex/`.

## Report lines

```
PhiCert | rg4 PC, exact | ∀ (W(k)∧DiagFree): ∃ on-time q, rise ∨ Φ-fixed; SAT = refuted
  room: k2 H5–10 width ≤ 11 |L| ≤ 45; k3 H9 width ≤ 13 |L| ≤ 49; k4 H10 width ≤ 10 |L| ≤ 45 | anatomy: late lower cover (k2, |L| ≥ 19)
  all-branch: 40 models | 0 failures | mutant PhiFix (refuted relative, banked) 38/40   -> provisional (one encoding; not independent of ResGood+CF)
CellFix | rg4 CF, exact | ∀ on-time q: F(q,λ)=q ⟹ Φ_q(λ)=q; SAT = refuted
  same room | 40 models | 0 failures | no own mutant                                     -> silent
StayBad | rg4 SB, exact | ∀ good on-time q: λ_k q ∉ R_k; SAT = refuted
  same room | 40 models | 0 failures | no own mutant                                     -> silent
NR (vacuity of the no-rise branch) | exact | SAT 40/40                                   -> branch populated
PhiFix | rg4 PF, exact | 38/40 SAT                                                       -> refuted (cex/b38_PhiFix.json)
PhiCertB, PhiCertBr, ViolK_direct, Round V1/V2, TopCoverGood, GoodBelowTopLanding | stored models, brute force
                                                                                         -> refuted (cex/b38_*.json)
```

## Pushes owed

These are for PhiCert, and for CF/SB once each has a mutant:
- a second, independent encoding;
- k = 3 at H ≥ 10 (tall 10 6 has |L| up to 66, beyond rg3's ≤ 49);
- k = 5;
- the R_1 branches r1T and r1n separately (my runs did not split them);
- descent length as its own dimension;
- for CF, the mutant "rising q are Φ-fixed": its failures on rising q appear in samples (Φ_q(λ) ≠ q on 32 rising q).

## Already failed (do not repeat)

**From the frontier:**
- CKb (r = ⊥ certifies);
- DGC and EDG (a descent-good on-time row exists or certifies);
- CKA (every on-time row certifies);
- CKl (q = b(λ));
- PreDiagCollapse (i) (R^G_2 ⊆ R_{i+2} for F ⊔ p);
- BackGood(j, m ≥ 2);
- DiagTopK.

All are banked as s344_* and s345_*.

**New this run (banked b38_*):**
- PhiFix;
- PhiCertB and PhiCertBr (a full-base restriction cannot be kept);
- ViolK_direct (a violator on L itself, without restriction);
- canonical global roundings V1/V2, on world and on transfer;
- top-anchored located statements.

Not banked (samples only): the per-row rounded interval is lossy.

## Hard constraints

- **Sharpness boundary:** tightness of R_{k+1}. The mutant RGo (R_{k+1} height ≤ k+2) has no good element. The Φ route uses tightness exactly through `tbK` and `landK`, which fail in the offset world, so it does tell the two sides apart.
- **Design rules:**
  - Do not name a row.
  - Do not anchor at a top.
  - Any transfer through a modified map must preserve R_{k+1}-tightness; P2 shows that roundings break it.
  - Lean: no sorry; axioms only propext, Classical.choice, Quot.sound.

## Formalization order

1. Re-check `PhiBase.lean` and move it in as a repo file. All of its declarations are already proved. The audit lemmas come first: `cellK_of_good`, `isGood_iff_cellK`, `certK_up`, `good_of_rise_pred`, `phiFix_of_cellExit`.
2. O1: a late-lower-cover lemma, or a variant of Φ that keeps the trap and gives the stage step.
3. O2: the level-k restriction step, i.e. the analogue of `certAtom_of_reduceN_IH` with goodness transfer from F_w to F.
4. A level-k noCut analogue.

## Expected report

One verdict for each item:

| Item | Verdict(s) |
|---|---|
| Lead | `conditional lemma` (proved: `good_of_phiCert`, `envViol_goodK`) + `normal form` (A1, A3, A5) + `provisional` (PhiCert) |
| P2 | `refuted` |
| P3 | `refuted` |
| P4 | folded into O2 |
| A1 | ladder update: "CellK ⟺ ResGood (restatement), CertAtomK = CellK + unused row" |
| A3 | ladder update: "CKmox ⟺ CKox" |

## Frontier corrections

1. **§0/§2, CertAtomK.** The ladder should record that `good_of_certAtomK` discards `r ∈ R_{k−1}`. CellK, the cell q ≤ F(q, λ_k q), is equivalent to ResGood (`isGood_iff_cellK`, `cellK_of_good`). CertAtomK is a strengthening, not an intermediate rung.
2. **§0, CKmox.** Maximality is not independent content: `certK_up` gives CKox ⟹ CKmox. The §345 evidence for CKmox is evidence for CKox.
3. **§0.** Add `good_of_rise_pred`, which extends `not_rise_of_diagFree` to i = k−1.
4. **§0, Decisive open steps.** "BaseRow (choose r(q) …; prove the height-shifted trap)": the height-shifted trap is now proved without choosing r (`phiK_trap`, `trap_seqK`, `line_selfLand_seqK`, `envViol_goodK`). What remains is O1/O2 above, not a row choice.
5. **§6, room vector.** The closure 6 12 9 8 corpus has heights 5–6 and Dilworth width up to 11 (|L| ≤ 29). The k = 3 corpus tall 9 6 1 8 reaches width 13 at |L| 49. Still not reached: k = 3 at H ≥ 10, k = 5, descent length.
6. **Vacuity map.** Add: the no-rise branch of W(k) ∧ DiagFree is populated on all 40 corpus lattices at k = 2, 3, 4 (rg4 NR).
