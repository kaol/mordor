# Brief run 28 (frontier-only): the star of a self-landing, K-edge joins, and NoFix along the colour digraph

## 0. Repository, pin, files

- Repository `/home/user/mordor` at **ec35dbc** (read-only throughout; no tester was run inside the checkout).
- Frontier file read: `amr_run42/frontier.md`; checked at source in `docs/rounds/26-v3.7.md` §34.3z³¹⁶–³¹⁷ and in
  `lean/Mordor/{PLSTrap,SelfLand,KSelf,SinkHint,FrontierWalk,NoTriangle,PinWorld,PairTrap,ThinColour,LateParent}.lean`.
- This directory (`amr_run42/brief/`):
  - `SelfStar.lean`, `LocalCG.lean`, `LocalSink.lean` with `*.compile.log` (compiled against the built scratch copy
    `leanw`, synced to ec35dbc; every `#print axioms` shows only `propext, Classical.choice, Quot.sound`; no `sorry`).
  - `probes/`: `make_ks_probe.py` (builds `ks_probe.py` from `uc_probe.py` with asserted anchors), `ks_probe.py`
    (final), `ks_probe_run12.py` / `ks_probe_run3.py` (the exact versions that ran runs 1–2 / run 3), `replay_all.py`,
    `census.py`, `show.py`, `kedge_samples.py`, `reachfix_replay.py`, `make_cex.py`, `corpus_coords.py`.
  - `runs/`: `r1_h6.txt`, `r2_h8k3_p{0,1}.txt`, `r3_h8k4_p{0,1}.txt`, `r4_width_p{0,1}.txt`, `r5_k5_p{0,1}.txt`, and the
    SAT dumps `ks_<COL>_<corpus>.json`.
  - `cex/`: eight JSON files `{sets, F, statement, refutes_column, coords, source}` (section 9).

## 1. Mission

Stop narrowing a row family against a relaxed world; first close every **configuration** that a W0 theorem kills for
all rows at once (here: the star of a self-landing, `selfStar`, Lean), and only then ask which rows must carry the
defect — and, separately, test the target in **W0 itself** with NoFix localized along the colour digraph.

## 2. Frontier used (checked at source)

Setting: `L` of finite height, `F` monotone in both arguments, `φ = F(⊥,·)`, `Z = φ⁻¹(⊥)`; descent of row `x` from `⊤`;
`λ(x)` the first descent element of height ≤ 2. **W0** (level 1): `a(⊥) = ⊥`, `R_2` tight (`hk2`), `2 < h(⊤)`, n1.
In W0 every row of `Z` lands (`ta_iff_lands`), Tb holds at every row of `Z` (`tb_of_tight`), and D_p holds at every
row of `Z`: `λ(x) ≰ x` (`land_not_le`). **Colour**: atom of `Z` that is a `φ`-value. `K(c)` = colours below `λ(c)`;
digraph `K`: `c → e` iff `e ∈ K(c)`. **Bad pair**: colours `c ≠ c′` with `K(c) ∩ K(c′) = ∅`. **K-edge bad pair**: a bad
pair with `c′ ∈ K(c)` or `c ∈ K(c′)`. **μ-fixed atom**: atom `q ∈ Z` with `λ(q) ∉ Z`, `φ(λ(q)) = q`.
**W⁺** (§309): W0 ∧ NoFix minus Tb and ColourGain at the pair-join rows (every row of `Z` lands; Tb and CG at every
other row of `Z`; colours unbounded; some pair-join). Lean results used: `certAtom_of_hint`, `pls_W0`, `plsTrap`,
`first_high_step`, `exists_leave` (PLSTrap.lean); `crossAtom`, `selfLand`, `certAtom_of_closed` (SelfLand.lean);
`kSelf`, `kSelf_absurd` (KSelf.lean); `certAtom_of_closedUniv`, `certAtom_of_closedHint` (SinkHint.lean);
`helly_landings` (NoTriangle.lean); `meetLink`, `desc_mono_row` (PinWorld.lean); `colourGain`, `certAtom_of_topRow'`,
`certAtom_of_boundedAtoms` (PairTrap.lean); `certAtom_of_thin`, `join_of_two_atoms`, `land_capture` (ThinColour.lean);
`land_not_le`, `land_bot_lt`, `exit_atom`, `selfLow`, `exists_first_low`, `tb_of_tight` (LateParent/StairB1).

**Open target**: CertAtom — in W0 some atom of `Z` is μ-fixed. Proved: CertAtom ⟸ hint ⟸ ClosedHint.
**DD** (§316, two encodings): in W⁺ ∧ NoFix with a bad pair, D_p fails at a bad-pair join (h 2, in `Z`) or at a PLS
landing. **BadJoin** (§317): the same with no PLS-configured colour. §317 refuted the narrowings JK/DDK (K-edge joins)
at k 4, J2/JA at H 6, DDL at H 6.

## 3. Ladder audit (the round's main result; Lean)

### 3.1 The star lemma (SelfStar.lean, new, compiles)

For `m` of height 2 let `S(m)` = atoms `q ≤ m` with `λ(q) = m` (in Lean: any nonempty set of atoms below `m` whose
descents reach `m`), and `T(m)` = atoms `τ ≤ m` with `τ = φ(X)` for some high `X`.

- `selfStar` / `selfStar_land`: if row `m` lands with `λ(m) ≰ m` (D_p at `m`), Tb holds at the atoms below `m`, and ZT
  holds, then there is **one** `τ = φ(X) ∈ T(m) ∖ S(m)` such that **no member of `S(m)`** lies below any low element of
  row `τ`'s descent. Proof: at the step where row `m` leaves `↑m`, `crossAtom` from every `q ∈ S(m)` gives an atom
  `t_q ≠ q` of `m` below the next element `s`; `s ≱ m` holds at most one atom of `m`, so all `t_q` are one atom `τ ∉ S`;
  `plsTrap` (with `c₀ = q`, `y = m`) for each `q`. No NoFix, no ColourGain, no colours, no Tb at `m`.
- `selfStar_W0`, `star_W0` (W0): a **star configuration** — `S(m) ≠ ∅` and every `τ ∈ T(m) ∖ S(m)` has some `q ∈ S(m)`
  below `λ(τ)` — is impossible for `m ∈ Z`, `h(m) = 2`.
- `pls_W0_of_star`: `pls_W0` re-derived as the case `S = {c₀}`. `kSelf_absurd_of_star`: `kSelf_absurd` re-derived as
  the case `T(m) ⊆ S(m)`. **PLS and kSelf are one lemma.**

**Consequence for §317.** Every K-edge counterexample is a star configuration: in all four k-4 DDK models of §317 and
the four new k-5 DDK models of run 5, the unique D_p violator `m` has `S(m)` = two self-colours (e.g. `λ(1) = λ(7) = 20`)
and the other high-column φ-atoms of `m` land above them (`λ(3) = 7`, `λ(4) = 1`) (`census.py`: class `S` for 8/8). In
W⁺ the hypotheses of `selfStar_land` hold at `m` except D_p itself, so **D_p must fail at every star landing of W⁺**.
§317's "K-edge joins refuted at k 4" refutes DDK because its P half (PLS) was too narrow, not because the join half
cannot narrow. With the P half completed to stars, the join half narrows to K-edge joins (lead KS, 0 failures on five
corpora).

### 3.2 Equivalences re-derived

- In W⁺: "D_p at every PLS landing" ⟺ "no PLS configuration", and "D_p at every star landing" ⟺ "no star
  configuration" (`selfStar_land`, whose hypotheses ZT, Tb at the atoms of `m`, landing of row `m` hold in W⁺). Hence
  **DD ⟺ BadJoin** in W⁺ (the frontier has only ⟹), and **KS ⟺ KJoin** (section 4).
- In W⁺ "D_p fails at `m`" means `λ(m) = m` (`selfLow`: ZT + Tb at atom rows), so "self-lands" and "fails D_p" coincide.

### 3.3 NoFix is local in ColourGain and in ClosedHint (LocalCG.lean, LocalSink.lean, new, compile)

- `localColourGain`: in W0, if every colour below `λ(x)` lies below `x`, a μ-fixed atom lies **below `λ(x)` and `x`**
  (the proof of `certAtom_of_topRow'` with the location exported; the fixed atom is the exit colour `φ(λ(x))`).
  `colourGain_local`: CG at row `x` needs only "no μ-fixed atom below `λ(x)`".
- `closed_fixed_in`, `closedUniv_fixed_in`, `closedHint_fixed_in`: the μ-fixed atom of `certAtom_of_closed` /
  `certAtom_of_closedUniv` / `certAtom_of_closedHint` lies **inside** the forward-closed set `S`.
- `fixFree_closed_bad` (**LocalClosedHint**): in W0 (no NoFix), every nonempty forward-closed set of colours without a
  μ-fixed member contains a bad pair.

### 3.4 Rung placements checked

`CertAtom ⟸ hint ⟸ ClosedHint` [P]; `CertAtom ⟸ DD` [paper, `certAtom_of_hint` + `land_not_le`] — correct. DD is not
the target in other words: its world W⁺ ∧ NoFix has models on every corpus (PH 20/30, 14/15, 8/10, 5/5, 4/8).

## 4. Lead programme: KS (K-edge joins ∪ star landings)

**Candidate (conjectural).** Let `F` be in W⁺ with NoFix and a bad pair. Then some `m ∈ Z` of height 2 has
`λ(m) ≤ m` (equivalently `λ(m) = m`), where `m` is
- (K) the join `c ⊔ c′` (height 2, in `Z`) of a **K-edge** bad pair (`c′ ≤ λ(c)` or `c ≤ λ(c′)`), or
- (S) a **star landing**: `S(m) ≠ ∅` and every high-column φ-atom `τ ≤ m` outside `S(m)` has some `q ∈ S(m)` with
  `q ≤ λ(τ)`.

Equivalent form (paper, from `selfStar_land` in W⁺): **KJoin** — in W⁺ ∧ NoFix ∧ NoStar with a bad pair, some K-edge
bad pair's join (h 2, in `Z`) self-lands.

**Conditional payoff (proof).** Assume W0 ∧ NoFix. (1) No μ-fixed atom, so `hint` fails (`certAtom_of_hint`,
contrapositive): a bad pair exists. (2) W0 ∧ NoFix ⊆ W⁺ ∧ NoFix: rows of `Z` land and have Tb (`ta_iff_lands`,
`tb_of_tight`), ColourGain holds (`colourGain`), colours are unbounded (`certAtom_of_boundedAtoms`), some pair-join
exists (`certAtom_of_thin`). (3) KS gives `m ∈ Z`, `h(m) = 2`, `λ(m) ≤ m`, against `land_not_le`. (The (S) case is
also refuted directly by `star_W0`.) Hence **CertAtom ⟸ KS**.

**Placement.** CertAtom ⟸ KS ⟸ DDK (refuted, k 4 and k 5) ⟸ JK (refuted, k 4). KS and DD are incomparable (KS has the
smaller join half and the larger P half); both imply CertAtom; both hold on all five corpora. KS ⟸ KEdge ∧ KClose
(below).

**Testability.** Finitely refutable (a stage form on finite lattices). **Hypothesis world**: W⁺ ∧ NoFix with a bad
pair — the relaxation of the vacuous world W0 ∧ NoFix obtained by dropping Tb and CG at the pair-join rows; it has
models on every corpus.

**Counterexample anatomy.** A W⁺ model whose self-landing rows are all either joins of non-K-edge bad pairs that are
not stars, or not bad-pair joins at all. The nearest refuted relatives: JK/DDK (k 4 |L| 32 H 8 width 10; k 5 |L| 28
H 8 width 8 — all stars), KJS (H 6, |L| 25: a K-edge join `4 ⊔ 5 = 14` with `λ(4) = 11 ∈ Z`, h 2, ≠ the join), KAS
(H 6, |L| 17). Room: k was the dimension that broke JK (k 4); KS was run one step above it (k 5).

**Mode.** Ladder audit (the star lemma explains the k-failure) + signature inversion (the configuration half is
closed by a theorem quantified over all rows, not by a located family).

**Limit.** KS still names a row family (K-edge joins); it is a sibling of DD, not a proof. The evidence is one
encoding (down-set). Heights 10–12 and N ≥ 4 have not been run for KS.

**Decisive open step: KJoin** = **KEdge** ∧ **KClose**.
- **KEdge** (programme B): in W⁺ ∧ NoFix ∧ NoStar with a bad pair, some bad pair is a K-edge.
- **KClose**: in W⁺ ∧ NoFix ∧ NoStar, D_p at the joins of all K-edge bad pairs excludes K-edge bad pairs.
  Anatomy of the violators in the 136 stored §317 mutant models (J2, JA, JK, DDK, DDL, DJL; `census.py`, samples):
  127 are K-edge joins — `λ(c) = c′` (atom landing, 2-cycles included) 87; `λ(c) = c ⊔ c′` (a self-colour landing at
  the join) 39; `λ(c)` another height-2 element of `Z` 24, or outside `Z` 12 (classes overlap); the other 9 are stars. No order or measure is known; do not hide one in
  "then a closure argument applies". First move for the self-colour subcase: `c ≤ λ(c) = J = c ⊔ c′` puts `c ∈ S(J)`;
  NoStar gives `τ ∈ T(J) ∖ S(J)` with no member of `S(J)` below `λ(τ)`; then `c → τ` is a K-edge and either
  `(c, τ)` is bad or `λ(τ)` meets `J` in exactly one atom `e ∉ S(J)` (two atoms of `J` below `λ(τ)` would force
  `λ(τ) = J ∋ c`), which is where a walk would start.

## 5. Other programmes

### B. KEdge — the colour-digraph half of KJoin

**Candidate.** In W⁺ ∧ NoFix ∧ NoStar with a bad pair, some bad pair is a K-edge.
**Payoff (proof).** In W0 ∧ NoFix the hypothesis holds (NoStar by `star_W0`; W⁺ as in section 4), so KEdge gives:
hint fails ⟹ some K-edge bad pair. Hence **hint ⟸ KEdge ∧ KHint**, where KHint: "every K-edge pair `c → c′` shares a
colour", i.e. hint is needed only along the edges of `K`. In the pure-atom regime every `(c, μ(c))` is a K-edge bad
pair (μ is fixed-point-free by ColourGain), consistent with KEdge.
**Placement.** Reduces the open statement hint (and BadJoin/KS) to the K-edge case; KEdge alone does not give CertAtom.
**Testability**: finitely refutable; world non-vacuous (NoStar models exist: KEm SAT). **Mutant**: KEm ("every bad pair
is a K-edge"; the minimal strengthening of the conclusion). **Anatomy**: a no-star W⁺ model all of whose bad pairs
are non-adjacent in `K` — the §317 k-4 models have that shape but are stars (63/63 stored models without K-edge bad
pair have a star). **Limit**: says nothing about D_p. **Open step**: the self-colour first move of section 4 run in
general; the non-self case (every colour lands outside its own `↑`) is untouched.

### C. FixReach — the target in W0 itself, NoFix localized along `K`

**Candidate.** In W0 with ColourGain at every colour row (plus colours unbounded and some pair-join), NoFix dropped:
for every bad pair `(c, c′)` some μ-fixed atom lies in the `K`-closure of `{c, c′}`.
Equivalent per model (paper, from `fixFree_closed_bad`): **every colour reaches a μ-fixed atom in `K`** (every sink of
`K` contains one).
**Payoff (proof).** In W0 ∧ NoFix the hypotheses hold (`colourGain`, `certAtom_of_boundedAtoms`, `certAtom_of_thin`)
and a bad pair exists (`certAtom_of_hint`); FixReach puts a μ-fixed atom in its closure: contradiction. CertAtom ⟸ FR.
**Placement.** Strictly stronger than CertAtom; the length-1 case is Lean (`localColourGain`: CG fails at `x` only
above a fixed atom below `λ(x)`); its contradiction half for closed sets is Lean (`fixFree_closed_bad`).
**Hypothesis world.** W0 with fixed atoms allowed — **no relaxation of Tb anywhere**; the world has models
(VW 24/30 at H 6; FH/FHp models at H 8 k 4 and width; at k 5 no FR-world model was exhibited, so that run is
silent).
**Sharpness (both sides seen).** FixHint (fixed atom below one of the two landings) is refuted at k 4 (2/10; cex
`b28_fixhint_k4`: the fixed atom is reached along `2 → 1 → 6`). The pure W0 form (without CG at colour rows) is
refuted by the banked s281 model (`b28_reachfix_w0_s281`, |L| 59, H 12, width 11): a 2-cycle sink `{2, 5}` of atom
landings beside the only fixed atom `4` with `K(4) = {4}` — ColourGain fails at the fixed atom's row. Design rule:
**an argument that restricts NoFix to one sink of `K` is false in W0 unless it also keeps CG at the fixed atom's row.**
**Mode.** Signature inversion (no relaxed Tb world; the fixed set, not a row, is the object) + set-aside reversal
(the frontier's "fixed set is the object, not a location" is used as reachability, not as a location).
**Limit.** Weak evidence (two exact corpora, one silent); CG at colour rows is an imposed hypothesis.
**Decisive open step: LocalNoFix** — in W0 + CG at colour rows, a nonempty forward-closed colour set `S` with no μ-fixed
member is impossible. `fixFree_closed_bad` already yields a bad pair inside `S`; what is missing is exactly the hint
step (DD/KS) with NoFix used only inside `S`.

### Refuted this round (do not propose again)

| statement | verdict | model |
|---|---|---|
| **W0 + CG at every row of `Z` ⟹ hint** (NoFix dropped) | refuted H 6, 20/30 | `b28_w0cg_hint_h6` (|L| 16, H 6, width 4; one fixed atom) |
| FixHint (fixed atom below a landing of every bad pair) | refuted k 4, 2/10 (also 3/5 at width) | `b28_fixhint_k4` (|L| 27, H 8, width 7) |
| ReachFix in pure W0 | refuted by bank replay | `b28_reachfix_w0_s281` (= bank s281) |
| KJS (K-edge joins with `λ(c) ∈ {c′, c⊔c′}` + stars) | refuted by bank replay | `b28_kjs_h6` (|L| 25, H 6, width 7) |
| KAS (K-edge joins with `λ(c) = c′` + stars) | refuted, all corpora | `b28_kas` (|L| 17, H 6) |
| SL (star landings alone) | refuted, all corpora | `b28_starlanding_alone` (|L| 16, H 6) |
| "every bad pair is a K-edge" (under NoStar) | refuted width, k 5 | `b28_allbad_kedge` (|L| 27, H 8) |
| DDK at k 5 | refuted 4/8 (violator a star landing) | `b28_ddk_k5` (|L| 28, H 8, width 8, k 5) |

Design rule (new): **hint uses NoFix beyond ColourGain**, even with Tb at every row (the §310 design rule listed only
CG at the bad colours).

## 6. Probe scripts (encodings in words)

`ks_probe.py` = `uc_probe.py` @ ec35dbc (down-set encoding: `b(x,y,u) ⟺ u ≤ F(x,y)` as principal ideals, descents as
down-sets, rows of height ≥ 3 constant `⊤`) with a patch built by `make_ks_probe.py` (every anchor asserted to match
once). New pieces:
- `star(m)`: `starF(m)` is **forced** true whenever `m ∈ Z`, some atom lands at `m`, and no sound witness exists; a
  witness `sw(m,t)` asserts `t = φ(X)` for a high `X` (two-sided `hcs(t)`), `λ(t) ≠ m`, and no `q` with `λ(q) = m` lies
  below `λ(t)`. `noStar`/guard `nS` forbids `starF`.
- KS: D_p (`m` lands, `λ(m) ≰ m`) at every `c ⊔ c′` (h 2) with `bad(c,c′)` (forced), `Z(c⊔c′)`, and a K-edge `KK(c,c′)`
  or `KK(c′,c)` (two-sided), and at every `m` with `starF(m)`. KAS / KJS: the K-edge condition replaced by
  `λ(c) = c′` / `λ(c) ∈ {c′, c⊔c′}`. SL: star part only. STX: a selected exact star with D_p (Lean says UNSAT).
- NoFix is now guarded (`NF`); every old column assumes it. `w0`: every row of `Z` lands and has Tb (`≠ ⊥`); `cgA`: CG
  at every row of `Z`. VW/HW/HWc: W0 (+ W extras) without NoFix, with/without CG everywhere, with/without hint failing.
- FH/FR: two-sided μ-fixed predicate `fx(q)` (`λ(q) = p ∉ Z`, `φ(p) = q`); a selected bad pair with no fixed atom below
  its landings (FH) / in a forced `K`-closure of the pair (FR). FHp: neither colour fixed (mutant of FH).
- KE: W⁺ ∧ NoFix ∧ hint fails ∧ NoStar ∧ no K-edge bad pair; KEm: … ∧ some non-K-edge bad pair.
Every SAT model is replayed by `check` (plain Python from the definitions; a mismatch aborts), and all 237 dumped models
were re-replayed with the final checker (0 disagreements). HW, HWc and FH models were checked a second time with
`bank.M` (W0 from the R-stages, fixed atoms from the definitions): all W0, each with exactly one fixed atom.

Run: `cd runs; PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation
python3 ../probes/ks_probe.py PH,KS,KAS,SL,DDK,STX,FH,FR,KE,KEm planted 8 4 9 8 5 [part I P]`.

**Corpora (exact coordinates, `corpus_coords.py`)**: H6 = `planted 6 5 3 30 3` (30 lattices, |L| 15–25, width 4–7,
≤ 3 atoms under one height-2 element); H8k3 = `planted 8 5 5 15 3` (15, |L| 23–38, width 5–9, ≤ 3); H8k4 =
`planted 8 4 7 10 4` (10, |L| 18–39, width 4–10, ≤ 4); width = `planted 8 7 11 8 3 maxn 40` (5, |L| 28–36, width 8–10,
≤ 3); k5 = `planted 8 4 9 8 5` (8, |L| 19–29, width 5–9, ≤ 5; models reach k = 5).

### Report lines (5 exact runs; one invocation per corpus, all columns in it)

SAT = the column's hypotheses have a model = the candidate fails. Quantifier: per lattice, exists `F`.

```
KS   | H6    exact | ∃F: W⁺∧NoFix∧bad pair ∧ D_p at K-edge joins+stars | PH 20/30 | 0/30 | KAS 12/30, SL 20/30 (DDK 0/30)  -> holds with power
KS   | H8k3  exact | same | PH 14/15 | 0/15 | KAS 14/15, SL 14/15 (DDK 0/15)                                          -> holds with power
KS   | H8k4  exact | same | PH 8/10  | 0/10 | KAS 7/10, SL 8/10, DDK 4/10                                            -> holds with power
KS   | width exact | same | PH 5/5   | 0/5  | KAS 5/5, SL 5/5 (DDK 0/5)                                              -> holds with power
KS   | k5    exact | same | PH 4/8   | 0/8  | KAS 3/8, SL 4/8, DDK 4/8                                               -> holds with power  (provisional)
KS   | 873 stored W⁺ hint-fail models (2564 distinct stored models) | samples | 0 failures (DD 0, DJ 353, DDK 9, KAS 112, SL 484, STX 0)
DD   | H6, H8k3 exact | reference column | 0/30, 0/15 (agrees with §316/§317)
STX  | all five exact | ∃F: W⁺ ∧ a star landing with D_p | Lean selfStar_land says UNSAT | 0/30 0/15 0/10 0/5 0/8 (encoding self-test)
HW   | H6    exact | ∃F: W0+CG everywhere, NoFix dropped, hint fails | VW 24/30 | 20/30 | HWc 20/30          -> refuted
FH   | H8k4  exact | ∃F: W0 (+extras), bad pair, no fixed atom below either landing | — | 2/10 | FHp 8/10        -> refuted
FH   | width exact | same | — | 3/5 ; k5 0/8                                                                         -> refuted
FR   | width exact | ∃F: W0 (+CG at colour rows), bad pair with no fixed atom in its K-closure | — | 0/5 | FH 3/5 -> holds with power
FR   | k5    exact | same | — | 0/8 | FH 0/8                                                                         -> silent
FR   | H6, H8k3, H8k4 | samples only (0 on 40 H6 and 2 k4 W0 models; 0 on 421/422 stored W0 models, the one miss s281 lies outside FR's world)
KE   | width exact | ∃F: W⁺∧NoFix∧NoStar∧bad pair ∧ no K-edge bad pair | — | 0/5 | KEm 5/5                       -> holds with power
KE   | k5    exact | same | — | 0/8 | KEm 4/8                                                                         -> holds with power
KE   | H6, H8k3, H8k4 | samples only: 484/484 stored no-star models have a K-edge bad pair
KJS  | bank replay | samples | 2 stored counterexamples                                                                -> refuted
```

Per branch (from the dumps): hypothesis models and KAS/SL mutant failures occur on branches a, b and g of the case
split (e.g. H8k3: KAS a 6, b 5, g 3), so KS's power is not confined to one branch.

## 7. Pushes owed

- **KS** (provisional): a second, independent encoding (one-hot `uhb_probe.py` with `wplus` plus a star flag and a
  K-edge-join column); height H 10 (`planted 10 4 3 10 3`, |L| ≤ 36) and H 12 (`planted 12 4 4 6 3`); N ≥ 4
  (`Nge 4`, `maxn 30` on `planted 8 5 5 15 3`); width ≥ 11 (`planted 8 9 13 8 3 maxn 44`); k 6 if a generator setting
  reaches it.
- **KE**: exact at H 6, H 8 k 3, H 8 k 4; second encoding.
- **FR**: exact at H 6, H 8 k 3, H 8 k 4 (its k-5 run was silent: FH had no model there); second encoding; heights.

## 8. Already failed (do not repeat)

Located D_p families in W/W⁺ (§308–§317: DpL, DpUp, PairSelfLoc, UP, SinkClose, SinkAll, FC, per-pair SelfClose,
SP/SP2/SP3/SP5, JK, J2, JA, DDK, DDL, DJ alone, DPL alone) — each moved by height, width or k; the one-defect world
(§316) does not rescue them; this round adds KAS, KJS, SL, "every bad pair is a K-edge", DDK at k 5. Relaxed-NoFix
worlds: W0 + CG ⟹ hint (refuted), FixHint (refuted), pure ReachFix (refuted). Extremal pair measures (§309, §311).

## 9. Hard constraints and counterexamples

- `cex/b28_w0cg_hint_h6.json`, `b28_fixhint_k4.json`, `b28_reachfix_w0_s281.json`, `b28_kjs_h6.json`, `b28_kas.json`,
  `b28_starlanding_alone.json`, `b28_allbad_kedge.json`, `b28_ddk_k5.json` (coords: |L|, H, exact width, k, N,
  branch, fixed atoms, W0 flag).
- Sharpness of the lead: the P half must be the whole star (PLS alone: DDK fails at k 4–5; star alone: SL fails
  everywhere); the K half must contain every K-edge type (KAS, KJS fail).
- Design rules: hint uses NoFix beyond ColourGain (HW); a NoFix-local argument must keep CG at the fixed atom's row
  (s281); PLS and kSelf are one statement (star).

## 10. Formalization order

1. Install `SelfStar.lean` (imports `Mordor.PinWorld`), `LocalCG.lean` (`Mordor.PinWorld`), `LocalSink.lean`
   (`Mordor.SinkHint`) in `lean/Mordor/`; they compile as they stand against ec35dbc.
2. A W⁺-predicate form of `selfStar_land` ("in W⁺, D_p at a star landing is absurd") and KS ⟺ KJoin.
3. KEdge, self-colour case (section 4 first move), with `selfStar`'s witness `τ` and `join_of_two_atoms`.
4. KClose for `λ(c) = c′` (atom landings): `meetLink` from `c` and `c′` at the step where row `c ⊔ c′` leaves `↑(c⊔c′)`.
No `sorry`, no new axioms.

## 11. Expected report (one verdict each)

KS (lead): `provisional` → `new conjecture` once pushed (H 10–12, N ≥ 4, width ≥ 11, second encoding), or `refuted`
with the banked model. Star lemma: `proves` (Lean) for PLS ∪ kSelf, ladder update: replace PLS/kSelf by star in DD's P
half. B (KEdge): `provisional`. C (FixReach): `provisional` (one corpus with power) or `refuted`. HW, FixHint,
ReachFix (pure), KJS, KAS, SL: `refuted`, banked.

## 12. Frontier corrections

1. **§317 reading of JK/DDK is wrong in kind.** The k-4 (and new k-5) K-edge counterexamples are star configurations,
   impossible in W0 (`star_W0`) and forced to fail D_p in W⁺ (`selfStar_land`). "DD's join half does not narrow"
   should read: it narrows to K-edge joins once the P half is the star (KS, 0 failures on five corpora).
2. "Open step BadJoin … (2-cycle joins first; meetLink)" is stale: §317 refuted 2-cycle joins (J2) at H 6.
3. "DD ⟹ BadJoin" is an equivalence in W⁺ (via `selfStar_land` with `S = {c₀}`, valid in W⁺).
4. PLS (`pls_W0`) and kSelf (`kSelf_absurd`) are special cases of one Lean lemma (`star_W0`; `pls_W0_of_star`,
   `kSelf_absurd_of_star`); the ladder should carry the star.
5. Design rule §310 is incomplete: hint fails in W0 + CG at every row of `Z` without NoFix (20/30 at H 6), so NoFix is
   used beyond ColourGain; conversely ColourGain's own NoFix use is local (`localColourGain`).
6. Width coordinates: `planted 8 7 11 8 3 maxn 40` has largest antichains 8–10 (exact), not 7–9; `planted 8 4 7 10 4`
   reaches width 10 and `planted 8 5 5 15 3` width 9.
7. §317's DD entries at k 4 / k 5 re-run §316's corpora; they are not new pushes ("DD adds 0/10 k4, 0/8 k5").
8. The failure-signature paragraph of frontier §4 (§285–§291) is stale; the current signature (located D_p families
   moved by room) belongs there.
9. The bank entry s281_botorbit_cycle_h12 also refutes ReachFix/SinkFix in pure W0 (a fixed-atom-free 2-cycle sink
   beside the fixed atom); add the statement to bank/index.json.
10. Room vector: k is reached in models up to 5 (`b28_ddk_k5`), not only as a generator parameter.
