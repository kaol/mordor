# Brief run 35: use the IH on a constructed map (raise, envelope hull, ReduceN)

Paths below are relative to `B = /tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run64/brief`
unless they start with `/`.

## Repository and pin

- Repository: `/home/user/mordor` at commit `7ae25fe`. It is read-only and was not modified.
- Research log: `docs/rounds/26-v3.7.md` §34.3z³³⁵–³³⁹.
- Lean sources: `lean/Mordor/`.
- Brief Lean file: `B/RaiseLift.lean`. It is checked with the scratch copy `.../scratchpad/leanw` (`lake env lean`). It contains no `sorry`. Every `#print axioms` gives `[propext, Classical.choice, Quot.sound]`; the log is in `B/runs/lean_RaiseLift.txt`.

## Mission

The refuted routes share one shape: a cut `w` is chosen, `F_w = F ⊓ w` is required to be clean, and the induction hypothesis (IH) is applied only to `F_w`. This brief inverts that shape. The map is raised first: a new map `G ≥ F` is built on the whole lattice, with the same row `⊥` and still in W0. The atom cut is then asked of `G`, and the IH is used on `G_w`. The μ-fixed atom of `G` that the IH produces always lifts back to `F` (proved in Lean). The canonical choice of `G` is the **envelope hull** `envN F`. Its Tb_w condition depends only on φ and on the descents of the rows of Z.

## Frontier used (checked at source)

**Definitions.**
- `F` is monotone, `L` has finite height, φ = F(⊥,·), and Z = φ⁻¹(⊥).
- W0 is: a(⊥) = ⊥, R₂ tight, ⊤ ∉ R₂, and n1. `w0_facts` (IntervalCut) gives ZT, Ta, landing, Tb at every row of Z, and NSL.
- λ(x) is the first element of height ≤ 2 on row x's descent u_j(x) from ⊤.
- A μ-fixed atom is an atom q ∈ Z with λ(q) ∉ Z and φ(λ(q)) = q.
- A candidate cut is a `w ≠ ⊤` with h(w) > 2 and φ(⊤) ≤ w.
- An atom cut of a map `G` is a candidate cut `w` with G(c,y) ⊓ w ≰ c for every atom c ∈ Z with c ≤ w and every high y ≤ w (Tb_w).

**Proved results used.**
- `certAtom_of_atomCut`: W0, an atom cut, and the IH on `Iic w` give CertAtom.
- `certAtom_of_reduceA_IH`. Its internal induction ranges over every lattice β with height(⊤) ≤ n.
- `certAtom_of_noCut`, `ReduceAc`, `certAtom_of_reduceAc_IH`.
- `w0_of_T`: Ta and Tb at the rows of Z give W0, and rows outside Z are free.
- `nrm`, `succSet`, `le_sInf_succSet`, `sInf_succSet_mono`, `goodTop_of_certAtom` (Normalize).
- `trap_of_tb`, `domCoLand`, `exitFixed_of_dom`, `tb_of_tight`, `ta_iff_lands` (LateParent).
- `certAtom_of_topRow` (PairTrap). `lineCert` (LineCert). `reflectPhi_W0N` (ReflectW0N).

**Open target (frontier).** ReduceAc in IH form, which is equivalent to CertAtom. Its NoFix-free relaxation RDA is refuted (§335).

## Ladder audit

1. I re-derived the IntervalCut rungs from source, and they stand: ReduceAc ⟹ CertAtom in IH form (`certAtom_of_reduceAc_IH`), and the no-cut case (`certAtom_of_noCut`).
2. **New rungs, all in Lean (`B/RaiseLift.lean`)**, which push the decisive step down the ladder:
   - `ReduceAc ⟹ ReduceN` (`reduceN_of_reduceAc`).
   - `ReduceN ⟹ ReduceR` (`reduceR_of_reduceN`).
   - `ReduceR ⟹ CertAtom` in IH form (`certAtom_of_reduceR_IH`).
   - `ReduceN ⟹ CertAtom` in IH form (`certAtom_of_reduceN_IH`).
   - All three of ReduceAc, ReduceN and ReduceR are restatements of CertAtom, because their NoFix hypothesis is empty wherever CertAtom holds. The rungs differ in their NoFix-free relaxations:
     - RDA (ReduceAc's relaxation) is refuted at H8 and H12.
     - RTC (atom cut of F^T) is refuted at H8 and H12.
     - RN5 (atom cut of T∘nrm) is refuted at H12.
     - RN4 (ReduceN's relaxation) holds wherever the exact run finished (see the probes section).
3. **JLand moves from "[paper, one gap]" to proved:** `certAtom_of_JLand`. In W0, if J(y) = ⨆_{x∈Z} F(x,y) lands, then F has a μ-fixed atom.
   - Proof: raise every nonzero row to J (rows outside Z are free in `w0_of_T`), apply `certAtom_of_topRow` at x = ⊤, and lift with `fixed_of_raise`.
   - The frontier's gap ("lowering rows x ∉ Z below ⋁Z to F♭ must keep hk2") was an artifact of lowering. Raising removes it.
4. **The §295 design rule generalises.** The rule says `exitFixed_of_dom` takes any row x. In fact the dominating row need not be a row of F at all: `domCoLand_dom` accepts any monotone g ≥ F(q,·). Hence a μ-fixed atom of any raise G lifts (`fixed_of_raise`), with no Tb needed for G.
5. **ReduceN depends only on the descent skeleton.** By definition, envN's rows use only φ, Z and the descents (u_j(x))_j of the rows of Z. For a line-free atom c and high y, envN(c,y) = u_{J+1}(c), where J is the last index with y ≤ u_J(c).

## Reuse

- `w0_of_T`, `w0_facts`, `certAtom_of_atomCut`, `certAtom_of_noCut`, `certAtom_of_reduceA_IH` (IntervalCut, Normalize).
- `succSet` / `le_sInf_succSet` / `sInf_succSet_mono` (Normalize).
- `iter_antitone_of_le`, `eq_of_le_of_height_ge`, `tb_of_tight`, `ta_iff_lands`, `a_le_rowDesc`, `col_b`, `Rk_succ` (LateParent and below).
- `certAtom_of_topRow` (PairTrap), `exists_first_low` (StairB1).
- The new lemmas in `B/RaiseLift.lean`:
  - `iter_le_of_le`
  - `trap_dom`, `domCoLand_dom`
  - `a_bot_of_rowBot`
  - `fixed_of_raise`
  - `certAtom_of_raiseCut`
  - `envE`, `le_envE`, `envE_mono_y`, `envE_ta`
  - `upLines`, `envNv`, `le_envNv`, `envNv_mono_y`, `envNv_mono_x`
  - `envN`, `envN_bot`, `envN_hk2`, `certAtom_of_envCut`
  - `ReduceN`, `reduceN_of_reduceAc`, `certAtom_of_reduceN_IH`
  - `ReduceR`, `reduceR_of_reduceN`, `certAtom_of_reduceR_IH`
  - `joinZ`, `jRaise`, `certAtom_of_JLand`

Note: `trap_gen` already exists in ReflectTop with a different meaning (one restricted row), so the new versions are named `*_dom`.

## Lead programme: RN4, an atom cut of the envelope hull

**Candidate (conjectural, NoFix-free).** RN4 is ReduceN without NoFix:

> Every map F in W0 (+NSL) that is non-base and has a candidate cut has a candidate cut w that is an atom cut of envN F.

Here non-base means: N ≥ 2, at least 3 colours, a bad pair, a pair-join, and not bounded. These are the tester's `H`, `rd3`, `rdn`, `PJ` and `noUnb` conditions; base cases are handled by the base theorems on file.

Definition of `envN F`:
- Row ⊥ stays F(⊥,·).
- Rows outside Z, and above height 2, become ⊤.
- A line m ∈ Z gets E_m(y) = sInf succSet F m y = ⋀{u_{j+1}(m) : y ≤ u_j(m)} at high y, and F(m,y) at low y.
- An atom c ∈ Z with some line of Z above it gets ⋀_{lines m ∈ Z, m ≥ c} E_m(y).
- An atom c ∈ Z with no line of Z above it gets E_c(y).

**Conditional payoff (Lean, proved).**
- `certAtom_of_envCut`: F in W0, w an atom cut of envN F, and the IH on Iic w give a μ-fixed atom of F.
- `certAtom_of_reduceN_IH`: ReduceN in IH form gives CertAtom for every map.

Proof outline:
- envN is monotone (`envNv_mono_x/y`), raises every row (`le_envNv`), and keeps row ⊥ (`envN_bot`).
- envN is in W0 (`envN_hk2`):
  - Ta: an envelope lies below a landing descent (`envE_ta`).
  - Tb is inherited from F because envN ≥ F.
  - Finish as in `w0_of_T`.
- `certAtom_of_atomCut` applied to envN gives a μ-fixed atom q of envN. This is where the IH is used on (envN F)_w.
- `fixed_of_raise` lifts q:
  - p = λ_G(q) has height 2, because q ≤ F(q,p) ≤ G(q,p) ≤ p and q ≠ p.
  - `domCoLand_dom` with g = G(q,·) ≥ F(q,·) and Tb of F at q (from `tb_of_tight`) shows that F's row q reaches p.

To prove the target, then: prove RN4, or prove ReduceN using NoFix, with the base theorems covering the base cases.

**Placement.**
- ReduceAc ⟹ ReduceN ⟹ ReduceR ⟹ CertAtom, all in IH form and all in Lean.
- Among the relaxations: RDA (refuted) ⟹ RTC (refuted) ⟹ RN5 (refuted) ⟹ RN4. An atom cut of F is one of F^T, one of F^T is one of N5, and one of N5 is one of envN, because the row values increase in that order.
- RN4 is strictly weaker than each refuted relaxation on the stored counterexamples: every RDA/RTC/RN5 SAT model has envN atom cuts, usually at every candidate cut (`B/runs/replay_all.txt`).

**Testability.**
- RN4 is finitely refutable and not vacuous. Its hypothesis has models: 6 lattices, namely the lattices where the mutant RTCn is SAT.
- ReduceN itself is vacuous here (NoFix); RN4 is its relaxation, with NoFix dropped.
- RN4 never concludes a μ-fixed atom, so it is not caught by the testability trap.

**Hypothesis world.** W0 + NSL, non-base, with a candidate cut. The branches reached by the refuted relatives are a, b and g (see the cex coordinates).

**Counterexample anatomy (unknown), and room.** A counterexample needs every candidate cut w to carry an envelope violator (c,y):
- For a line-free atom c: the first element of c's descent that is not above y meets w only below c.
- For an atom c with lines above it: the same for the meet of the line envelopes.

Every RTC and RN5 failure found was repaired by an envelope: of lines for RTC, of line-free atoms for RN5. The smallest hypothesis model is |L| 28, H8, width 8 (`B/cex/RTC_planted8_l2.json`).

**Room reached by exact runs.** Each corpus is "candidate failures / hypothesis lattices":

| Corpus | RN4 |
|---|---|
| H12, widths 11–13 (`file hits hits2 s281 push`) | 0/4, with #5 silent at the cap |
| H8, widths 8–10 (`planted 8 7 11 8 3 maxn 40`) | 0/1 |
| H8, width 14 (planted lattice #5) | 0/1 |
| H10 (`lpath 10 4 5 6 6`) | no hypothesis models, so silent |
| H13 (push lattices #10–13) | no hypothesis models, so silent |

**Mode.** Signature inversion: the IH is used on a constructed global map, and the cut is asked of that map. The mechanism is a normal form (canonical raise) plus a transfer lemma.

**Limit.**
- ReduceN, like ReduceAc, is equivalent to CertAtom. The leverage lies in the relaxation, which may be provable without NoFix; nothing guarantees that it is.
- RN4 holds provisionally on only 5 hypothesis lattices, and is silent on one H12 lattice at the solver cap.

**Decisive open step (named).** **RN4 (EnvCut):** in W0, non-base, with a candidate cut, some candidate cut w satisfies, for every atom c ∈ Z below w and every high y ≤ w: E^c(y) ⊓ w ≰ c. Here E^c is the meet of the line envelopes above c, or c's own envelope if no line of Z lies above c.

- This is a statement about descents and one cut only.
- If RN4 is false, the fallback is ReduceN with NoFix, or ReduceR with a different raise.

## Other programmes

**P2. ReduceR: choose the raise (conditional lemma in Lean; needs direct proof).**
- Candidate: in W0 ∧ NoFix with a candidate cut, some raise G of F (G ⊥ = F ⊥, atom rows raised, G ∈ W0) has an atom cut.
- Payoff: `certAtom_of_reduceR_IH`, in Lean.
- Placement: the weakest rung; ReduceN ⟹ ReduceR.
- Testability: needs direct proof. ∃G is second order, so specific raise families are tested instead. Two families are on file:
  - envN (programme 1).
  - The constant raise to J. With it, `certAtom_of_JLand` gives CertAtom with no cut at all when J lands. The open case is therefore JT, where J does not land; per the frontier, the minimal counterexamples are JT.
  - Samples: J-raise is in W0 on 185/736 stored W0 models (`B/probes/raise_check.py`). Samples only.
- Mode: set-aside reversal. §295 recorded "a virtual landing row above 𝒜 suffices" but kept it to rows of F, and the JLand gap came from lowering. Raises remove both restrictions.
- Limit: Ta is the only constraint on a raise, but monotonicity in x ties the atom rows to the rows of the lines above them.
- Open step: a raise between envN and J. One option: raise only the rows of Z below w, keeping Ta, and choose the raise per violator.

**P3. Local repair on Iic w (V1/V3; samples only; collapses onto P1 plus a lift obstacle).**
- Construction: on Iic w, replace violator rows by the meet of restricted line rows (V1), or by restricted envelopes (V3).
- Samples:
  - V3 has a good cut on 594/594 stored W0 N ≥ 2 models and on all 8 SAT dumps.
  - V1 fails on 3 of the 4 RTC dumps.
- Obstacle: the lift of a repaired fixed atom needs Tb_w in F_w at that atom, which is exactly what fails at a violator. On samples (`B/probes/explore4.py`), the lift holds 15/15 with Tb_G and fails 16/20 without it.
- The global raise avoids the obstacle, because F has Tb everywhere. So P3 is subsumed by P1 unless someone proves a "VirtualReflect" with Tb_w at the repaired atom.
- Status: needs direct proof, low priority.

## Probe scripts (encodings in words)

**Tester `B/probes/ks35.py`.** A verbatim copy of `experiments/amalgamation/brief335/probes/ks_probe34.py`, patched by `B/probes/patch35.py` and `B/probes/patch35b.py`; every anchor was asserted to match exactly once. `B/probes/ks35_r1.py` is the run-1 state. The environment variable `KS_SOLVER` selects the pysat solver.

World: guards `w0` (every Z row lands, Tb at every Z row, plus the standing a(⊥)=⊥, ZT and n1), `nsl`, `H` (a bad pair), `rd3` (≥ 3 colours), `rdn` (N ≥ 2), and `rdc` (some candidate cut: φ(⊤) ≤ w, w high, w ≠ ⊤). The flag noCG is used.

The columns all have the form "SAT = such a model in which no candidate cut is an atom cut of X":

| Column | X | Encoding of a violator (c, y, w) |
|---|---|---|
| `RTC` / `RTCn` (RTCn adds the `nsl` guard) | F^T: atoms with lines of Z above get the meet of those line rows | for every witness u ≤ w of height ≤ 2, u ∉ {⊥, c}: either some line m ≥ c has Z(m) and u ≰ F(m,y), or c has no line of Z above (`nl(c)`) and u ≰ F(c,y) |
| `RN5` | T∘nrm | as RTC, with "u ≰ F(m,y)" replaced by "∃ j < h(⊤): y ≤ u_j(m) ∧ u ≰ u_{j+1}(m)", using the tester's descent variables D(x,j,u) |
| `RN4` | envN | as RN5, and also with line-free atom rows enveloped |
| `RDAc` (mutant) | F itself | ReduceAc's own relaxation (rdA) in the W0 world |

- RN4 and RN5 carry implied redundant guards (rN5 and rdT): an atom cut of F^T is one of N5, and one of N5 is one of envN, so RN4 SAT ⟹ RN5 SAT ⟹ RTCn SAT.
- Every SAT model passes `check()`, the tester's definitional semantics: `_FT`, `_env`, `_FN`, `_cutT`, `_cutN`.
- Every SAT model was then replayed by `B/probes/replay35.py`, an independent definitional checker built on `bank.M`. It computes AC/V1–V5 at every cut and confirms that `bank.M.w0` is True. Output: `B/runs/replay_all.txt` and `B/runs/replay_r1.txt`.

**Report lines.**

```
RTC (cut of F^T) | H12/H13 file hits hits2 s281 push, 14 lattices, |L| 40-59, H12 (w10-13) + H13 (w10) (exact, run 1) | exists F: W0 non-base with candidate cut and no candidate cut an atom cut of F^T | 4 (#2,#3,#5,#7) | 4 | RDAc 4 -> REFUTED (also planted #2 |L|28 H8 w8, planted #5 |L|43 H8 w14)
RN5 (cut of T o nrm) | same corpus (exact, run 2, per lattice) | same form with N5 | 4 (RTCn SAT #2,#3,#5,#7) | 2 (#3,#5) | RTCn 4 -> REFUTED
RN4 (cut of envN; LEAD) | same corpus (exact, run 2) | same form with envN | 4 | 0 (#2 by implication from RN5 UNSAT, #3 UNSAT in 577 s MapleChrono, #7 UNSAT; #5 hit the 590 s cap with 7 solvers) | RN5 2, RTCn 4 -> holds with power on 3 lattices (provisional), silent on #5
RN4 | width planted 8 7 11 8 3 maxn 40, 5 lattices |L| 28-36 H8 w8-10 (exact, run 3) | same | 1 (#2) | 0 | RTCn 1, RN5 0 -> holds with power (RTCn) on 1
RN4 | H10 lpath 10 4 5 6 6, 6 lattices |L| 32-51 w8-13 (exact, run 4) | same | 0 | 0 | RTCn 0 -> silent (no hypothesis model with power)
RN4 | width push planted 8 7 11 8 3 #0,#5,#6, |L| 49/43/59 w13/14/14 (exact, run 5) | same | 1 (#5) | 0 | RTCn 1, RN5 0 -> holds with power on #5; #0, #6 silent (cap)
RTC (V2) | 736 stored W0+n1 models (samples only) | some cut is an F^T atom cut | 584 | 0 | AC 3 -> samples only (later refuted exactly: samples did not reach the failing case)
RN4 (V4) | 736 stored + 8 SAT dumps (samples only) | same | 594 | 0 | V5 2 -> samples only
RaiseLift sanity | 736 stored (samples only) | mu-fixed atoms of F^T / N / J-raise lift | 736 / 736 / 185 W0 | 0 | -> samples only (now a Lean theorem)
```

Budget: 5 exact runs, all used (runs 1–5 above), with the lead reserved in runs 2–5.
- Runs that hit the cap are reported as silent.
- In runs 2–5 I ran up to 4 jobs in parallel; the frontier's corpora note asks for at most 2. This may have inflated wall times near the cap; the verdicts are unaffected.
- Run logs are `B/runs/r1_*` through `B/runs/r5_*`; the dumps are `B/runs/ks_*.json`.

**Samples-only scripts.** All read `B/runs/pool_w0.json`, which `B/probes/pool.py` builds from every stored model under `experiments/amalgamation`: 8025 distinct models, of which 736 are W0+n1.
- `cutlib.py`, `show.py`.
- `explore1.py`: cut census.
- `explore2.py`–`explore4.py`: meet repair and the lifts.
- `explore5.py`: RC1, the Cert1 at a self-landing restricted line with the hTbL hypothesis; 2663/2663.
- `explore6.py`, `explore7.py` and `explore8.py`: the notions AC/V1–V5, at φ(⊤) and at maximal cuts.
  - Neither φ(⊤) nor "every maximal cut" is canonical for V4: 8 failures each, so the "some cut" form is needed.
- `raise_check.py`.

## Pushes owed (RN4 is provisional)

- **Height.** H13 has no hypothesis models in push (#10–13), and H10 lpath has none either. Corpora with W0 non-base models at H13 and above are needed.
- **H12 lattice #5** (|L| 59): unresolved at the 590 s cap with CaDiCaL 1.5.3/1.9.5, MapleChrono, Glucose 4/4.2, Lingeling, MergeSat3 and MiniSat. Try a longer cap, or an encoding of the envelopes through the exact-descent variables `e(x,j,z)`.
- **Width.** Planted lattices #0 (w13) and #6 (w14) are silent at the cap; RTCn has power on #5 (w14).
- A second, independent encoding of RN4 (the worker's).

## Already failed (do not repeat)

- Cut-flatness of F itself, in every form: RDX, RDXa, RDA (W0N), FXA (§335), and RDAc in W0, 4/14 at H12 (this brief).
- Global top normal form F^T: RTC is refuted at H8 (|L| 28) and H12.
- Lines-only envelope T∘nrm: RN5 is refuted at H12.
- ViolFix (it concludes a fixed atom, so it is untestable).
- Sink-local certificates (§332–§334).
- Every ⊥-anchored location. See frontier §4.

## Hard constraints

- NoFix is needed outside a sink (s281).
- Never test "μ-fixed atom below something ≥ φ(⊤)".
- Tb at line rows is used only through NSL / λ(m) ≰ m. envN needs no Tb at lines beyond F's, because it is a raise.
- Rows outside Z are free (`w0_of_T`).
- The lift in `fixed_of_raise` needs Tb of the *base* map at q. This is why global raises work and local repairs (P3) do not.

## Formalization order

1. The audit lemmas (done in `B/RaiseLift.lean`):
   - `domCoLand_dom` → `fixed_of_raise` → `certAtom_of_raiseCut`
   - `envN` (monotone, raise, W0) → `certAtom_of_envCut` → `reduceN_of_reduceAc`, `certAtom_of_reduceN_IH` → `ReduceR`
   - `certAtom_of_JLand`
2. Worker:
   - Move these into `lean/Mordor/` (e.g. `RaiseLift.lean` importing IntervalCut and PairTrap). Rename if `*_dom` names clash.
   - Then `lineCert` with the weak hypothesis hTbL (see correction 5).
   - Then an attempt at RN4 for line-free atoms first: the descent-only condition E_c(y) ⊓ w ≰ c.
3. No sorry and no new axioms.

## Expected report (worker verdicts)

- P1 (RN4/ReduceN):
  - `normal form`, for the Lean rungs ReduceAc ⟹ ReduceN ⟹ ReduceR ⟹ CertAtom.
  - `provisional`, for RN4, pending an independent encoding and pushes.
  - Bank the RTC and RN5 refutations (`B/cex/`).
- P2 (ReduceR / JLand): `conditional lemma`, with JLand now `proves` its rung.
- P3: `collapses onto P1`, unless a VirtualReflect with Tb_w at the repaired atom is found.

## Frontier corrections

1. **JLand is proved** (`certAtom_of_JLand`), not "[paper, one gap]". The lowering approach is unnecessary. The frontier's remark that minimal counterexamples are JT is now backed by a theorem: a W0 map with no μ-fixed atom must have a J that does not land.
2. **Design rule §295 is stronger than stated.** The dominating row may be any monotone g ≥ F(q,·), not only a row of F (`domCoLand_dom`). Hence μ-fixed atoms of any raise lift (`fixed_of_raise`).
3. **The ReduceAc relaxation is refuted below H12.**
   - At H8: |L| 28, width 8, N 2, branch b (planted 8 7 11 8 3 #2; `B/cex/RTC_planted8_l2.json`, which also refutes RDA because F^T ≥ F).
   - In the W0 world (not only W0N): RDAc 4/14 on the H12/H13 push corpus, including push #7 (H12, w13). It has no models on the 4 H13 lattices.
4. **The IH is wider than its statement.** `certAtom_of_reduceA_IH` proves CertAtom by induction over all lattices β with height(⊤) ≤ n, so the IH could expose every lattice of smaller height, not only Iic w.
5. **`lineCert` / `trap_restrictLine` hypothesis is stronger than used.**
   - `hTbA` (Tb_w at all atoms below m) is used once, at c = φ(y) ≤ m with F(m,y) ⊓ w = c.
   - The weak form "F(m,y) ⊓ w is not an atom of Z below m, for high y ≤ w" (hTbL) suffices.
   - Samples: with hTbL, RC1 holds 2663/2663; without it, 12 failures.
6. **"Other reductions (upper intervals [a, ⊤]) need their own step lemma".** For a ∈ Z and F^a = F ⊔ a on [a, ⊤], Tb at a gives Z^a ⊆ {a} ∪ {lines of Z above a}, which has interval height ≤ 1. So n1 fails there, and the IH on upper intervals of this form is vacuous.
7. **Samples vs exact.** F^T atom cuts held on 584/584 stored W0 N ≥ 2 models and were refuted by the first exact run. This is another instance of "samples as evidence"; the stored models never reached the failing case.
8. **Process.** The corpora note's "run at most 2 jobs in parallel" was exceeded (up to 4) in runs 2–5.
9. **Naming.** `trap_gen` (ReflectTop) is a restricted single-row trap, not the dominated-row generalisation. The frontier text "trap_gen" in §335 is correct, but the new two-row versions should not reuse the name.
