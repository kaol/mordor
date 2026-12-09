# Brief run 34: restriction induction (a global argument that never selects a sink)

## Repository and pin

- /home/user/mordor at c69f0c4. The research log is docs/rounds/26-v3.7.md, with §34.3z³²⁹–³³⁴ placed before "## 34.4". Lean sources are in lean/Mordor/.
- Brief directory: /tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/. It holds:
  - brief.md (this file);
  - ReflectTop.lean, which compiles against a scratch copy of the repo synced to c69f0c4;
  - probes/ (scripts), runs/ (run logs and SAT dumps) and cex/ (counterexamples).
- Nothing in the checkout was modified.

## Mission

Each refuted certificate computed an element inside one fix-free sink. This brief does the opposite:
- it **cuts the whole lattice at an element w of the interval [φ(⊤), ⊤)**;
- it **lets the fixed atom of the smaller model F_w = F ⊓ w come from anywhere** (no sink, colour or K-edge is ever selected);
- it **reflects that atom back to F**;
- it argues by induction on h(⊤).

## Frontier (used here; checked at source)

### Definitions

- L is a lattice of finite height, and F : L → L → L is monotone in both arguments.
- φ = F(⊥,·) and Z = φ⁻¹(⊥). The descent of row x is ⊤, F(x,⊤), ….
- λ(x) is the first descent element of height ≤ 2. U_x is the last descent element of height ≥ 3.
- An atom q is **μ-fixed** when q ∈ Z, λ(q) ∉ Z and φ(λ(q)) = q.
- **CertAtom** means some μ-fixed atom exists. It is defined as `CertAtom F H` in lean/Mordor/Normalize.lean, with hypotheses a(⊥)=⊥, R_2 tight, ⊤ ∉ R_2, and n1.
- **W0** is a(⊥)=⊥ + ZT + (T) at the rows of Z + n1 + h(⊤) ≥ 3, where:
  - Ta means the row lands;
  - Tb means F(x,y) ≰ x at every high y;
  - the equivalence of this list with W0 is `w0_of_T` in Normalize.lean.
- **W0♭** is GoodTop's world (`GoodTop`, LateParent.lean:5979):
  - Ta at the rows of R_1;
  - Tb only at the atom rows;
  - ZT, n1 and h(⊤) ≥ 3.
- **W0N** (§332) is W0♭ plus "no height-2 row m of Z has λ(m) ≤ m".
- Restriction: for w with h(w) ≥ 3 and w < ⊤, **F_w(x,y) = F(x,y) ⊓ w** on [⊥, w]. Its descents start at w, and λ_w is its landing.
- A **candidate cut** is a high w < ⊤ with φ(⊤) ≤ w. Then Z_w = Z ∩ ↓w, and φ_w = φ on ↓w.
- **Base**: one of these holds:
  - N = 1;
  - the colours are bounded in Z;
  - Thin (no PJ);
  - at most two colours;
  - hint;
  - ⊤ is the only high element.
- The base theorems are:
  - `certAtom_N1` (PairTrap.lean:348);
  - `certAtom_of_boundedAtoms` (PairTrap:365);
  - `certAtom_of_thin` (ThinColour:306);
  - `certAtom_of_le_two_colours` (TwoColourShadow:206);
  - `certAtom_of_hint` (PLSTrap:210).

  Every one of them assumes R_2 tightness (`hk2`).

### Lean facts used, all at c69f0c4

- `goodTop_of_certAtom` (Normalize.lean:155). If every monotone map on α satisfies CertAtom, then F satisfies GoodTop: in W0♭ with no μ-fixed atom, some height-2 m ∈ R_1 has (F m)^[i] ⊤ = m.
  - Its proof normalises the height-2 rows (`nrmHom`).
  - `nrmHom` keeps the zero fibre and every descent of a row of Z, and lands in W0.
- `selfLow` (LateParent:5955): in W0♭, λ(m) ≤ m at a line forces λ(m) = m.
- `trap_of_tb` (LateParent:5562). `w0_of_T`, `mem_one_iff` (Normalize).

### Exact open target

CertAtom for every F in W0. Equivalently, W0 ∧ NoFix has no model.

### State after §334

- Every sink-local certificate is refuted at H12. The banked models are s332_*, s333_scmin_s281lat_h12 and s334_bcert_kedge_tall12_h12.
- UFix is live (one encoding). NoLineClosed and NoAtomCycle≥3 are untested as standalone statements.

## Ladder audit

1. **UFix, global form, is a restatement.** "Some colour c anywhere has a μ-fixed atom q ≤ U_c" is equivalent to CertAtom in all of W0. Proof:
   - Let q be μ-fixed. Then q is a colour, since q = φ(λ(q)) is a φ-value and an atom of Z.
   - Suppose i(q) ≥ 2. Each descent element u_j with j < i(q) satisfies u_j ≥ λ(q), so u_{j+1} = F(q,u_j) ≥ φ(u_j) ≥ φ(λ(q)) = q. Hence U_q ≥ q.
   - If i(q) = 1, then U_q = ⊤.
   - So c = q witnesses the global form.

   UFix's only content is that the c it names is a member of the fix-free sink, and no lemma on file turns a sink member's last high into a fixed atom. The frontier's own wording ("under NoFix it IS CertAtom") is weaker than the fact.
   - Samples: the 632-model pool, runs/ufix_audit.txt.
   - UFix held on all 114 fix-free sinks.
   - "every c ∈ S" fails on 7 sinks.
   - For the good members c, λ(c) ⊔ q is a Cert1 row in 218/227 cases.
2. **Extremal rows are no certificate.** The selectors tested over Z∖⊥, over the lines and over the colours were max/min of: the landing index, h(U), h(λ); the order-maximal and order-minimal U; and the order-maximal and order-minimal λ. Samples, runs/extremal_pool.txt:
   - every non-trivial selector fails on 40–600 of 632 W0 models;
   - the four survivors (Col/Z with the order-max λ, or max h(λ), "some" form) are restatements, because the witness is q's own row;
   - "U_c ≥ a Cert1 row for every colour" fails on 20 models;
   - the same "for every non-fixed colour" fails on 128.
   - Stored-model refutations are definitional.
3. **TopRow is dead as a route.**
   - 104 of the 632 W0 models have no row that is a TopRow witness, even after replacing F by its minimal extension F♭ on rows outside Z (runs via probes/explore.py).
   - TopRowAnyF fails on s334.
   - So `certAtom_of_topRow'` cannot be the last step of a proof. It remains the base for "the joint row lands" (Programme 2).
4. **K-potentials are impossible.** Fix-free sinks exist in W0 (s281, s334), so any potential confined to the colour digraph has fixed points without fixed atoms. NoFix must act outside K.
5. **W0N is the target's own world, not new information.** By `goodTop_of_certAtom` + `selfLow`, CertAtom for all maps implies W0N ∧ NoFix = ∅ (a self-landing line is excluded by W0N). So "Tb at the lines is used only through λ(m) ≰ m" is already a Lean theorem for the target.
   - Exact check: NFN (W0N ∧ NoFix) 0/6 at H12.
   - Mutant NFA (W0N without NSL) 6/6. Its NoFix models satisfy N1, Bounded, Thin or hint, so the base theorems genuinely need the line conditions.

## Reuse (real names)

- ReflectTop.lean (brief dir, new): `trap_from`, `restrict_iter_eq`, `reflect_top`, `reflect_top_restrict`. The axioms are propext, Classical.choice and Quot.sound; `restrict_iter_eq` uses only propext and Quot.sound.
- Repo: `trap_of_tb`, `goodTop_of_certAtom`, `certAtom_of_goodTop`, `selfLow`, `nrmHom` / `nrm_desc` / `nrm_bot`, `w0_of_T`, `mem_one_iff`, `ta_iff_lands`, `exists_first_low`, `height_strictMono`, and the five base theorems above.
- Restricted descents satisfy u′_j ≤ u_j. Therefore:
  - Ta, ZT and a(⊥)=⊥ are inherited by F_w at a candidate cut;
  - landing of the rows of Z is inherited.

  These are paper facts and the first formalization targets.

## Lead programme P1: restriction induction

### Candidate (two lemmas; conjectural)

**ReflectΦ.** Assume:
- F is in W0;
- w is a candidate cut (h(w) ≥ 3, w < ⊤, φ(⊤) ≤ w);
- q is an atom of Z with q ≤ w;
- Tb_w holds at q: for every y with h(y) ≥ 3 and y ≤ w, F(q,y) ⊓ w ≰ q;
- q is μ-fixed in F_w: λ_w(q) = p with φ(p) = q.

Then q is μ-fixed in F.

**ReduceΦ.** Assume F is in W0 ∧ NoFix with N ≥ 2, colours unbounded in Z, some PJ, at least three colours, and hint failing. Then some candidate cut w is **flat**:
- (i) for every atom x ∈ Z with x ≤ w and every high y ≤ w, F(x,y) ⊓ w ≰ x;
- (ii) for every line m ∈ Z with m ≤ w, λ_w(m) ≰ m.

### Conditional payoff (paper proof: ReflectΦ ∧ ReduceΦ ⟹ CertAtom)

Induction on h(⊤). Take F in W0 with NoFix.
1. If h(⊤) = 3, then φ(⊤) has height ≤ 2. Every colour lies below φ(⊤) ≤ λ(x) for every x, so hint holds and `certAtom_of_hint` gives a contradiction.
2. If a base condition holds, the base theorem gives a contradiction.
3. Otherwise ReduceΦ gives a flat cut w. On [⊥,w], F_w is monotone, and:
   - a_w(⊥) = ⊥, Z_w = Z ∩ ↓w, ZT, Ta at the rows of Z_w, and h(w) ≥ 3 all hold;
   - Tb holds at the atom rows of Z_w by (i).

   If Z_w contains a line, then F_w ∈ W0♭.
4. The induction hypothesis is CertAtom for every monotone map on [⊥,w], whose height is h(w) < h(⊤). Apply `goodTop_of_certAtom` with α := Set.Iic w. Suppose F_w had no μ-fixed atom: then some line m ≤ w would satisfy λ_w(m) = m, which (ii) forbids. So F_w has a μ-fixed atom q.
5. q is an atom of Z below w, and Tb_w holds at q by (i). ReflectΦ makes q μ-fixed in F, contradicting NoFix.
6. If Z_w has no line (n1 fails for F_w), the step needs the thin variant named below (formalization step 3).

### Placement

ReflectΦ ∧ ReduceΦ ⟹ CertAtom (above). In the other direction:
- CertAtom ⟹ ReduceΦ vacuously (its hypothesis is empty);
- ReflectΦ is independent of the target (it is a statement about all W0 models).

The new rung is **CertAtom ⟸ ReduceΦ** given ReflectΦ. It is a conditional lemma whose hypothesis is a contradiction-mode statement.

### Testability and hypothesis world

**ReflectΦ** is finitely refutable in W0 with no NoFix. Exact result: **provisional**.
- RFX 0/6 on the six H12 lattices with fix-free closed colour sets (|L| 40–59, width 10–11).
- The nearest relatives fail 6/6:
  - RFXn = ReflectΦ with Tb_w dropped. It was believed on 2088 samples (my brief-run samples, reflmut.py) and is refuted exactly; see cex/rfxn_reflect_without_tbw_h12.json.
  - RFnP = φ(⊤) ≤ w dropped.

So Tb_w at q is used. This matches the proof shape below.

**ReduceΦ** is **vacuous here**, because W0 ∧ NoFix has no model (vacuity map; NFN 0/6 at H12). The relaxation is to drop NoFix. Results:

| relaxation | statement | result |
|---|---|---|
| RDX | full cut: Tb_w at every row of Z below w, W0 | **refuted** 3/6 exact (lattices #2, #3, #5; cex/rdx_fullcut_w0_h12.json) |
| RDA | atom cut: (i) only, in W0N | **refuted** 3/6 exact; one of its models is W0 (cex/rda_atomcut_w0n_h12.json) |
| FXA | (i) with an exception for violators that are μ-fixed atoms | **refuted** 3/6 exact; the #5 model is W0 (cex/fxa_fixcut_w0_h12.json) |
| ViolReach | every atom violator of Tb_w at every candidate has a μ-orbit reaching a fixed atom | **refuted**: 12 violators in stored pool models, definitional (runs/w0pool.json #3, #500, #539, #549, #563, #602) |
| MuCutN | some candidate whose atom violators of (i) and line violators of (ii) all have μ-orbits reaching a fixed atom | holds on all 632 pool models and on all 15 SAT dumps of this brief (**samples only**) |

MuCutN's exception filter is nearly empty of content: in 518 of 632 models every element of Z reaches a fixed atom. So the relaxation result says little.

**Where NoFix is used (anatomy of every refuting model).**
- At each candidate w, the Tb_w violators at atom rows are atoms whose μ-orbit ends at the μ-fixed atom.
- In fxa_fixcut_w0_h12, every candidate w ∈ {30,39,43,48,51} is violated at colour 4 (μ-orbit ends at fixed atom 2), and w ∈ {49,52,55} at atoms 1 and 7.
- So the proof of ReduceΦ must show: **if every candidate cut has an atom violator, a μ-fixed atom exists**.
- This is a statement over the whole interval [φ(⊤), ⊤), not over a sink.

### Counterexample anatomy (what would refute ReflectΦ)

- A W0 model with a candidate cut w.
- An atom q ≤ w whose restricted descent lands at p ∉ Z with φ(p) = q.
- Tb_w holds at q, while row q's descent from ⊤ lands somewhere else.
- This needs a descent of q that passes above w before landing, so F(q,⊤) ≰ w. The case F(q,⊤) ≤ w is proved (`reflect_top`).
- Smallest coordinates seen for the Tb-free failure: |L| 40, H 12, width 10.

### Mode, limit and the decisive open steps

Mode: signature inversion (global cut and induction).

Limit:
- the programme does not say which w to cut;
- ReduceΦ in its NoFix form cannot be supported by finite search.

**(a) ReflectΦ, general case.** The claim's induction runs as in `reflect_top`. The case analysis leaves one configuration, with u_j the F-descent of row q from ⊤:
- an index i0 with u_{i0} ⊓ w = p and φ(u_{i0}) = q;
- u_{i0+1} ⊓ w = q;
- u_{i0+1} ≰ w.

The named step: from Tb_w at q, apply `trap_from` to F_w started at w (post-fixed, since F_w(q,w) ≤ w) to exclude this configuration. That is, show that row q's F-descent does not leave ↓w after its restriction has reached p. **Measure**: the index j of the F-descent, which strictly increases up to i(q) (finite by `NoChain`).

**(b) ReduceΦ.** "If every candidate cut has an atom row violating Tb_w (or a line with λ_w(m) ≤ m), then a μ-fixed atom exists." Needs direct proof. No order or measure is known.

## Programme P2: joint-row normal form (JT)

### Candidate

Let J(y) = ⋁_{x∈Z} F(x,y), and let g be its greatest fixed point below ⊤.

**JLand (paper).**
- If J's descent from ⊤ reaches height ≤ 2, then CertAtom holds.
- Proof: the frontier's design rule says rows outside Z are free (`w0_of_T`), and `exitFixed_of_dom` / `certAtom_of_topRow` accept any landing row above the colours. The virtual row x̂ = ⋁Z, with F(x̂,·) := J, lies above every colour and lands, so TopRow applies. (The monotone insertion of the row is the formalization step.)

**JCut (conjectural).** If g < ⊤ and g is high, then g is a candidate cut whose restriction is W0 (Tb included) or thin, and it reflects.
- Samples: jt.py and jtwhy.py over the 632-model pool. J lands in 168 models; g is high and below ⊤ in 388, and every one of those restrictions is W0-or-thin and reflects.

### Payoff

A minimal counterexample is **JT**: J(⊤) = ⊤, meaning the rows of Z jointly cover ⊤ at every step.
- s334 is already JT.
- So are the three RDX refuting models (Jgfp = ⊤).

### Placement

A normal form under P1's induction. JCut is the special cut w = g of ReduceΦ, and holds there.

### Status

- JLand: paper.
- JCut: samples only. It was not run exactly (out of budget). Its natural exact column is RDX restricted to w = g.

### Limit

JT models are where ReduceΦ is hard. The normal form removes the easy cases, not the hard ones.

## Programme P3: self-landing-line reflection (alternative to condition (ii))

### Candidate

Assume F is in W0 ∧ NoFix, w is a candidate cut satisfying (i), and a line m ≤ w of Z has λ_w(m) = m. Then F has a μ-fixed atom. Equivalently, under NoFix, condition (ii) is automatic at any cut satisfying (i).

### Payoff

ReduceΦ only needs condition (i), since step 4 of P1 then excludes the self-landing alternative of GoodTop.

### Testability

Vacuous here.
- Relaxation LineReach ("m's μ-orbit reaches a fixed atom") is **refuted** by stored pool model #500 (w = 21, line 9; samples, definitional).
- The relaxation "condition (i) alone exists", which is RDA, is refuted exactly.

### Status

Needs direct proof. Listed so that the worker sees that both halves of the flat cut were tested.

## Probe scripts (probes/)

### ks_probe34.py

Built by patch34.py from experiments/amalgamation/ks_probe.py @ c69f0c4. Every anchor is asserted to match exactly once. The world is the base encoding: down-set F, ZT, a(⊥)=⊥, n1, colour rows land with Tb, and the `w0` guard (every Z row lands, Tb at every Z row other than ⊥). Columns:

- **RFX** = guards w0, rfx, rfP, rfT.
  - A one-hot selected high w < ⊤ and a selected atom q ∈ Z with q ≤ w.
  - The restricted descent is Dw(j,u) ⟺ u ≤ w ∧ u ≤ F(q, e_j), with e_j the unique element of the down-set Dw(j).
  - It lands within h(⊤) steps, at a p with φ(p) ⊓ w = q.
  - q is not μ-fixed in F.
  - rfP: φ(⊤) ≤ w.
  - rfT: Tb_w at q, with witnesses of height ≤ 2.
- **RFXn** drops rfT. **RFnP** drops rfP.
- **RDX**: guards w0, H (hint fails), rd3 (a third colour), rdn (t_2 ≠ ⊥), rdx. Run without noPJ/noUnb, so a PJ and unbounded colours are present. For every high w < ⊤, either φ(⊤) ≰ w or some (x,y) with x ∈ Z∖⊥, x ≤ w, y high ≤ w has F(x,y) ⊓ w ≤ x. Witnesses u are restricted to height ≤ 3, which is exact by a chain argument.
- **RDXa**: the same clause with one more escape, "some atom q ≤ w of Z with F(q,⊤) ≰ w" (no AtomCut).
- **NFN** = W0N ∧ NoFix (guards w0L, w0A, nsl, NF). **NFA** = W0A ∧ NoFix.
- **RDA** and **RDXN**: RDX in W0N with the atom-row violators only (RDA) or all rows (RDXN).
- **FXA**: RDA whose violators must be non-μ-fixed atoms (one-sided variable rnf).

Semantics are fixed in `check()` (definitional, full table). Every SAT model is asserted equal by `check`.

### Validation

- pin34.py pins F to stored models and compares encoding with check. Zero mismatches on 80 + 250 + 200 + 120 pool models, on the bank models and on the dumps.
- bankrep34.py replays all 127 banked models. RFX, RFXn and RDX are false on all of them; RFnP is true on 3, RDXa on 2 (including s334).
- replay34.py replays every SAT dump through brief332's mdl.py (independent code). All are monotone, and all are W0 or W0N as claimed. The witnesses (w, q, P, T) are re-found.

### Samples-only scripts

pool.py, explore.py, extremal.py, ufix_audit.py, umin.py, reduce.py, reduce2.py, jt.py, jtred.py, jtwhy.py, irred.py, irred2.py, chain.py, reflmut.py, redtype.py, cutflat.py, fixcut.py, fixcutn.py, mucut.py, violreach.py, show.py.

### Running

From runs/:
```
PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation
python3 ../probes/ks_probe34.py COLS file hits.json hits2.json s281.json FLAGS part i 3
```
The three corpus files are copies of experiments/amalgamation/direct334/{hits,hits2,s281}.json: six lattices, all H12, |L| 47, 46, 44, 48, 40, 59, width 10–11.

### Report lines (exact unless marked)

All runs are on the same corpus: hits + hits2 + s281, exact, H12, width 10–11, 6 lattices. Each run is per lattice, ∃F.

| candidate | quantifier / SAT means | flags | candidate failures | mutant failures | verdict |
|---|---|---|---|---|---|
| **RFX** (ReflectΦ, lead) | SAT = W0 model + (w,q) violating ReflectΦ | noCG noPJ noUnb | **0/6** | RFXn (Tb_w dropped, nearest relative) 6/6; RFnP 6/6 | **provisional** (holds with power at H12/width 11) |
| **RDX** (ReduceΦ full cut, NoFix dropped) | SAT = non-base W0 model with no full cut | noCG | **3/6** | RDXa 5/6 | **refuted** |
| **NFN** (CertAtom in W0N) | SAT = W0N ∧ NoFix model | noCG noPJ noUnb | 0/6 | NFA (NSL dropped) 6/6 | holds with power; a restatement of the target (audit item 5) |
| **RDA** (atom cut, W0N) | SAT = non-base W0N with no atom cut | noCG | **3/6** | RDXN 6/6 | **refuted** (one W0 model) |
| **FXA** (atom cut with fixed-atom exception) | as RDA, violators non-fixed | noCG | **3/6** | RDA 3/6 | **refuted** (the #5 model is W0) |
| MuCutN (relaxation of ReduceΦ) | samples only | — | 0 on 632 pool + 15 dumps | ViolReach fails 12 | samples only; filter weak |
| JCut (P2) | samples only | — | 0 on 388 | — | samples only |
| UFix global / extremal selectors | samples, plus restatement proof | — | — | — | restatement / refuted (audit) |

Budget: 5 exact runs, each over the 6-lattice corpus in three `part` invocations. Run 1 (RFX) was the lead's. Logs are runs/r1_rfx_p*.txt, r2_rdx_p*.txt, r3_nfn_p*.txt, r4_rda_p*.txt and r5_fxa_p*.txt.

### Pushes owed (RFX)

- Width ≥ 12 (roomy.json carries width up to 16).
- H13 (`tall 13 4 * 8` in roomy.json).
- Longer restricted descents (lattices where i(q) − i_w(q) ≥ 2).
- A second, independent encoding by the worker.

## Already failed (do not repeat)

- Sink-local certificates: STC, AllAtomSink, AtomDown, SC_min, KEdgeCert, BCert (H12 bank).
- UFix as a route: a restatement globally, and no mechanism locally.
- Extremal-row certificates (audit item 2).
- TopRow / TopRow♭ as the last step (104 models without a witness row).
- Reflection without Tb_w (RFXn, exact).
- Every cut notion weaker than "flat under NoFix": full cut (RDX), atom cut (RDA), fixed-exception cut (FXA), per-violation ViolReach and LineReach (stored pool models).

## Hard constraints

- Sharpness: NoFix is needed outside any sink (s281, s334).
- ReduceΦ fails in every tested relaxation, so its proof must use NoFix at the step named in P1(b).
- Tb_w at the reflected atom is needed (RFXn).
- The base theorems need the line conditions (NFA's NoFix models satisfy N1, Bounded, Thin or hint).
- Treat the checkout as read-only. Testers write JSON dumps into the current working directory.

## Formalization order (no sorry; axioms propext, Classical.choice, Quot.sound)

0. **Done:** ReflectTop.lean (`trap_from`, `restrict_iter_eq`, `reflect_top`, `reflect_top_restrict`).
1. The restriction as an `OrderHom` on `Set.Iic w`, together with:
   - `NoChain` with height bound h(w);
   - inheritance of a(⊥)=⊥, Z_w = Z ∩ ↓w (needs φ(⊤) ≤ w), ZT and Ta (via u′_j ≤ u_j and `ta_iff_lands`);
   - Tb at the atom rows from condition (i).
2. **ReflectΦ, general case** (P1(a)): `trap_from` on the restricted row at the first index i0 where u_{i0+1} ≰ w.
3. The thin variant: a W0♭ map with no line in Z has a μ-fixed atom. This is `certAtom_of_thin` without `hk2`, or `w0_of_T` without n1.
4. **The induction skeleton** as a conditional lemma: ReduceΦ (as a hypothesis) + ReflectΦ + `goodTop_of_certAtom` on `Set.Iic w` + base theorems ⟹ CertAtom. This places the rung.
5. P2: JLand (insertion of the virtual row x̂ = ⋁Z with row J), then JCut.

## Expected report (one verdict each, section 6 taxonomy)

- P1: ReflectΦ, one of `proves` / `refuted` / `provisional`; the induction skeleton as a `conditional lemma`; ReduceΦ as `vacuous here` with the relaxation results above, or `proves`.
- P2: JLand `normal form` once formalized; JCut, one of `provisional` / `refuted`.
- P3: `needs direct proof` → `conditional lemma` or `refuted`.
- The audit items (UFix global = restatement; extremal selectors refuted; W0N = the target's world).

## Frontier corrections

1. UFix: the global form "some colour c with a μ-fixed atom ≤ U_c" is a restatement of CertAtom in all of W0, not only under NoFix (proof in audit item 1). Record UFix as "restatement + localisation with no mechanism".
2. W0N (§332 hypothesis map): CertAtom in W0N is equivalent to CertAtom in W0, already in Lean (`goodTop_of_certAtom`, `selfLow`, `nrmHom`). The design rule "Tb at rows of Z used only via λ(m) ≰ m at lines" is a theorem at the level of the target; it is not evidence about sink statements. Add to the vacuity map: W0N ∧ NoFix has no model at H12 (NFN 0/6, exact), while W0A ∧ NoFix has models on all six lattices (NFA), including ones satisfying the base conditions.
3. §333's "ROOM BOTTLENECK: at H12 only s281's lattice has a fix-free closed colour set" contradicts §10. direct334/hits.json and hits2.json hold five more H12 lattices, which s334 was found on. Delete it.
4. The file stacks five "Failure signature" paragraphs (§285 to §334) in one place. The snapshot rule asks for the current one only. The history belongs in the log.
5. New refutations to bank: RFnT/RFXn (reflection without Tb_w), RDX (full-cut reduction), RDA (atom-cut reduction), FXA (fixed-exception cut). Files are in brief/cex/; they are not minimized (no budget left).
6. Samples were wrong once more: RFXn held on 2088 pool samples (my reflmut.py) and fails on 6/6 exact.
