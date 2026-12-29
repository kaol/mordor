# Brief run 62 (brief410): the dark-cycle collapse

## Repository and pin

`/home/user/mordor` at commit `0307a36` ("§34.3z⁴⁰⁹ direct round: BJ follows from the hinge outputs alone (HingeOut-BJ,
two encodings)"), confirmed with `git log --oneline -1`. Nothing tracked was edited; everything below is in
`experiments/amalgamation/brief410/`.

Files: `brief.md` (this), `Hinge410.lean` (8 declarations, compiled, standard axioms only), `probes/` (`enc410.py`
SAT encoder, `lat410.py` evaluator, `oa410.py` one-atom peeling, `dark410.py` dark core and propagation, `rep410.py` and
`rep410b.py` bank replays, `chk410.py` standalone counterexample checker, `gen410.py` non-modular lattice generator),
`runs/` (`runs.txt` is the run log; per-run logs and model dumps), `cex/` (two refuting models).

## Mission

Use all the hinge outputs at once: push "this row lies below x" backward around the whole cycle set, and show that the
rows escaping x collapse onto one atom. Do not pick a column T at which to read the hinge.

## Frontier

**Definitions** (k = 2, as in the commission and frontier §1). λ_q is the first element of height ≤ 3 on the descent
(F q)^i ⊤. A row is a height-2 q < λ_q. Edge c → e: e ≠ c, e ≤ λ_c, λ_e ≠ λ_c (then λ_c = c ⊔ e has height 3). A cycle set
S is a nonempty set of rows, each with an S-successor. It is *closed* if every row also has an S-predecessor; a row with
no S-predecessor is a *source row*. Trace atoms are atoms below a row of S. Edge-meet atoms are atoms t ≤ p ⊓ c for an
edge p → c inside S. HT at t: F(t,B) ≰ t for every B ≥ t with h(B) ≥ 4. HU_0: no high B has F(⊥,B) = ⊥.
b(y) = lfp F(·,y). J = ⋁_{c∈S} λ_c, p = F(⊥,J). A *hinge item* is (p, c, t): an edge p → c inside S and an atom t ≤ p ⊓ c.
Its hinge top is U = hingeTop F t λ_p λ_c, the least F_t-prefixed point above λ_p ⊔ λ_c. Its *output* at T is
c ≤ F(t,T) ⊔ t. HO: the output at every F_t-prefixed T ≥ λ_p ⊔ λ_c, at every item.

**Established and used** (checked at source):
- `le_bJ_iff` (ColumnBJ.lean): J ≤ b J iff every x with F x J ≤ x lies above J.
- `exists_closed_subcycle`, `closed_of_periodic` (ColumnBJ.lean): a finite cycle set contains a closed one. The payoff
  needs only one J, so the target for closed cycle sets suffices (brief run 61, A1; frontier §3 line "on closed cycle
  sets suffices [P exists_closed_subcycle; finite corollary not formalized]").
- `edge_meets_p_of_prefixed` (ColumnBJ.lean): HT at ⊥ above the source line and F ⊥ J ≤ J (PJ) ⟹ every edge target
  meets p.
- `hingeK_U`, `noClosedCycleK_region`, `hubHinge_region` (HingeRegion.lean); `hingeTop_spec`, `hingeTop_le`,
  `output_of_hingeTop_le` (QDom.lean); `land_capture_row` (TightPoly.lean): s ≤ x, c ≤ (F x)^i ⊤ and
  A ≤ F(s,A) ⊔ c give A ≤ (F x)^i ⊤.
- `junction_eq_sup`, `certCover_region` (TwoAtom.lean); `joinBridge_of_bJ_flatCross` (ColumnBJ.lean).

**Open targets** (frontier §2b): BJ(2), EdgeBJ(2), EdgeFlatCross(2), HingeOut-BJ(2) = HU_0 ∧ HO ⟹ J ≤ b(J). Because of
A1 the version that matters is the closed one, written `_closed` below.

**New this run** (Lean, `Hinge410.lean`, compiled with `lake env lean`, exit 0; `#print axioms` shows only propext,
Classical.choice, Quot.sound): `hingeOut_iff_top`, `jout_of_low`, `le_of_jout`, `prefixed_of_le_below`,
`noClosedCycle_of_hingeOut`, `p_le_of_prefixed`, `rows_le_of_jout_closed`, `lines_le_of_jout_closed`.

## Ladder audit

**L1. HingeOut's hypothesis names its column; the frontier says it does not.** `hingeOut_iff_top`: for each item, the
outputs at every F_t-prefixed T ≥ λ_p ⊔ λ_c hold iff the single output at T = U (the hinge top) holds. One direction
applies the hypothesis at U (`hingeTop_spec`); the other is monotonicity of F(t,·) with U ≤ T (`hingeTop_le`). QDom.lean
already notes that `hingeK_U` reads only hingeTop ≤ T. The bank agrees: HO checked at all prefixed T equals HO checked at
U in all 90 stored S-models (`runs/rep410_bank.txt`). Each refuted restriction of §34.3z⁴⁰⁹ (T ≥ J, T = J, T ≥ x, T = x,
T ≤ x, T ≤ x ⊔ J) drops U at some item. In s409_zou, U = ⊤ = 47. In s409_zoj, U = 18. "Uses the outputs at every T" is
a restatement of "uses the output at U".

**L2. HingeOut ⟹ OAF (no closed sub-cycle over one atom).** `noClosedCycle_of_hingeOut` is `noClosedCycleK_region`'s
argument, with the outputs at the hinge tops in place of region HT. T* is the least F_s-prefixed bound of the cycle's
lines; T* ≥ U at every edge, so T* ≤ F(s,T*) ⊔ s, and closedness (`land_capture_row`) gives T* ≤ λ_{c₀}. Bank: every ¬BJ
model with HU_0 stored before this run (s403–s409) contains a one-atom closed sub-cycle (`runs/rep410b_bank.txt`, OAF
column 0 on every BJ = 0 line). So every refutation behind §34.3z⁴⁰⁸–⁴⁰⁹ works through the one mechanism HO excludes
outright. OAF does not replace HO, though: **OAF-BJ(2)** (HU_0 ∧ OAF ⟹ BJ) is refuted on gl_U8_R4_s3
(`cex/b410_oafbj_hu0_k2_U8R4.json`).

**L3. Closed S suffices (A1).** The non-closed forms fail through source rows, which receive no hinge output:
`cex/b410_joutoaf_hu0_k2_U8R4.json` satisfies HU_0, JOut and OAF and has J ≰ b(J). Its only row outside x is the source
row 10. State BJ, EdgeBJ and HingeOut-BJ in `_closed` form, or carry the finite corollary of `exists_closed_subcycle`.

**L4. New rung (proved core).** `rows_le_of_jout_closed`: take S finite and closed, every edge with a meet atom, JOut
(c ≤ F(t,J) ⊔ t at every item), the hub (every row has an atom below x), at most two atoms below each row, and OAF.
Then every row, and by `lines_le_of_jout_closed` every line, lies below every column-J prefixed x; so J ≤ b J by
`le_bJ_iff`. In a distributive lattice the edge meet is an atom (modular height count, h(d ⊓ c) = 2 + 2 − 3) and a row
has at most two atoms. The hub follows from PJ: by `edge_meets_p_of_prefixed`, `p_le_of_prefixed` and an atom below
c ⊓ p ≠ ⊥. OAF follows from HO (L2), and JOut follows from HO when U ≤ J (`jout_of_low`). Hence, in distributive lattices:

    HingeOut-BJ_closed(2)  ⟸  HingeAllLow(2) ∧ HingePJ(2)        (both x-free; stated in the lead)

**L5. The J = ⊤ branch is closed in distributive lattices.** At J = ⊤, AllLow (U ≤ ⊤) and PJ are trivial. L4 then gives
HingeOut-BJ_closed(2) at J = ⊤ for every distributive lattice. EdgeHT gives HO (`hingeK_U` reads HT only on the hinge
region, which lies above the edge-meet atom). So the J = ⊤ branches of EdgeBJ_closed(2) and BJ_closed(2) follow too. This
assembly is by hand from compiled lemmas; the finite glue (an atom below a nonzero element, the distributive two-atom
facts, `land_capture_row` for closedness) is not formalized.

**L6. down48 gives HingeOut-BJ no power on J ≠ ⊤.** On gl_U8_R2_s1_down48, HU_0 ∧ HO ∧ J ≠ ⊤ has no model for any S
(enc410 NONE, UNSAT 364.2 s; with CLOSED, UNSAT 252.9 s). The frontier's two-lattice support for HingeOut-BJ (U8R4 and
down48) is support on one lattice (U8R4, plus gen28) on the J ≠ ⊤ branch. On down48 the target lives at J = ⊤, which L5
settles for closed S.

**Pointless rungs.** The six T-restrictions of HingeOut-BJ (§2c) should not be proposed again: each is weaker than "the
output at U". OAF-BJ (refuted) and JOut-BJ (refuted by bank s409_zoj and by search, below) are single halves of L4. The
§34.3z⁴⁰⁸ column-region restrictions of HT have the same one-atom anatomy (L2).

## Reuse

ColumnBJ.lean: `le_bJ_iff`, `edge_meets_p_of_prefixed`, `exists_closed_subcycle`, `closed_of_periodic`,
`joinBridge_of_bJ_flatCross`. HingeRegion.lean: `hingeTop`, `hingeK_U`, `noClosedCycleK_region`,
`noCycleK_cover_region` (landing-form closedness via `land_capture_row`), `hubHinge_region`. QDom.lean: `hingeTop_spec`,
`hingeTop_le`, `output_of_hingeTop_le`. TightPoly.lean: `land_capture_row`. TwoAtom.lean: `junction_eq_sup`,
`certCover_region`. Derived.lean: `col_b`, `b_le`. Hinge410.lean (this run): the eight lemmas listed above.

## Lead programme: HingeAllLow(2) ∧ HingePJ(2) (the dark-cycle collapse)

**Candidate lemmas (conjectural).** Let L be a finite lattice, F : L →o L →o L monotone in both arguments, k = 2, S a
cycle set (closed or not), with HU_0 and HO.
- **HingeAllLow(2):** for every edge p → c inside S and every atom t ≤ p ⊓ c: hingeTop F t λ_p λ_c ≤ J.
- **HingePJ(2):** F(⊥,J) ≤ J.
- (weaker than HingeAllLow, enough for the payoff) **HingeJOut(2):** at every such item, c ≤ F(t,J) ⊔ t.

**Conditional payoff (proved; L4).** Fix x with F(x,J) ≤ x, so p ≤ x (`p_le_of_prefixed`). Let N be the rows of S not
below x, and suppose N ≠ ∅.
1. Take an edge d → c with c ∈ N and meet atom t. If t ≤ x, then c ≤ F(t,J) ⊔ t ≤ F(x,J) ⊔ x ≤ x (`le_of_jout`), a
   contradiction. So t ≰ x, hence d ≰ x and d ∈ N: N is closed under predecessors.
2. The hub gives every c ∈ N an atom below x. With at most two atoms below c, c has exactly one atom τ(c) outside x, and
   every edge between rows of N meets in τ of both ends.
3. Closed S gives `exists_closed_subcycle` on N under the reversed edge relation. Restricted to one value of τ this is a
   closed sub-cycle over one atom, which contradicts OAF.

Every hinge item is used: each one is a step of the backward propagation, and the outputs at the hinge tops of the
collapsed cycle all enter OAF together.

**Placement.** HU_0 ∧ HO ⟹ HingeAllLow ⟹ HingeJOut (`jout_of_low`). (HingeJOut ∧ HingePJ ∧ OAF) ⟹ HingeOut-BJ_closed(2)
in lattices whose rows have at most two atoms and whose S-edges have meet atoms (`rows_le_of_jout_closed`). HO gives OAF
(`noClosedCycle_of_hingeOut`), and A1 then gives the C1 payoff chain. HingeAllLow and HingePJ are implied by nothing
known. JointPrefix (F(t,J) ≤ J at the trace atoms) would give HingeAllLow, but it is refuted
(`s407_jointprefix_hu0_k2_U8R4`), and that model satisfies HO and AllLow (`rep410b_bank.txt`).

**Testability:** finitely refutable, and not vacuous where the target holds: neither lemma mentions x.

**Hypothesis world:** HU_0 ∧ HO. On J ≠ ⊤ it has models on gen28 and gl_U8_R4_s3 (with CLOSED as well; vacuity SAT
1.9 s and 47.2 s) and none on down48 (L6). On J = ⊤ both lemmas are trivial. No relaxation is needed.

**Counterexample anatomy.** For HingeAllLow, the F_t-closure of λ_p ⊔ λ_c at an edge-meet atom has to leave J, so
F(t,J) ≰ J (JointPrefix fails at t) while HO holds. That needs elements above J other than ⊤. The room dimension is
height and width above J, which is 1 element on gen28 (J = 26, ⊤ = 27) and larger on U8R4 (J = 39 of 48). For HingePJ,
the anatomy is F(⊥,J) ≰ J under HU_0 ∧ HO. Smallest coordinates seen hosting the mutant's failure: gen28 (28, H 7, w 7).

**Probes (exact; enc410; every SAT model replayed by lat410 as REPLAY OK):**

```
HingeJOut | gen28 (exact) | ∀F ∀S, SAT = HU0∧HO and an item with c ≰ F(t,J)⊔t
  J≠⊤ and J=⊤ together: hyp models ≥1 (vac SAT 4.7 s) | UNSAT 4.6 s | mutant HOtop (outputs only at T=⊤) SAT 0.5 s (J=18≠⊤) -> holds with power
HingeJOut | gl_U8_R4_s3 (exact) | same
  hyp models ≥1 on J≠⊤ (vac SAT 47.2 s) | UNSAT 106.4 s | mutant HOtop SAT 6.3 s (J=25≠⊤) -> holds with power
HingeJOut | gl_U8_R2_s1_down48 (exact) | same
  J≠⊤: hyp models 0 (vac UNSAT 364.2 s); J=⊤: implied by HO | UNSAT 358.2 s | mutant SAT 3.5 s -> silent
HingeAllLow | gen28 (exact) | ∀F ∀S, SAT = HU0∧HO and a meet-atom hinge top ≰ J
  hyp models ≥1 | UNSAT 7.1 s | mutant HOtop SAT 0.3 s -> holds with power
HingeAllLow | gl_U8_R4_s3 (exact) | same
  hyp models ≥1 on J≠⊤ | UNSAT 125.0 s | mutant HOtop SAT 12.2 s -> holds with power
HingeAllLow | down48 (exact) | same   J≠⊤: 0 models; J=⊤ trivial | UNSAT 549.3 s | mutant SAT 20.7 s -> silent
HingePJ | gen28 (exact) | ∀F ∀S, SAT = HU0∧HO and F(⊥,J) ≰ J
  hyp models ≥1 | UNSAT 4.6 s | mutant HOtop SAT 0.3 s -> holds with power
HingePJ | gl_U8_R4_s3 (exact) | same   hyp models ≥1 on J≠⊤ | UNSAT 143.9 s | mutant HOtop SAT 11.3 s -> holds with power
HingePJ | down48 (exact) | same   J≠⊤: 0 models; J=⊤ trivial | UNSAT 132.8 s | mutant SAT 4.5 s -> silent
Payoff (encoder check of L4) | gen28, gl_U8_R4_s3 (exact) | ∀F ∀closed S ∀x, SAT = HU0∧JOut∧OAF, F(x,J)≤x, J≰x
  hyp models ≥1 (vac SAT 3.6 s, 32.5 s) | UNSAT 6.6 s, 236.6 s (with PJ added: U8R4 UNSAT 289.9 s)
  | calibrated mutant = the same without "closed" (nearest refuted relative): gen28 UNSAT 5.4 s, U8R4 SAT 89.5 s
  -> holds with power on U8R4, silent on gen28 (proved anyway in the distributive case, L4)
```

The mutant is calibrated: "outputs only at T = ⊤" is the nearest refuted relative of HO on file (frontier §2b). Status
of the lead: **provisional** on gen28 and gl_U8_R4_s3. Pushes owed: one step in height above J and in width on the
J ≠ ⊤ branch. down48 has no room there. gl_U8_R2_s1 (53, H 8, w 14) has not been checked for J ≠ ⊤ models.

**Mode:** signature inversion (an induction around the cycle in place of a chosen T), with the ladder audit L1–L5.

**Limit.** (i) The payoff needs at most two atoms below each row and a meet atom on each S-edge. The corpora are all
distributive, so non-distributive rows are not covered (Programme 2). (ii) It needs closed S (L3; A1 makes this free).
(iii) It does not touch EdgeFlatCross(2).

**Decisive open step:** HingeAllLow(2) on the J ≠ ⊤ branch: the F_t-closure of λ_p ⊔ λ_c stays below J at every
edge-meet atom. A tool to try is `certCover_region`'s cover identity with x = t and D = J: the outputs at P = U cover the
targets, and closedness pins P below the join of the lines. HingePJ(2) is the second open step. HingeJOut(2) may be the
easier route to the payoff, since it reads the output at J only.

## Other programmes

### Programme 2: DistRows(2): no change edges and no three-atom rows in closed HO cycle sets

**Candidate (conjectural).** HU_0 ∧ HO ∧ S closed ⟹ every S-edge has a meet atom, and every row of S has at most two
atoms below it. **Payoff:** with it, L4 holds in every finite lattice, not just distributive ones. **Placement:** between
HO and the hypotheses of `rows_le_of_jout_closed`. **Testability:** finitely refutable. Its natural corpus is
non-modular, so it is also the probe of the commission's "non-modular, change edges" question. **Hypothesis world:**
non-distributive lattices only. In a modular lattice the change-edge half holds automatically; the
atom half needs distributivity (M3 is modular).

**Probes (world checks, NONE column; not counted against the budget; size bounds stated):**
```
DistRows, change-edge half | gen410 closure systems nm_U8_R12_s1 (41,H7,w11), nm_U9_R12_s1 (36,H7,w9) (exact)
  | SAT would be HU0∧HO∧(change edge in S) | UNSAT 32.9 s, 12.6 s (also with J≠⊤; also with trace HT)
  | relative HU0∧CHG (no HO): SAT 2.2 s, 1.3 s, but the change edges sit only on edges out of source rows;
    HU0∧CHG∧CLOSED (no HO): UNSAT on these two and on nm_U8_R12_s2 (50,H7,w15), nm_U9_R8_s2 (46,H7,w9) -> silent
    (no mutant fails: closedness alone already excludes change edges here)
DistRows, atom half | gen410 skeleton m3 lattices m3_U10_R8_s2 (35,H6,w9), m3_U9_R12_s1 (42,H6,w13) (exact)
  | SAT would be HU0∧HO∧CLOSED∧(a row of S with ≥3 atoms) | UNSAT 3.2 s, 47.3 s
  | relative without HO: SAT 1.2 s, 5.2 s -> silent (the relative only drops a world clause; not calibrated)
brief407 nm407 lattices nm_ch3J_U8_R3_s1 (20), nm_ch3J_U9_R12_s3 (33): HU0∧CHG has no model at all.
```
Status: silent everywhere, with a pattern worth a proof. The candidate open step is "HU_0 ∧ closed ⟹ no change edge".
The hub hinge (`hubHinge_region`) is the tool to try: on a closed S every row is an edge target and meets
F(⊥,T) at F_⊥-prefixed T ≥ J. Mode: set-aside reversal (frontier F9/A6, "corpora are distributive"). Limit: exact only
up to 50 elements here.

### Programme 3: JOutClosed-BJ(2): drop OAF from the closed payoff

**Candidate (conjectural).** HU_0 ∧ JOut ∧ S closed ⟹ J ≤ b(J). **Payoff:** with HingeJOut(2) this gives
HingeOut-BJ_closed(2) with neither OAF nor the two-atom and hub conditions. **Placement:** implies the closed payoff of
L4. Its non-closed relative (JOut-BJ) is refuted. **Testability:** finitely refutable; the world has models (gen28,
U8R4). **Anatomy:** in L4's proof the escaping rows collapse onto a closed sub-cycle over one atom s ≰ x. So a
counterexample is a one-atom closed sub-cycle C carrying JOut with the full J, inside a closed S, below no column-J
prefixed x. JOut with J_C in place of J would contradict `land_capture_row` directly (J_C ≤ F(s,J_C) ⊔ s ⟹ J_C ≤ λ).
With the larger J it does not, which is the open step.

```
JOutClosed-BJ | gen28 (exact) | ∀F ∀closed S ∀x, SAT = HU0∧JOut, F(x,J)≤x, J≰x
  hyp models ≥1 | UNSAT 7.5 s | mutant JOut-BJ (not closed; refuted by bank s409_zoj) SAT 0.7 s -> holds with power
JOutClosed-BJ | gl_U8_R4_s3 (exact) | same   hyp models ≥1 | UNSAT 330.7 s | mutant SAT 5.7 s -> holds with power
```
Status: provisional. Pushes owed: height and width above J. Decisive open step: exclude a one-atom closed sub-cycle
whose outputs hold at the full J rather than at J_C.

## Probe scripts

- `probes/enc410.py LATTICE FLAGS COLUMN [OUT]` is an exact SAT encoding over all monotone F. F is one-hot; descents,
  lines, rows and edges are exact; S is selected with successors; J is one-hot as the least upper bound. World flags:
  HU0, HO (all prefixed T, as stated), HOtop (mutant), HOcore, EHT, THT, OAF (rank certificate of the peeling), CLOSED,
  CHG, JNT, NCA, JOUT, PJ, SRC, A3, LOW. Columns: NBJ (a selected x with F(x,J) ≤ x, J ≰ x), NJOUT, NLOWA/NLOW/NLOWB,
  NPJ, NONE (vacuity). The docstring gives the quantifier and SAT meaning of each, and the script prints them. Each SAT
  model is replayed by brute force (`lat410.Model`), which checks every world flag and column it supports; REPLAY OK on
  every SAT run.
- `probes/lat410.py`: brute-force evaluator written from the definitions (order by inclusion, lub/glb, heights,
  descents, rows, edges, b, F_t-closure, HT, HO at all T, HO at U, BJ).
- `probes/chk410.py MODEL.json` is a standalone check that imports nothing of the above. It recomputes the lattice,
  monotonicity, rows, lines, edges, HU_0, J, b(J) and the prefixed x, enumerates every subset of S for OAF, and checks
  JOut, PJ, HO at all prefixed T (listing failing items), AllLow, closedness, source rows and distributivity. Output for
  both counterexamples: `runs/chk410_cex.txt`.
- `probes/rep410.py`, `probes/rep410b.py`: bank replays, no search, over every index entry that stores a k = 2 model with S.
  Samples, never evidence.
- `probes/gen410.py OUT U R seed [nmax] [tri|m3]`: random intersection-closed families (arbitrary, typically
  non-modular lattices); skeleton m3 forces rows with three atoms.
- Run log with every column, flag, result and time: `runs/runs.txt`.

**Refutations of this run** (both distributive, so the refutations do not depend on non-modularity):
```
OAF-BJ (HU0 ∧ OAF ⟹ BJ) | gl_U8_R4_s3 (exact) | ∀F∀S∀x, SAT = counterexample
  hyp models ≥1 | SAT 48.4 s | — -> refuted. cex/b410_oafbj_hu0_k2_U8R4.json: S=[5,6,8,10,11,12], J=34 (h5), b(J)=32,
  x=32; OAF by enumeration; HO fails at (6→12, t=3) and (10→5, t=2); source row 8. (On gen28: UNSAT 5.1 s, mutant NCA SAT 0.4 s.)
B = JOut∧OAF-BJ (not closed) | gl_U8_R4_s3 (exact) | same
  hyp models ≥1 | SAT 89.5 s -> refuted. cex/b410_joutoaf_hu0_k2_U8R4.json: S=[6,7,8,9,10,11], closed 5-cycle 6→7→8→11→9→6
  plus source row 10 → 11 (row 10 has one atom); J=39 (h6), b(J)=x=46 (a coatom), N = {10}; JOut, PJ, AllLow, OAF hold;
  HO fails at (6→7,1), (7→8,1), (10→11,2), (11→9,2). (On gen28: UNSAT 5.4 s.)
JOut-BJ (HU0 ∧ JOut ⟹ BJ) | gen28, U8R4 (exact) | SAT 0.7 s, 5.7 s -> refuted (also bank s409_zoj)
```

## Already failed (do not repeat)

- Naming one column for the hinge: HingeOut-BJ with outputs only at T ≥ J, T = J, T ≥ x, T = x, T ≤ x, T ≤ x ⊔ J, or at
  T = ⊤; at edges with c ≰ x or p ≰ x (s409_*). Reason: each drops the output at U (L1).
- Naming one column region or one side of x for HT (s408_*). Reason: one-atom closed cycles (L2).
- JointPrefix(2), ClosedCover(2), TopJoin HU_0 form, the JoinPost0/JFlat witness pair (frontier §2c).
- This run: OAF-BJ, B (JOut ∧ OAF, not closed), JOut-BJ (not closed), NCA-BJ. Reason: a source row gets no output, and
  OAF alone leaves multi-atom dark structure.

## Hard constraints

- Sharpness boundary on the corpora: HingeOut-BJ holds, and so does its closed form under JOut alone (Programme 3). It
  fails with outputs only at T = ⊤ (HOtop: gen28 SAT 0.5 s, NBJ column), with OAF alone, and with JOut ∧ OAF on a
  non-closed S (source row).
- Design rules on file (frontier §4): no anchoring at a top; a statement about the column-J chain must not fix its step;
  run HU-world statements on a generic lattice. The lead fixes no step and reads no top: at J = ⊤ it is trivial, and its
  content is on J ≠ ⊤.
- Every corpus is distributive. The lead's payoff uses that; Programme 2 is the way out.

## Formalization order

1. `Hinge410.lean` as is (8 declarations; no sorry, no axioms beyond the standard three).
2. Glue for L4 in the repository's setting: (a) OAF in landing form: `noClosedCycle_of_hingeOut` with closedness from
   `land_capture_row`, as `noCycleK_cover_region` does; (b) the hub: an atom below c ⊓ p from `edge_meets_p_of_prefixed`
   and `NoChain`; (c) in a distributive lattice, an edge meet has height 1 and a height-2 element has at most two atoms
   below it (`junction_eq_sup`); (d) the finite corollary of `exists_closed_subcycle` (owed since brief run 61).
3. **HingeOut-BJ_closed(2) at J = ⊤ in distributive lattices** (L5): the J = ⊤ branch closed.
4. The conditional theorem HingeOut-BJ_closed(2) ⟸ HingeJOut(2) ∧ HingePJ(2) (distributive), and its EdgeBJ and BJ
   corollaries (`hingeK_U` gives HO from region HT).
5. Then attack HingeAllLow(2) / HingeJOut(2) on J ≠ ⊤.

## Expected report

One verdict per programme, from: proves / conditional lemma / normal form / new conjecture / provisional /
collapses onto X / restatement / refuted / untestable here / vacuous here.
- L1 (`hingeOut_iff_top`): expected **normal form** (the T-free reading of HO is a restatement of the output at U).
- L4–L5: expected **conditional lemma** (HingeAllLow ∧ HingePJ ⟹ HingeOut-BJ_closed, distributive) plus **proves**
  for the J = ⊤ branch once glue step 2 is formalized.
- Lead (HingeAllLow, HingePJ): provisional now; **new conjecture** once pushed on J ≠ ⊤ in height above J and width.
- Programme 2: **vacuous here** / silent so far; a proof of "HU_0 ∧ closed ⟹ no change edge" would be a **normal form**.
- Programme 3: provisional.
- OAF-BJ, B, JOut-BJ: **refuted** (banked here in cex/ with coordinates: 48 elements, H 8, w 10, distributive).

## Frontier corrections

- F1. §2b HingeOut-BJ and the commission's failure signature: the hypothesis is equivalent to one output per item at
  U = hingeTop F t λ_p λ_c (`hingeOut_iff_top`). Every refuted T-restriction misses U. Rewrite the signature: the
  surviving statements use the output at the least prefixed bound, which is named.
- F2. §2b/§7: on gl_U8_R2_s1_down48, HU_0 ∧ HO ∧ J ≠ ⊤ has no model (enc410 UNSAT 364.2 s; with CLOSED 252.9 s).
  HingeOut-BJ's power there is on J = ⊤ only. The worker should confirm in its own encodings before relying on down48
  for any HO-world statement with J ≠ ⊤.
- F3. §2c/§4: every banked ¬BJ model under HU_0 from s403 to s409 contains a one-atom closed sub-cycle, and HO excludes
  that (`noClosedCycle_of_hingeOut`). The first banked ¬BJ models with OAF are this run's two counterexamples.
- F4. §2b/§3: state BJ, EdgeBJ, EdgeFlatCross and HingeOut-BJ in `_closed` form. The payoff needs only that form (A1),
  and the non-closed weakenings fail through source rows (`b410_joutoaf`, whose only escaping row is a source).
- F5. §3: add the rung HingeOut-BJ_closed(2) ⟸ HingeJOut(2) ∧ HingePJ(2) ∧ OAF (two-atom rows, meet-atom edges)
  [`rows_le_of_jout_closed`], OAF ⟸ HO [`noClosedCycle_of_hingeOut`], HingeJOut ⟸ HingeAllLow [`jout_of_low`]. Also add
  that the J = ⊤ branch is closed for distributive lattices (glue owed).
- F6. §2a: cite QDom.lean (`hingeTop_spec`, `hingeTop_le`, `output_of_hingeTop_le`) beside HingeRegion.lean in the
  §34.3z⁴⁰⁹ entry; the "only hingeTop ≤ T is read" fact is already there.
- F7. §6 vacuity map: add the down48 J ≠ ⊤ emptiness (F2), and on non-modular lattices up to 50 elements: HU_0 ∧ HO ∧
  (change edge in S) empty, HU_0 ∧ CLOSED ∧ (change edge) empty, HU_0 ∧ HO ∧ CLOSED ∧ (three-atom row) empty (sizes in
  `runs/runs.txt`).
- F8. §7: gen28, gl_U8_R4_s3 and down48 each have at most two atoms below every height-2 element, so the "≤ 2 atoms"
  dimension has never had room. Add "atoms per row" and "height above J" to the room vector.
- F9. §8 NEXT asked for BJ/FlatCross on gl_U8_R2_s1 and a non-modular corpus. Before spending a run there, check
  HU_0 ∧ HO ∧ J ≠ ⊤ for models on gl_U8_R2_s1 (a NONE run); if there are none, the run is silent on J ≠ ⊤ for the
  same reason as F2.
