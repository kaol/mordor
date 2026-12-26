# Brief run 56 — FJ(2), the cross-run step: the exit-junction window

Briefer: outside, fresh context. Every result below was checked at source or produced in this run; samples are marked
`samples only` and are not evidence.

## 1. Repository and pin

kaol/mordor at `/home/user/mordor`, commit `b28783d` ("§34.3z³⁹⁴ direct round: CarriedCap = QJ ∧ FJ; QJ local in t, FJ
needs HT over t and the other atoms together"), confirmed with `git log --oneline -1`. Nothing tracked was edited. Every
file this run wrote is in `experiments/amalgamation/brief395/` (list in §15).

## 2. Mission

Prove FJ(2) with an argument whose one step reads region HT at the two carried edges on either side of t's **exit
junction** j = t ⊔ t′ at the same time: the edge a → j over t, which ends at j, and the edge a′ → j′ over the next atom
t′, which leaves j's successor. No argument may close t's run alone and absorb the rest, and none may read only the
other runs.

## 3. Frontier (checked at source)

**Definitions** (frontier §1, `docs/rounds/26-v3.7.md` §34.3z³⁹²–³⁹⁴, `lean/Mordor/PlaneCap.lean`, `HingeRegion.lean`,
`TwoAtom.lean`). Level k = 2. λ_q is the first element of height ≤ 3 on the descent (F q)^i ⊤. A row is a height-2 q
with q < λ_q. S is a nonempty set of rows in which every row has an S-successor. There is an edge c → e iff e ≠ c,
e ≤ λ_c and λ_e ≠ λ_c (then λ_c = c ⊔ e, of height 3). J is the join of the lines of S and u = F(⊥,⊤). A trace-meet
edge (c,e,t) has an atom t ≤ c ⊓ e ⊓ u, and a change edge has no such atom. Region HT at (c,e,t): there is no pin
F(t,B) ≤ t with h B ≥ 4 and λ_c ≤ B ≤ hingeTop t λ_c λ_e. A trace-meet edge is carried when some S-edge p → c has t ≤ p,
and is a run head otherwise. J_t is the join of the lines of the rows of S above t, and Q_t is the least F_t-prefixed
bound of J_t. Π is the join of the edge atoms.

**W_PC.** No world clause; S min1 (each row has exactly one S-successor and at least one S-predecessor); change-free;
at most 3 edge atoms; J ≠ ⊤; region HT at every carried trace-meet edge. W_PC has models only on closure 7 18 10 20 #14
(n = 68, H = 7, width 21). It is vacuous at width 23 (cc407 PCH, frontier §6 and §8).

**The 6-cycle triangle** j₃₁ → a → j₁₂ → b → j₂₃ → c → j₃₁. Each junction is the join of its two atoms
(`junction_eq_sup`). Run of t₁: head j₃₁ → a, carried edge a → j₁₂. Notation used in this brief: for an atom t with run
j_prev → a → j (exit junction j = t ⊔ t′), the **next atom** t′ is the atom whose run starts at j, and the **previous
atom** is the atom whose run ends at j_prev. All W_PC models on #14 in the bank and in this run are 6-cycle triangles
(`samples only`, as an observation about the corpus).

**Established and used:**
- `planeCapQ_of_split` (PlaneCap.lean): QJ ∧ FJ ⟹ PlaneCapQ.
- `triangle6_jointPrefixTop`, `jointPrefixTop_of_Q_top` (PlaneCap.lean): PlaneCapQ at t₁ together with region HT at
  the head gives JointPrefixTop, then `hubPrefixTop_of_jointPrefixTop` (HingeRegion.lean) gives RHP.
- `interior_row_not_le_plane` and `two_rows_line_eq` (PlaneCap.lean); `hingeK_U` and `hingeK_gen_U` (HingeRegion.lean):
  region HT gives the hinge output e ≤ F(t,T) ⊔ t at every F_t-prefixed T above λ_c ⊔ λ_e; `land_capture_row`
  (TightPoly.lean: s ≤ r and A ≤ F(s,A) ⊔ λ_r imply A ≤ λ_r).
- QJ(2) and QJloc(2) hold in two encodings on #14 (§34.3z³⁹⁴; frontier §3 line 257).
- FJ(2) holds in two encodings on #14: ej404 NCFJP unsat 1639 s and cc408 FJP unsat 6789 s (frontier line 258).

**Open targets.** FJ(2): in W_PC, if the edge atom t has J F_t-prefixed, then F(t,J) ⊔ t ⊔ Π lies below a point of
height ≤ 3. PlaneCapQ(2), through `planeCapQ_of_split` and QJ(2). Also the weaker read rung HeadGap(2) of §4.

## 4. Ladder audit

I re-derived each rung's placement from the lemmas it cites. One new rung (HeadGap) is proved in Lean in this run, in
`brief395/HeadGap395.lean`, outside `lake build`. The file compiled with `lake env lean`, and `#print axioms` reports only
propext, Classical.choice and Quot.sound (`runs/lean_HeadGap395.txt`).

1. **The payoff never reads the plane cap; it reads only the failure of the head output.** The proof of
   `triangle6_jointPrefixTop` goes from PlaneCapQ to Q_t = ⊤, by contradiction through `hingeK_U` at the head. What the
   contradiction uses is only that the head output fails at Q_t: a ≰ F(t,Q_t) ⊔ t. Define
   - **HeadGapQ(t)**: Q_t ≠ ⊤ ⟹ a ≰ F(t,Q_t) ⊔ t, where a is the interior row of t's run, i.e. the target of its head
     edge.
   - **HeadGap(t)**: J F_t-prefixed ⟹ a ≰ F(t,J) ⊔ t.

   Proved in this run:
   - `Q_top_of_headGapQ`: region HT at the head together with HeadGapQ gives Q_t = ⊤.
   - `headGapQ_of_headGap`: QJ ∧ HeadGap ⟹ HeadGapQ.
   - `Q_top_of_headGap` and `jointPrefixTop_of_headGap`: QJ, HeadGap and head HT give JointPrefixTop.
   - `headGap_of_cap`: the FJ cap at t gives HeadGap on a run, through `interior_row_not_le_plane`.
   - `triangle6_jointPrefixTop_of_FJ`: on the 6-cycle, FJ in its tested form, QJ and head HT give JointPrefixTop, with
     the junctions supplied by `junction_eq_sup`.
   - `sup_prefixed_of_prefixed`: F(t,J) ⊔ x is F_t-prefixed when J is and x ≤ J.

   So the ladder becomes: read rung ⟸ HeadGapQ ⟸ QJ ∧ HeadGap ⟸ QJ ∧ FJ (on the triangle). PlaneCapQ ∧ QJ ⟹ HeadGap
   also holds: by hand, J prefixed gives Q_t ≤ J < ⊤, QJ gives Q_t = J, and `headGap_of_cap` finishes. **FJ and
   PlaneCapQ are stronger in placement than anything the chain reads.** That they are strictly stronger in truth is not
   shown.

2. **Pointless rungs:**
   - PlaneCapQ as a target: the chain now runs QJ ∧ HeadGap → read rung without it.
   - RunJoinEq(2): on no implication chain (frontier §3, confirmed).
   - FJ's height cap F(t,J) ⊔ t ⊔ Π ≤ y, h y ≤ 3: once HeadGap is the target, only its consequence a ≰ F(t,J) ⊔ t is
     used.

   FJ stays useful as a sufficient condition that is easier to state, but the decisive target is HeadGap.

3. **HeadGap is not cheaper in locality than FJ.** It needs HT at t's own carried edge: HeadGap-oth is refuted by
   search (R3), and HeadGap-loc and HeadGap-prv fail on stored models (fjpl and fjprv, independent check). So the
   decomposition "QJloc reads t's run, HeadGap reads the others" is false. Both FJ and HeadGap read **t and its next
   atom** (§6).

4. Placements re-checked and confirmed:
   - TriangleRegion(2) ⟸ PlaneCapE(2) via `triangle6_head_false`.
   - JointPrefixTop ⟸ PlaneCapQ via `triangle6_jointPrefixTop`.
   - PlaneCapQ ⟸ QJ ∧ FJ via `planeCapQ_of_split`.

   The signatures match the frontier's descriptions.

## 5. Failure signature, recomputed

The worker's reading is that every route closes one run, at one atom, with one prefixed bound, and absorbs the rest.
I agree, and the probes sharpen it. The routes on file share a second assumption: **the HT a proof of FJ at t reads is
either "t's" or "the others'", as if the runs were exchangeable.** They are not. On #14 the HT needed is t's own carried
edge **and the carried edge of the next atom**, and not that of the previous atom:
- FJprv (t plus the previous atom) is refuted by search (R1).
- FJnxt (t plus the next atom) holds exactly (R2).
- FJloc (t alone) is refuted (§34.3z³⁹⁴, s394_fjpl).
- FJoth (the others alone) is refuted (§34.3z³⁹⁴, s394_fjpo).

Inverted: the step is local, but at a **junction rather than an atom**: the exit junction j = t ⊔ t′ and the four rows
a → j → a′ → j′ around it.

## 6. Probe results (5 exact runs used; budget 5)

Common corpus: closure 7 18 10 20, only #14 (n = 68, H = 7, width 21). This reaches width 21 and cycle length 6, the
room the commission names. Encoding: `probes/ej407.py` (order encoding, PlaneCap world NCH0 + min1, exactly one selected
atom). The column "hypothesis models" counts models found and replayed. The testers do not enumerate the hypothesis
world; a witness shows it is nonempty.

```
FJnxt(2) [LEAD] | #14 (exact) | ∃ S, selected edge atom t: W_PC with region HT ONLY at carried edges over t and over the
        next atom t′ (run of t′ starts at t's exit junction), J F_t-prefixed, cap fails; SAT = counterexample
  room reached: width 21, cycle 6, H 7 | anatomy of the nearest refutations: width 21, cycle 6 (R1, s394_fjpl)
  triangle branch: hypothesis models ≥ 3 (s393_planecap_all, s390_rgsh, b395_fjprv: FIX NCNXh SAT)
          | candidate failures 0 (R2 NCFJPn unsat 1613 s)
          | mutants: FJprv 1 (R1 search, same corpus/encoding), FJloc (§394 cc409 search), FJoth (§394 ej406 search)
          -> holds with power, ONE encoding; provisional (pushes owed §10)

FJprv(2) | #14 (exact) | as above with the previous atom instead of the next; SAT = counterexample
  triangle: — | 1 (R1 NCFJPp SAT 789 s; cex/b395_fjprv_none_k2_c718_14.json, checked by vrf397 + vrf396)
          | mutant n/a -> refuted

HeadGap-oth(2) | #14 (exact) | ∃ S, t: W_PC with region HT only at carried edges over atoms ≠ t, J F_t-prefixed,
        head output at J holds at t's head (a ≤ F(t,J) ⊔ t); SAT = counterexample
  triangle: — | 1 (R3 NCHGo SAT 771 s; cex/b395_hgoth_none_k2_c718_14.json, checked) -> refuted

FJoutJ(2) | #14 (exact) | W_PC with region HT at carried edges REPLACED by hinge outputs at T = J (e ≤ F(t0,J) ⊔ t0 at
        each carried (c,e,t0) with J F_t0-prefixed); SAT = FJ fails
  triangle: — | 1 (R4 NCFJPj SAT 129 s; cex/b395_fjoutj_none_k2_c718_14.json, checked) -> refuted

FJoutAll(2) | #14 (exact) | W_PC with region HT at carried edges REPLACED by hinge outputs at EVERY F_t0-prefixed
        T ≥ λ_c ⊔ λ_e at every carried (c,e,t0); SAT = FJ fails
  triangle: hypothesis models ≥ 2 (s393_planecap_all, s390_rgsh: FIX NCOAh SAT) | candidate failures 0 (R5 NCFJPa unsat
          1616 s) | mutant FJoutJ 1 (R4 search, same corpus/encoding) -> holds with power, ONE encoding; provisional
```

Independent checks (`probes/vrf397.py`, a brute force on `probes/lat395.py`, plus `verdict393/vrf396.py`; output in
`runs/vrf397_cex.txt` and `runs/vrf397_bank.txt`):
- **b395_fjprv**: S = [14,15,16,19,22,24], edge atoms 1, 6, 7, J = 66 < 67, Π = 42. Runs 19→14→15 (1), 15→16→24 (6) and
  24→22→19 (7). Carried edges (14,15,1) and (16,24,6) are clean; (22,19,7) is pinned at 63. Atom 6: J is F₆-prefixed,
  F(6,J) = 20 (height 2, not ≤ Π), and the head output at J holds at (15,16). Its previous atom 1 is clean and its next
  atom 7 is pinned. vrf397 failures: FJloc, FJprv, FJoutJloc, HGloc and HGprv at atom 6. FJnxt does not fail.
- **b395_hgoth**: S = [11,14,18,19,20,22], atoms 1, 4, 7, Π = 38. Carried edges (18,11,4) and (20,22,7) are clean;
  (14,19,1) is pinned at 63. Atom 1: F(1,J) = 5, and the head output at J holds at (11,14). Failures: FJoth and HGoth at
  atom 1.
- **b395_fjoutj**: S = [11,14,18,19,20,22], atoms 1, 4, 7. All three carried edges are region-pinned, but their outputs
  at J hold. At T ≠ J the outputs fail (vrf396 HOall false). Atom 7: F(7,J) = 8, the cap fails, and the head output at
  J holds. Failures: FJoutJ and FJoutJloc.

Fixed-model replays (`runs/fix/fix_summary.txt`, `samples only`, used for calibration):
- All 14 aliases on the five banked #14 models, with 0 tracebacks, agree with the bank and with vrf397. Notably:
  - s394_fjpl: NCFJPl, NCFJPjl and NCHGl are SAT and the rest unsat.
  - s394_fjpo: only NCFJPo is SAT.
  - s377 (J = ⊤): only the noJ mutants NCFJPt and NCHGt are SAT.
- NCFJPa and NCHGa are unsat on b395_fjoutj, s394_fjpl and s390_rgsh.

Commission question 1, answered: the missing HT always sits at **t's own carried edge or at the next atom's carried
edge**:
- s394_fjpl: atom 7's next atom 1 is pinned at (14,11).
- s394_fjpo: atom 1's own edge (14,8) is pinned.
- b395_fjprv: atom 6's next atom 7 is pinned at (22,19).
- b395_hgoth: atom 1's own edge (14,19) is pinned.
- b395_fjoutj: all carried edges are pinned.

The previous atom's HT is never needed. Exactly, on #14 (R1/R2), FJ needs {t, next atom}, and the mixed form "both
atoms meeting at a junction" holds at the exit junction and fails at the head junction.

Commission question 2 (`samples only`, all stored #14 models): when the cap holds, F(t,J) is either the next atom t′
(s393_planecap_all, s394_fjpo, b395_fjprv atom 1, b395_hgoth atom 4, b395_fjoutj atoms 1 and 4) or Π (s390_rgsh).
F(t,λ) = ⊥ for every line and F(t,Π) = ⊥ in every model. So "F(t,J) ≤ F(t′,J) ⊔ t ⊔ t′" is not the content. The
pattern is "F(t,J) ≤ Π, typically F(t,J) ≤ t ⊔ t′ = j": the cap tends to land in the exit junction. This was not tested
exactly (no budget left); it is conjecture C below.

Commission question 3: outputs at T = J are **not** enough (R4 refuted). Outputs at all prefixed T are enough (R5). FJ
is therefore a statement about F_t restricted to the F_t-prefixed points above the edge joins; §8 makes it a finite
abstraction.

## 7. Lead programme: the exit-junction window (FJnxt / HeadGapNxt)

**Candidate lemma (conjectural), FJnxt(2).** Take a lattice of the kind in the frontier, at k = 2, and S nonempty, min1
and change-free, with at most 3 edge atoms and J ≠ ⊤, on a 6-cycle triangle. Let t be an edge atom with run
j_prev → a → j, where j = t ⊔ t′ (`junction_eq_sup`). Let t′ be the next atom, with run j → a′ → j′. Assume:
1. region HT at the carried edge (a, j, t);
2. region HT at the carried edge (a′, j′, t′).

If J is F_t-prefixed, then F(t,J) ⊔ t ⊔ Π lies below a point of height ≤ 3 (equivalently F(t,J) ≤ Π when h Π = 3).

The weaker form **HeadGapNxt(2)** has the same hypotheses and concludes a ≰ F(t,J) ⊔ t. It follows from FJnxt on the
triangle by `headGap_of_cap` (see `triangle6_jointPrefixTop_of_FJ`).

**Conditional payoff, proved in Lean modulo the candidate.** Inside TriangleRegion(2), region HT holds at all six
edges, so both hypotheses and head HT are available. QJloc(2) at t₁, which reads only t₁'s carried edge, gives QJ.
HeadGapNxt at t₁ gives `hgap`. `jointPrefixTop_of_headGap` (HeadGap395.lean) then gives JointPrefixTop, and
`hubPrefixTop_of_jointPrefixTop` gives RHP. With FJnxt in place of HeadGapNxt, `triangle6_jointPrefixTop_of_FJ` does
the same. The HT read in total is t₁'s head, t₁'s carried edge and t₂'s carried edge: three of the six edges, all on the
window j₃₁ → a → j₁₂ → b → j₂₃.

**Placement.** FJ(2) ⟸ FJnxt(2) on the triangle, because W_PC's hypothesis contains the window's. FJnxt ⟹ HeadGapNxt
(`headGap_of_cap`, `junction_eq_sup`). HeadGapNxt ∧ QJloc ∧ head HT ⟹ read rung (`jointPrefixTop_of_headGap`). The
nearest refuted relatives are FJprv (R1), FJloc (s394_fjpl) and FJoth (s394_fjpo).

**Testability:** finitely refutable. **Hypothesis world:** a localized W_PC. It is nonempty on #14, witnessed by
s393_planecap_all, s390_rgsh and b395_fjprv (atom 1). It is vacuous at width 23, because W_PC's frame (min1,
change-free, ≤ 3 atoms, J ≠ ⊤) has no models there (cc407 PCH). The relaxation for room is to drop min1 and allow
cycle length 9 (runs of length 3). This is not yet run.

**Counterexample anatomy.** A failure needs an atom t with J F_t-prefixed and its window clean (t and t′), with F(t,J)
leaving Π. In every refutation of a relative so far, the failing atom's window has a pinned edge (§6). A counterexample
must therefore have both carried edges at the exit junction clean and the cap failing anyway. Smallest room known to
host the relatives: width 21, cycle 6.

**Mode:** signature inversion, from "one atom or the others" to "one junction and both runs through it". **Limit:** at
k = 2, on the 6-cycle, one encoding, one corpus. The statement is about one window, not the global triangle.

**Decisive open step: the exit-junction transfer.**
- From region HT at (a′, j′, t′), obtain information about F_t at J.
- The bridge is the junction j ≥ t, t′. The closure at j reads F(t,·) and F(t′,·) together: `junction_capture` (proved
  here: A ≤ F(t,A) ⊔ F(t′,A) ⊔ c with c ≤ λ_j gives A ≤ λ_j), and λ_j = j ⊔ a′ is the line of t′'s head edge.
- Region HT at (a,j,t) gives, by `hingeK_U`, the output j ≤ F(t,T) ⊔ t for every F_t-prefixed T ≥ λ_a ⊔ λ_j. In
  particular t′ ≤ F(t,J) ⊔ t.
- The open step is the converse direction. Suppose F(t,J) ≰ Π. Build a point B with λ_a′ ≤ B ≤ hingeTop t′ λ_a′ λ_j′,
  h B ≥ 4 and F(t′,B) ≤ t′. Such a B is a pin at (a′,j′,t′), contradicting hypothesis 2.
- Candidates for B are (F(t,J) ⊔ λ_j′) ⊓ hingeTop and (F(t,J) ⊔ t′ ⊔ λ_a′) ⊓ hingeTop. That they are F_t′-small is the
  step. The R5 result says enough is visible in prefixed points: the needed B can be taken F_t-prefixed above
  λ_a ⊔ λ_j or F_t′-prefixed above λ_a′ ⊔ λ_j′.
- Hand note, not a proof. The junction closure covers every line of S except the interior row of the third run (the
  "missing c" obstruction, found in this run). This is why the window stops at j′: the third atom's HT is not needed,
  and the closure must not try to capture its interior row.

## 8. Other programmes

**B. HeadGap as the target (ladder normal form). Status: normal form, proved in Lean (HeadGap395.lean).**
Candidate: HeadGapQ(2), i.e. in W_PC, Q_t ≠ ⊤ ⟹ a ≰ F(t,Q_t) ⊔ t, at every edge atom. Payoff: `Q_top_of_headGapQ` with
`jointPrefixTop_of_Q_top`. Placement: HeadGapQ ⟸ QJ ∧ HeadGap (`headGapQ_of_headGap`) ⟸ QJ ∧ FJ (on the triangle,
`headGap_of_cap`). Probe: HeadGap-oth is refuted by search (R3). HeadGap-loc and HeadGap-prv fail on stored models (an
independent check, i.e. refuted by the stored models fjpl and fjprv; these are counterexamples, not samples-as-support).
HeadGap with the full W_PC is not run as its own search; it follows from FJ (2 enc) on the triangle. Limit: HeadGap
needs the same window as FJ, so it does not by itself split the cross-run step. Its value is that the conclusion a
Lean proof must reach is only a ≰ F(t,J) ⊔ t, a single row outside one join, not a height cap.

**C. Finite abstraction through outputs (FJoutAll).** Status: holds with power in one encoding (R5), provisional.
Candidate: in W_PC with region HT at carried edges replaced by the hinge outputs at every F_t0-prefixed
T ≥ λ_c ⊔ λ_e, FJ holds. Payoff: region HT ⟹ these outputs (`hingeK_U`), so FJoutAll ⟹ FJ. FJoutAll is a
statement about three atoms, six rows and the restriction of F_t to the F_t-prefixed points above three edge joins, so
it is a candidate for an exhaustive finite abstraction: the variables are the ordered set of those prefixed points, the
lines, and F_t on them. The calibrated mutant, outputs at J only, is refuted (R4). Owed:
- the window form (outputs only at the edges of t and t′), untested;
- a second encoding;
- an abstraction run.

The anatomy of R4 (all carried edges pinned, outputs at J holding, and FJ failing at an atom whose J_t = Q_t = 63 < J)
shows that the outputs needed live at prefixed points **below J**, e.g. at P_t (vrf396 column), not at J.

**D. Conjecture C, the cap lands in the exit junction** (`samples only`, not run). With the window hypotheses and J
F_t-prefixed: F(t,J) ≤ t ⊔ t′ ⊔ (F(t,J) ⊓ Π). In the models, F(t,J) ∈ {t′, Π}. If F(t,J) ≤ j could be proved when Π is
not F_t-prefixed-reachable, the cap would follow from j ≤ Π. Proposed only as a direct-round sharpening of the lead,
with s390_rgsh (F(t,J) = Π) as the case it must also cover. Untested here; not a programme of record.

## 9. Probe scripts

All under `brief395/probes/`, run from `brief395/runs/rN/` with
`PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation NPROC=1 python3 ../../probes/ej407.py 2 ALIAS closure 7 18 10 20 only 14 variants N=`.
`FIX=model.json` replays a stored model.

- `ej407.py` is a copy of `direct394/ej406.py`. It keeps the PlaneCap world (NCH0 + min1) with exactly one selected
  edge atom SEL (the §34.3z³⁹⁴ trap), and adds these flags:
  - `prv`: region HT is active at a carried edge (c,e,t0) iff SEL(t0), or t0 ≠ t with t ≤ e (t0's carried edge enters
    t's head junction). Alias NCFJPp.
  - `nxt`: active iff SEL(t0) or NX(t0). NX(t0) is forced when some S-edge c0 → e0 has t ≤ c0 and t0 ≤ c0, e0 with
    t0 ≠ t; t0 is then the atom of the run that starts at t's exit junction. Alias NCFJPn. The replay prints NX.
  - `out`: no region HT. At every carried (c,e,t0) with J F_t0-prefixed, e ≤ F(t0,J) ⊔ t0. Alias NCFJPj.
  - `outa`: no region HT. At every carried (c,e,t0) and every F_t0-prefixed T ≥ λ_c ⊔ λ_e, e ≤ F(t0,T) ⊔ t0. Aliases
    NCFJPa and NCHGa.
  - `hgap`: the conclusion is HeadGap. SAT means SEL t has J F_t-prefixed and some head edge (c,e,t) has e ≤ F(t,J) ⊔ t.
    Aliases NCHG, NCHGo, NCHGl, NCHGt, NCHGp, NCHGn.
  - `hyp`: hypothesis only, with SAT meaning a hypothesis model. Aliases NCNXh, NCPVh, NCOAh.

  Each output prints its quantifier and SAT meaning. The replay asserts the localized hypothesis on the SAT model.
- `lat395.py`: an independent lattice and world (subset order, longest-chain heights, λ, edges, carried/head, regions,
  pins, J_t, Q_t, Π).
- `vrf397.py`: a brute force from the statements (FJ, FJloc, FJoth, FJprv, FJnxt, FJoutJ, FJoutJloc, HG, HGloc, HGoth,
  HGprv, HGnxt, QJloc, and the noJ forms), run as `python3 vrf397.py model.json [S]`.
- `anat395.py`: anatomy printer (`samples only`).

## 10. Pushes owed (lead and C)

- A second encoding of FJnxt and FJoutAll (one-hot: copy cc410 and add the window selector).
- Room in width: W_PC is vacuous at width 23, so push with the relaxation (min1 dropped, ≥ 4 rows per run, or a
  non-minimal S) on a width ≥ 23 corpus.
- Room in cycle length: 9 (runs of length 3).
- The window form of C (outputs only at the edges of t and t′).
- HeadGapNxt as its own search, for a second encoding of the read rung.

## 11. Already failed (do not repeat)

FJloc / PlaneCapQ-loc (s394_fjpl); FJoth (s394_fjpo); FJ without prefixedness (s393_planecap_all); FJ without J ≠ ⊤
(s377_dualab_bcn); FJprv (b395_fjprv, R1); HeadGap-oth (b395_hgoth, R3); HeadGap-loc and HeadGap-prv (fjpl, fjprv,
stored models); FJ from outputs at T = J (b395_fjoutj, R4). Also everything in frontier §4: OutputQ and OutputHead at
width 23, RGSH, zero heads, the one-clean-atom form, HingeGlue, JTMh. Do not decompose FJ as "t's run" plus "the other
runs": every split of that shape is refuted.

## 12. Hard constraints

- Sharpness:
  - FJ fails with HT over t only, over the others only, or over t and the previous atom;
  - FJ fails without J ≠ ⊤ and without J prefixed;
  - FJ fails with outputs at J only.
- Design rules: any proof of FJ or HeadGap at t must read t's own carried HT and the next atom's carried HT (R1/R2 with
  s394_fjpl and s394_fjpo).
- Traps: §34.3z³⁷⁶ (an exists-row column does not put the row on the cycle), §34.3z³⁹² (atom variables must be edge
  atoms), §34.3z³⁹⁴ (selectors exactly one).

## 13. Formalization order

1. Done in this run (HeadGap395.lean, outside `lake build`): `sup_prefixed_of_prefixed`, `headGap_of_cap`,
   `Q_top_of_headGap`, `Q_top_of_headGapQ`, `headGapQ_of_headGap`, `jointPrefixTop_of_headGap`,
   `triangle6_jointPrefixTop_of_FJ`, `junction_capture`. The worker should move these into `lean/Mordor/` and re-check
   them under `lake build`.
2. QJloc(2), a one-run statement (`noClosedCycleK_region`, `hingeK_U`).
3. The exit-junction transfer of §7 as a stand-alone lemma: region HT at (a′,j′,t′) and the output j ≤ F(t,J) ⊔ t
   imply F(t,J) ≤ Π, or directly a ≰ F(t,J) ⊔ t.
4. HeadGapNxt on the 6-cycle, then the triangle closure through `jointPrefixTop_of_headGap`.

No sorry, no new axioms.

## 14. Expected report (one verdict per programme)

| Programme | Verdict expected or reached here |
|---|---|
| A (lead) FJnxt / HeadGapNxt | provisional (1 encoding, with power, #14); target `conditional lemma` or `proves` once the transfer step is proved; `refuted` if the second encoding or room finds a clean window with a failing cap |
| B HeadGap / HeadGapQ | `normal form`: proved in Lean (HeadGap395.lean); HeadGap-oth `refuted` (R3) |
| C FJoutAll | provisional (1 encoding, with power); FJoutJ `refuted` (R4) |
| D cap in the exit junction | `samples only`; untested |

Taxonomy: proves / conditional lemma / normal form / new conjecture / collapses onto X / restatement / refuted /
untestable here / vacuous here.

## 15. Frontier corrections

1. **Ladder §3:** add HeadGapQ ⟸ QJ ∧ HeadGap ⟸ QJ ∧ FJ (on the triangle). The read rung needs only HeadGap (or
   HeadGapQ) plus QJ and head HT [P, HeadGap395.lean, outside lake build]. PlaneCapQ and FJ are not needed on the
   chain.
2. **§8 and §3, "FJ reads HT over t and over the other atoms together"** sharpens to: **over t and the next atom**.
   FJprv is refuted (R1, b395_fjprv) and FJnxt holds (R2, one encoding).
3. **Refuted table §4:** add FJprv, HeadGap-oth and FJoutJ, with the three cex files in `brief395/cex/` (bank
   candidates b395_fjprv, b395_hgoth, b395_fjoutj).
4. **Wording:** §8 states FJ as "F(t,J) ≤ Π" while §3 states it as "F(t,J) ⊔ t ⊔ Π lies below a point of height ≤ 3".
   They are equivalent only when h Π = 3. That holds in every #14 model seen (`samples only`), but the tested form is the
   §3 one.
5. **Bank metadata:** `bank/index.json` for s394_fjpo_none_k2_c718_14 has no S. `direct394/runs.txt` gives
   S = [8,12,14,19,20,24]. `bank/s377_dualab_bcn_k2_c718_14.json` stores no S; brief393 used S = [8,15,17,19,22,24].
6. **Decomposition claim:** the frontier pairs "QJ local in t" with "FJ needs the others". For the read chain the
   accurate pairing is: QJloc reads t's carried edge, and HeadGap reads t's carried edge **and** the next atom's.
   HeadGap-oth is refuted (R3).

Files written (all in `experiments/amalgamation/brief395/`):
- `brief.md`;
- `HeadGap395.lean`;
- `probes/` with `ej407.py`, `lat395.py`, `vrf397.py` and `anat395.py`;
- `cex/` with `b395_fjprv_none_k2_c718_14.json`, `b395_hgoth_none_k2_c718_14.json` and
  `b395_fjoutj_none_k2_c718_14.json`;
- `runs/` with `runs.txt`, `r1`–`r5` (outputs and raw dumps), `fix/` (FIX replays and `fix_summary.txt`),
  `vrf397_bank.txt`, `vrf397_cex.txt` and `lean_HeadGap395.txt`.
