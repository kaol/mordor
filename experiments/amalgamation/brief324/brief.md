# Brief run 30 (frontier-only): WalkAcyclic proved — closed lines never form a cycle (the hinge lemma)

## Repository and pin

/home/user/mordor at **c45b75f** (HEAD, "§34.3z³²³ …"), read-only. Frontier file:
`scratchpad/amr_run48/frontier.md` (§34.3z³²³ snapshot). Items used were checked at source:
`docs/rounds/26-v3.7.md` §34.3z³¹⁸–³²³ (lines 21065–21539), `lean/Mordor/{SelfWalk,WalkAcyclic,SelfExist,SelfStar,
NoTriangle,PLSTrap,ThinColour,PinWorld,SelfLand}.lean`, `experiments/amalgamation/{walk_probe,uhb_probe,planted_lat}.py`,
`direct323/`, `bank/`.

Files of this brief (all under `scratchpad/amr_run48/brief/`):
- `WalkHinge.lean` + `WalkHinge.compile.log` — **7 theorems, no sorry, axioms propext / Classical.choice / Quot.sound**
  (compiled in the scratch build `scratchpad/leanw` synced to c45b75f, `lake env lean`).
- `probes/`: `census.py`, `rotpoly_probe.py`, `uhb_probe_part.py`, `bank_replay_ncc.py`, `bank_smallest.py`, plus
  unchanged copies `walk_probe.py uhb_probe.py ks_probe.py planted_lat.py bank.py`.
- `runs/`: `run1_lpath10.txt run2_lpath11.txt run3_planted6.txt run4{a,b}_kclose_lp10.txt run5{a,b}_kclose_lp11.txt
  census_runs.txt`, JSON dumps; `runs/smoke/` (tester smoke tests, not evidence).
- `cex/`: `b30_cpoly_noZT.json`, `b30_rotm_open.json`.

## Mission

Stop looking for a quantity that decreases along one walk; take the whole cycle at once — one least prefixed point
above all of its lines — and show that a purely local fact at every vertex (the **hinge**) collapses it.

## Frontier (used; definitions restated)

- L of finite height (`NoChain α (H+1)`), F monotone in both arguments, φ = F(⊥,·), Z = φ⁻¹(⊥). **ZT**: φ(B) ≠ ⊥ for
  every B of height ≥ 3. Row x's descent ⊤, F(x,⊤), …; λ(x) = first element of height ≤ 2.
- **Closed** element D: A ≤ φ(A) ⊔ D ⟹ A ≤ D for all A. Every descent element of every row is closed
  (`land_capture`, ThinColour.lean, with c = D); in particular every landing. (Easy facts, used below: closed elements
  are closed under meets and are prefixed, φ(D) ≤ D.)
- Colour = atom of Z that is a φ-value. Node = colour c with c ≤ λ(c) ∈ Z. Walk edge c ⇒ e (`walkRel`,
  WalkAcyclic.lean): both nodes, e ≤ λ(c), λ(e) ≠ λ(c), no S(λ(c))-member below λ(e), e high-column. Star at m:
  every high-column colour τ ≤ m outside S(m) has some q ∈ S(m) below λ(τ).
- Proved before this brief and used: `land_capture`, `join_of_two_atoms`, `eq_of_two_atoms`, `sharedAtom`'s proof
  pattern (NoTriangle.lean), `selfStarLand_of_acyclic`, `selfZExist`, `star_W0` (SelfStar.lean), `colourGain`
  (PairTrap.lean), `exit_atom`, `ta_iff_lands`, `exists_first_low`, `mem_one_iff`, `bot_bot_of_a`.
- Open at the pin: WalkAcyclic (no directed cycle of `walkRel`), the only open premise of KEdge in the chain
  KEdge ⟸ `selfZExist` ∧ `selfStarLand_of_acyclic` ⟸ WalkAcyclic; KS's open step KJoin = KEdge ∧ KClose.

## Ladder audit

1. **walkRel is a rotation relation (paper).** For nodes c, e with e ≤ λ(c), λ(e) ≠ λ(c): λ(c) = c ⊔ e and
   λ(e) ∩ λ(c) = {e} (`eq_of_two_atoms`); so with S(m) exact, "no S(λ(c))-member below λ(e)" ⟺ e ∉ S(λ(c)) ⟺
   λ(e) ≠ λ(c) — redundant; and "e high-column" follows from `sharedAtom` (ZT). A minimal directed cycle is a chordless
   **rotating polygon**: atoms c₀…c_{k−1}, λ(c_i) = c_i ⊔ c_{i+1}, consecutive lines distinct (a vertex on a third line is
   a chord, which shortens the cycle). The Lean proof below does not need this reduction: it works for every relation
   contained in "c ≤ L c, e ≤ L c, e ≤ L e, L e ≠ L c" with closed L.
2. **The room witness for a cycle was mis-stated.** A k-cycle needs a chordless k-gon of lines in the lattice, not a
   3-edge walk. Census (`census.py`, lattice structure only): chordless polygons exist in lpath 10 4 5 6 6 (3/4 lattices,
   k 4–5), lpath 11 3 8 5 6 (3/4, k 4, 6), lpath 11 3 9 8 7 (5/5, k 4–7), planted 6 5 3 30 3 (11/30, k 4–6), poly r 4
   (5/5, 6/6), poly 11 3 10 8 6 (5/5, k 4–6). The §323 WC0 runs therefore had structural room; P3 was not the witness.
3. **WalkAcyclic is now a theorem**, with no Finite, no a(⊥)=⊥, no Z, no colours, no NoFix, no ColourGain, no Tb, no
   chordlessness, any length: ZT + closedness of landings alone (below). This matches §323's observation that it held
   in the base world without NoFix and without the no-K-edge condition.
4. **KEdge is proved** (finite lattices) in repository terms: `selfStarLand_exists`. Hence KS's open step is **KClose
   alone**: KS ⟸ KClose [paper, below]. And **CertAtom ⟸ KHint** [P `certAtom_of_kHint`], KHint = "every K-EDGE pair of
   colours shares a colour" — strictly weaker than hint. Placement note: in W0, NoFix + (`selfStarLand_exists`,
   `star_W0`) forces a K-edge bad pair, so "W0 ∧ NoFix ⟹ KHint" is the target in other words (contradiction mode);
   KHint as an unconditional W0 statement is a genuine rung (it may fail in W0 models that have a fixed atom).

## Reuse (real names)

`land_capture`, `join_of_two_atoms` (ThinColour.lean); `eq_of_two_atoms`, `selfZExist`, `selfStarLand_of_wf`,
`walkStep`, `selfWit` (SelfWalk.lean); `walkRel`, `wellFounded_of_acyclic`, `selfStarLand_of_acyclic`
(WalkAcyclic.lean); `sharedAtom`, `noTriangle_core` (NoTriangle.lean: the least-prefixed-point pattern);
`star_W0`, `selfStar_land` (SelfStar.lean); `colourGain` (PairTrap.lean); `exit_atom`, `ta_iff_lands`
(LateParent.lean); `exists_first_low` (StairB1.lean); `mem_one_iff`, `bot_bot_of_a` (Normalize.lean).

## Lead programme A — the hinge lemma and NoClosedCycle  (status: **proved in Lean**)

**Candidate (now theorem) `hinge`.** L₀ (height 2) and L₁ (height ≤ 2, L₁ ≰ L₀) closed, sharing an atom b, ZT above
L₀. Then b ≤ φ(T) for **every** prefixed T ≥ L₀ ⊔ L₁.

*Proof.* U := least prefixed point above L₀ ⊔ L₁ (sInf of the prefixed points above; prefixed by monotonicity); U ≤ T.
(1) If L₀ ≤ φ(U) ⊔ L₁ then φ(U) ⊔ L₁ is a prefixed point above L₀ ⊔ L₁ (φ(φ(U) ⊔ L₁) ≤ φ(U)), so U ≤ φ(U) ⊔ L₁ and
closedness of L₁ gives L₀ ≤ U ≤ L₁: absurd. (2) U > L₀ is high. Take a high w ∈ [L₀, U] with φ(w) ⊔ L₀ ≤ w of least
height. v := φ(w) ⊔ L₀ satisfies φ(v) ⊔ L₀ ≤ v; v = w would give w ≤ L₀ (closedness), and a high v < w contradicts
minimality; so v is low, v = L₀, φ(w) ≤ L₀, and φ(w) ≠ ⊥ (ZT). If φ(w) = L₀ or φ(w) is an atom ≠ b, then
φ(U) ⊔ L₁ ≥ φ(w) ⊔ b ⊔ L₁ ≥ L₀ (two atoms of L₀ join to L₀), contradicting (1). So φ(w) = b ≤ φ(U) ≤ φ(T). ∎
(It is `sharedAtom` with w ≤ U exported, plus the observation that the shared atom is forced to be b.)

**`noClosedCycle`.** A nonempty set S of atoms, each c below its own closed low L(c), each with a successor e ∈ S
(e ≤ L(c), L(e) ≠ L(c)) and a predecessor p ∈ S (c ≤ L(p), L(c) ≠ L(p)), is impossible under ZT.

*Proof.* T := least prefixed point above every L(c). Each L(c) = c ⊔ e has height 2. At c, `hinge` with lines L(p),
L(c) gives c ≤ φ(T). So every L(c) = c ⊔ e ≤ φ(T); φ(T) is prefixed (φ(T) ≤ T) and above every L(c), so T ≤ φ(T);
then T ≤ φ(T) ⊔ L(c) and closedness give T ≤ L(c); with its successor e, L(e) ≤ T ≤ L(c), heights equal, L(e) = L(c):
absurd. ∎  (Why the old route stalled: with ONE prefixed point T and only closedness of the lines, φ(T) may meet the
polygon in alternate vertices {c₀, c₂, …} and nothing propagates; the hinge uses a separate least prefixed point U_i
per vertex, which forces the vertex itself into φ(U_i) ≤ φ(T).)

**`exists_pendant`** (tool for the next step). In any family 𝓕 of closed height-2 elements with two distinct members,
under ZT, some member has at most one **hinge atom** (an atom lying on another member). Same proof. So the atom–line
incidence graph of closed lines (all landings, all height-2 descent elements of all rows) is a forest.

**Conditional payoff, now unconditional** (all in `WalkHinge.lean`):
- `walk_acyclic`: ∀ x, ¬ TransGen (walkRel F H Col k Sm) x x — from `noClosedCycle` with S = the nodes on a cycle
  through x (successor/predecessor read off `TransGen.tail'_iff` / `head'_iff`), L(c) = (F c)^[k c] ⊤ closed by
  `land_capture`. Hypotheses: `NoChain`, ZT, colours are atoms, their k-th iterates low. Nothing else.
- `selfStarLand` ([Finite α]) = `selfStarLand_of_acyclic` + `walk_acyclic`: SelfStarLand proved.
- `selfStarLand_exists` ([Finite α]) = `selfStarLand` + `selfZExist`: **KEdge in repository terms**: a(⊥)=⊥, ZT,
  ColourGain at every colour, exit colours are colours, NoFix (φ(λ(x)) ≠ x), and no K-edge bad pair (`hkb`) give a
  node whose landing is a star. Contrapositive: NoFix ∧ no star ⟹ some K-edge bad pair.
- `certAtom_of_kHint` ([Finite α], W0: a(⊥)=⊥, R₂ tight, h(⊤) > 2): KHint ⟹ some atom of R₁ is μ-fixed (the
  `certAtom_of_hint` conclusion form). Proof: under ¬CertAtom, `colourGain` gives ColourGain and a colour, `exit_atom`
  gives hexCol, ¬CertAtom gives NoFix; `selfStarLand_exists` gives a star node; `star_W0` refutes it.

**Placement.** WalkAcyclic [P] ⟹ SelfStarLand [P] ⟹ KEdge [P] (finite). CertAtom ⟸ KHint [P] ⟸ hint.
KS ⟸ KClose (paper: in W⁺ ∧ NoFix, D_p at a star landing m contradicts `selfStar_land` — Tb holds at every atom below
m ∈ Z in W⁺ — so D_p at all stars gives NoStar; `selfStarLand_exists` then gives a K-edge bad pair; KClose finishes).
Also: in W⁺ ∧ NoFix ∧ NoStar a bad pair exists automatically (hint-failure inert, as SSL0 showed).
**Testability:** theorem; probes below are an independent encoding check. **Hypothesis world:** ZT only (models
abound). **Counterexample anatomy:** none exists; sharpness: dropping ZT gives cycles (bank `b30_cpoly_noZT`, |L| 17,
H 6); dropping the last rotation gives open rotating paths with collinear ends (`b30_rotm_open`, |L| 17).
**Mode:** signature inversion. **Limit:** it says nothing about K-edge bad pairs; KClose remains.

## Programme B — KClose by closure collapse  (status: KClose `provisional`, pushed into walk room, one encoding there)

**Candidate (conjectural; the worker's statement, §318/§319).** In W⁺ ∧ NoFix ∧ NoStar, D_p (λ(J) ≰ J) at the join J
of every K-edge bad pair with J of height 2 in Z is impossible.
**Conditional payoff (paper):** CertAtom ⟸ KS ⟸ KClose (above; every piece but KClose is [P]).
**Placement:** KS ⟸ KClose; KClose ⟸ HingeFamily (below) via `exists_pendant` [P].
**Testability:** finitely refutable in W⁺ (relaxation of W0 ∧ NoFix, which is empty). **Hypothesis world:** W⁺ ∧ NoFix
∧ NoStar has models (V0 below: 3/4, 4/4). **Mutant:** K123 (D_p only at K-edge joins whose source lands in Z), refuted
and banked (`s319_k123_nostar_h6`).
**Counterexample anatomy:** unknown; a failure would be a W⁺ ∧ NoFix ∧ NoStar model whose every K-edge bad pair has a
non-PJ join or a D_p-satisfying join. Room pushed this round: walk-length room (lpath H 10–11).
**Mode:** signature inversion (the frontier's located-D_p families — Dj, DpL, DpUp, PairSelfLoc, K123, KX, KAS, KJS,
SL alone — all fixed in advance WHERE the violator sits and all failed; §308's rule says the D_p must be chosen
"globally/extremally"). The hinge argument is the global form: one least prefixed point over a family, local hinges
everywhere, collapse.
**Decisive open step, named: HingeFamily.** From D_p at all K-edge joins (W⁺ ∧ NoFix ∧ NoStar), exhibit a family 𝓕 of
≥ 2 distinct closed lines (landings / height-2 descent elements of rows of Z) in which **every** member has two hinge
atoms; `exists_pendant` then gives the contradiction. Equivalently: show that D_p at K-edge joins forces a second hinge
atom on every pendant line of the landing forest. Order of attack: (i) samples first — in the K123 mutant models
(runs 4–5 dumps), locate the pendant lines of the forest of Z-row landings and the D_p violators; (ii) a located
candidate is admissible only if its location is a pendant line (global), not a relation to one colour's landing.
**Limit:** HingeFamily may be false while KClose is true (the pendant line may be killed by Tb/NoFix rather than by a
second hinge); then the step is "pendant line ⟹ μ-fixed atom or star".

## Programme C — normal forms around KHint  (status: [P] rung + paper placement)

`certAtom_of_kHint` [P]. KHint is weaker than hint (only K-edge pairs), so it replaces hint as the lowest proved
sufficient condition of that shape. Contradiction-mode form "W0 ∧ NoFix ⟹ KHint" is a **restatement** of CertAtom
(KEdge [P] + `star_W0` force a K-edge bad pair in W0 ∧ NoFix). Its W⁺ relaxation is exactly KS's K-half plus the star
half — so C **collapses onto KS/KClose** for further work; record the rung, do not open a separate line.
Owed: Lean `ks_of_kClose` (W⁺ form) assembling `selfStar_land` + `selfStarLand_exists`; KHint's hypothesis profile.

## Probe scripts (encodings in words)

- `census.py KMAX corpus…`: lattice structure only. Counts chordless line polygons (atoms c_i, lines c_i ⊔ c_{i+1} of
  height 2, consecutive lines distinct, no vertex on a non-incident polygon line), k = 4…KMAX, and the longest chordless
  line path. Not a SAT run.
- `rotpoly_probe.py KMAX COLS corpus… [maxn N] [part I P] [allrows]` (written from the statements, not from
  walk_probe): one-hot F for row ⊥ and the rows of polygon/path atoms (other rows constant ⊤ — WLOG for these columns,
  which only involve φ and vertex rows), monotone in both arguments; exact iterates and first-low landings. Columns
  (SAT = the column's statement has a model; for a candidate, it FAILS): **CPOLY** some chordless polygon all of whose
  lines are φ-closed (exact ∀A clauses on row ⊥) — the Lean `noClosedCycle`; **CPOLYm** mutant: k−1 lines closed,
  closing line free; **ROT** some polygon with λ(c_i) = c_i ⊔ c_{i+1} for all i (rotating polygon = minimal walk cycle);
  **ROTm** mutant: k−1 rotating lines, closing line free; **PATH3** room: an open chordless path of 3 rotating lines;
  guards `+ZT` (φ(B) ≠ ⊥ for B high), `+A0` (a(⊥)=⊥), `+ZM` (rotating lines in Z), `+TB` (Tb at rotating vertices);
  POLY/POLYm (landings of arbitrary low rows) need `allrows` and did not finish one H-10 lattice in 590 s (that run
  was stopped and returned to budget). Every SAT model replayed definitionally (`replay`, full table F).
- `uhb_probe_part.py`: the tree's `uhb_probe.py` @ c45b75f with only `part I P` added (two anchors, each asserted to
  match once). NB its dump names do not carry the part, so `runs/uhb_*` hold only part 1/2 models of runs 4–5.
- `bank_replay_ncc.py`: definitional replay over `bank/*.json` (samples only).
- `bank_smallest.py`: re-checks a dump's smallest model from the definitions and writes it to `cex/`.
Run from `runs/` with `PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation`.

## Report lines (exact runs: 5 of 5 used; one stopped run returned to budget)

Room per corpus: lpath 10 4 5 6 6 maxn 40: |L| 32–40, H 10, width 8–12, chordless polygons k 4–5 in 3/4 lattices,
rotating 3-line paths (PATH3) 3/4. lpath 11 3 8 5 6 maxn 40: |L| 35–39, H 11, width 8–9, k 4 and 6 in 3/4, PATH3 4/4.
planted 6 5 3 30 3: |L| 17–25, H 6, width ≤ 7, k 4–6 in 11/30, PATH3 14/30.

```
CPOLY+ZT (noClosedCycle, polygon form) | lpath 10 4 5 6 6 maxn 40 (exact) | ∃ chordless polygon of φ-closed lines, SAT = fails
   | ZT world, polygons 3/4 | 0/4 | CPOLYm+ZT 1/4 -> holds with power (theorem)
CPOLY+ZT | lpath 11 3 8 5 6 maxn 40 (exact) | same | polygons 3/4 | 0/4 | CPOLYm+ZT 2/4 -> holds with power (theorem)
CPOLY+ZT | planted 6 5 3 30 3 (exact) | same | polygons 11/30 | 0/30 | CPOLYm+ZT 8/30 -> holds with power (theorem)
ROT+ZT (WalkAcyclic, rotating polygon; no Z, no colours) | lpath 10 (exact) | ∃ rotating polygon, SAT = fails
   | ZT world | 0/4 | ROTm+ZT+ZM 1/4 -> holds with power (theorem)
ROT+ZT | lpath 11 3 8 5 6 (exact) | same | 0/4 | ROTm+ZT+ZM 2/4 -> holds with power (theorem)
ROT+ZT | planted 6 5 3 30 3 (exact) | same | 0/30 | ROTm+ZT+ZM 8/30 -> holds with power (theorem)
profile (not power): ROT without ZT 3/4, 3/4, 11/30; CPOLY without ZT 3/4, 3/4, 11/30 -> ZT is used (bank b30_cpoly_noZT)
KClose (uhb_probe KJ, wplus noStar) | lpath 10 4 5 6 6 maxn 40 (exact, two parts) | W⁺∧NoFix∧NoStar∧hint fails∧D_p at
   K-edge joins, SAT = fails | V0 3/4 | 0/4 | K123 2/4 -> holds with power (provisional; walk-room push)
KClose | lpath 11 3 8 5 6 maxn 40 (exact, two parts) | same | V0 4/4 | 0/4 | K123 3/4 -> holds with power (provisional)
   (cheap corpus for KClose: the worker's §319 run, KJ 0/30, K123 4/30 at planted 6 5 3 30 3 — cited, not re-run)
bank replay (samples only): 95 ZT models of bank/, 24 host a chordless polygon; CPOLY 0, ROT 0, CPOLYm 9.
```

## Pushes owed

- KClose: second encoding (`ks_probe.py` down-set) at lpath 10/11; lpath 11 3 9 8 7 (walk length 3 in 2/5); width
  (planted 8 7 11 8 3 maxn 40) is on file (§318 KS 0/5) but KClose = KJ+noStar there is not.
- Programme A needs no push (theorem); the rotpoly columns are only an encoding cross-check.

## Already failed (do not repeat)

- Measures along the walk: landing index, |S(m)|, colour counts (samples, §322); Walk2 (no 3-edge walk) refuted
  (`s323_walk3_h11`). Extremal self-colour choices for the star (49 misses, §321).
- Located D_p families: Dj, DpL, DpUp, DpT, PairSelfLoc (`s308_*`), JoinDp, BreakLand, CornerDp, hint/DpL/DpUp/
  PairSelfLoc in W⁺ (`s309_*`), SinkClose/SinkAll (`s312_*`), per-pair UHB, 2-/3-cycle closures (`s311_*`), StarClose
  relatives (`s315_*`), one-defect families (`s316_*`), JK/DDK/J2/JA/DDL (`s317_*`), KAS, KJS, SL alone, DDK k 5
  (`s318_*`), K123, KX (`s319_*`). Inference (not replayed): "D_p at every node landing" is refuted by the W⁺ DpL
  models in `s309_*` (node landings are colour-row landings in Z) — confirm by bank replay before citing.
- L2 (no K-edge bad ⟹ bad-pair-free sink), abstract SelfExist on landing sets (§320).

## Hard constraints

- ZT is necessary for NoClosedCycle/WalkAcyclic (bank `b30_cpoly_noZT`); a(⊥)=⊥, Z, NoFix, ColourGain, Tb are not used.
- KEdge uses NoFix only through `selfZExist`/`walkStep` (exits) and ColourGain through `selfExist`/`selfWit`.
- Design rules on file: hint uses NoFix beyond ColourGain (§318); D_p must be chosen globally/extremally (§308);
  NoFix is local in ColourGain and ClosedHint (`colourGain_local`, `fixFree_closed_bad`).

## Formalization order

1. Install `WalkHinge.lean` as `lean/Mordor/WalkHinge.lean` (imports `Mordor.WalkAcyclic`, `Mordor.SelfStar`), add
   `import Mordor.WalkHinge` to `lean/Mordor.lean` after line 159, build; check `#print axioms`.
2. `ks_of_kClose` (W⁺ form): `selfStar_land` + `selfStarLand_exists`.
3. Programme B's HingeFamily, after the samples in (i).
No sorry, no new axioms.

## Expected report

One verdict per programme: A `proves` (WalkAcyclic, SelfStarLand, KEdge; plus `exists_pendant`,
`certAtom_of_kHint`); B `provisional` (pushed) / `needs direct proof` for HingeFamily; C `conditional lemma` +
`collapses onto KS/KClose`. Ladder updates as in the audit.

## Frontier corrections

1. **WalkAcyclic is proved** (`walk_acyclic`), hence SelfStarLand (`selfStarLand`) and KEdge (`selfStarLand_exists`)
   on finite lattices. "KEdge restatement in repo terms owed" is discharged by `selfStarLand_exists`.
2. KS's open step is **KClose alone** (KJoin = KEdge ∧ KClose with KEdge [P]); KS ⟸ KClose needs `selfStar_land`
   (not `star_W0`, which is W0-only) for the star half in W⁺. The frontier's "(the S case directly by star_W0)" holds
   for the W0 payoff only.
3. New rung **CertAtom ⟸ KHint** [P `certAtom_of_kHint`], below hint. §307's "ONLY OPEN STATEMENT: hint" is stale.
4. The walk's S-condition and high-column condition are redundant for edges between nodes (audit item 1); a minimal
   walk cycle is a chordless rotating polygon.
5. Room for a walk cycle is a chordless k-gon of lines, not a 3-edge walk; new room dimension "polygon length k":
   reached k 7 (lpath 11 3 9 8 7), k 4–6 at H 6 (planted 6 5 3 30 3), k 4–6 (poly 11 3 10 8 6). The §323 sentence
   "WalkAcyclic holds where 3-edge walks exist; 4-cycles still have no room on the quadrilateral corpora" mixes two
   different rooms.
6. "WalkAcyclic needs a measure decreasing along walk edges (clue λ(m) = λ(τ))" — obsolete; the proof uses no measure.
7. The frontier's ladder line "walk_no_three (+ trivial 2): no cycles of length ≤ 3" is now subsumed (any length).
8. Vacuity map: W⁺ ∧ NoFix ∧ NoStar has models at H 10–11 (V0 3/4, 4/4) and in it a bad pair exists automatically
   (KEdge); "hint fails" is a redundant guard there.
9. Process: `uhb_probe.py` dump names carry neither the part nor the run; split runs overwrite (seen in this brief).
