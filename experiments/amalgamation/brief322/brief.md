# Brief run 29 (frontier-only): NoFix acts only at pierced exits; KEdge is now a NoFix-free walk-termination statement

## Repository and pin
`/home/user/mordor` at **735fbeb** (read-only; `git status` clean at the end of this brief). Source checked: log
`docs/rounds/26-v3.7.md` §34.3z³¹⁸–³²¹ (lines 21065–21382); Lean `SelfExist.lean`, `SelfStar.lean`, `LocalCG.lean`,
`NoTriangle.lean` (`noTriangle`, `sharedAtom`), `ThinColour.lean` (`land_capture`, `join_of_two_atoms`,
`phi_low_colour`), `LateParent.lean` section `Landing`; tester `experiments/amalgamation/uhb_probe.py`.

Brief directory: `/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run46/brief/`
(`brief.md`, `SelfWalk.lean`, `SelfWalk.compile.log`, `probes/`, `runs/`, `cex/`).

## Mission
Stop asking NoFix to "break the cycles" of the self-colour walk. NoFix acts only where an exit landing is pierced by
another landing (proved). So what remains of KEdge does not involve NoFix: the walk relation on self-landings is
well-founded. Prove that by a measure or an invariant of the whole relation, not by choosing an extremal self-colour.

## Frontier (used here; checked at source)
- World and definitions as in the frontier file §1. The **base world** of this brief is the §319 minimal world without
  NoFix: a(⊥) = ⊥, ZT, n1, h(⊤) ≥ 3, some PJ, colour rows land with ColourGain, PJ rows land. No Tb, no unboundedness.
  NoFix = no atom q ∈ Z with λ(q) ∉ Z and φ(λ(q)) = q. A μ-fixed atom is a φ-value, so NoFix only concerns colours:
  NoFix ⟺ φ(λ(c)) ≠ c for every colour c.
- **Node**: a colour c with c ≤ λ(c) = m ∈ Z (a self-colour landing in Z). S(m) = {atoms q ≤ m with λ(q) = m}.
  **Witness at m**: a high-column φ-atom τ ≤ m with τ ∉ S(m) and no member of S(m) below λ(τ). m is a **star** iff
  S(m) ≠ ∅ and m has no witness.
- **Walk edge** c ⇒ τ: c and τ are nodes, and τ is a witness at λ(c).
- Established tools used: `selfExist`/`selfExist_contra` (SelfExist.lean), `noTriangle`, `sharedAtom` (NoTriangle.lean),
  `land_capture`, `join_of_two_atoms`, `phi_low_colour` (ThinColour.lean), `star_W0` (SelfStar.lean).
- Open target of the run: SelfStarLand (§321). In the minimal world with NoFix, no K-edge bad pair and hint failing,
  some node's landing is a star. KEdge ⟸ `selfExist` ∧ SelfStarLand.

## What is new in this brief (all in `SelfWalk.lean`; built against leanw @ 735fbeb; axioms propext, Classical.choice, Quot.sound; no sorry)
1. **`exitPierce`** (ZT plus closed landings only). An exit landing L of height 2 shares an atom with another low
   landing M ≰ L only at its exit colour: s ≤ L, M ⟹ s = φ(L). Proof: `sharedAtom` gives a high w ≥ L with φ(w) = s,
   and ⊥ ≠ φ(L) ≤ φ(w) = s.
2. **`witness_exit_fixed`** (the walk's case A). A self-atom τ that also lies on a second landing m ≠ λ(τ) of height 2
   is μ-fixed whenever λ(τ) exits. **This is the whole of NoFix's role in the walk.** Without NoFix the walk stops at a
   μ-fixed atom. Samples: in all 59 stored no-NoFix models, the witness at a non-star self landing is μ-fixed.
3. **`exitAbsorb`** (closedness only, no ZT). If e ≤ φ(L) and f ≠ e are atoms of a low landing L, every landing through
   f lies above L.
4. **`selfWit`** (no Tb, no NoFix, no hint failure; uses ColourGain and no K-edge bad pair). If a node has a witness,
   it has a witness e that is a self-colour, with λ(e) ≠ λ(c), no S-member below λ(e), and e high-column. Proof:
   - `hkb c τ` gives e ∈ K(c) ∩ K(τ), so e ∉ S(λ(c)).
   - If e is self: ColourGain makes λ(e) a line, `sharedAtom` makes e high-column, and an S-member on λ(e) would force
     λ(e) = λ(c).
   - Otherwise `hkb τ e` and `hkb c e` give atoms f and g. `noTriangle` on λ(c), λ(τ), λ(e) with the atoms e, g, f
     forces λ(c) = λ(τ), so c ≤ λ(τ), which is absurd.

   **The walk's case (B) is not a separate branch.**
5. **`selfZExist`**: ZT, ColourGain at one colour, no K-edge bad pair and NoFix give a node. Proof:
   - `selfExist_contra` gives a self-colour c.
   - If λ(c) exits, its exit colour e ≠ c (by NoFix) is a self-colour, by `exitAbsorb` or because e ∈ K(e).
   - λ(e) ≠ λ(c) by NoFix, and λ(e) ∈ Z by `witness_exit_fixed` and NoFix.
6. **`walkStep`**: with NoFix, every non-star node has a walk edge.
7. **`selfStarLand_of_wf`**: if the reversed walk relation is well-founded and a node exists, some node's landing is a
   star. The hypotheses are ZT, a(⊥) = ⊥, ColourGain at every colour, no K-edge bad pair and NoFix. **Hint failure
   is not used.**
8. **`walk_no_three`**: there is no walk cycle of length 3 (`noTriangle` + `join_of_two_atoms`). A 2-cycle is impossible
   directly: c, τ would lie on both landings, which forces them equal. **Every walk cycle has length ≥ 4.**

## Ladder audit
- **SelfStarLand carries an inert hypothesis.** Replace "hint fails" by "some node exists" and call the result SSL0. SSL0
  has 0 failures on all five corpora, with the calibrated mutant (NoFix dropped) failing 22/30, 10/10, 7/7, 7/9 and
  4/4. `selfZExist` supplies the node. So KEdge ⟺ KEdge′ := "NoFix ∧ NoStar ⟹ some K-edge bad pair" (minimal world).
  A K-edge bad pair already makes hint fail.
- **New rungs, with their placement proofs:**
  - KEdge′ ⟸ WalkWF. Proof: `selfZExist` gives a node; `selfStarLand_of_wf` gives a star at a node's landing. This
    contradicts NoStar.
  - On a finite lattice, WalkWF ⟺ WalkAcyclic.
  - WalkAcyclic ⟸ Walk2 (no 3-edge walk through distinct nodes). A cycle of length ≥ 4 contains such a walk, and
    shorter cycles are excluded by item 8.
- **The superseded rungs:**
  - SelfToStar ⟸ SelfStarLand ⟸ "SelfZExist ∧ SelfWit ∧ ExitPierce ∧ WalkAcyclic". The first three are now Lean, so
    SelfStarLand′ (without hint) ⟸ WalkAcyclic.
  - The §321 open-step text ("NoFix must break cycles; case A/B") is superseded by the two rungs above.
- **Equivalence check.** WalkAcyclic is **not the target in other words**. It holds (0 exact failures) in the base world
  without NoFix. In that world SelfStarLand is false (SSLm/SSL0m models), and the walk terminates at μ-fixed atoms
  instead of stars.
- Placements re-derived and unchanged: `selfExist` (no Tb/NoFix/hint); `star_W0` (W0 forbids stars, so W0 ∧ NoFix ⟹
  a K-edge bad pair, given KEdge′).

## Reuse
`sharedAtom`, `noTriangle`, `helly_landings` (NoTriangle.lean); `land_capture`, `join_of_two_atoms`, `phi_low_colour`
(ThinColour.lean); `selfExist_contra` (SelfExist.lean); `star_W0`, `selfStar` (SelfStar.lean); `colourGain_local`,
`fixFree_closed_bad` (LocalCG/LocalSink.lean: the same "NoFix is local" pattern for ColourGain and ClosedHint);
`iter_antitone_of_le`, `eq_of_le_of_height_ge`, `exit_atom`, `land_unique` (LateParent.lean §Landing). New:
everything in `SelfWalk.lean` above.

## Lead programme: WalkAcyclic (walk termination, NoFix-free)
- **Candidate (conjectural).** In the base world (a(⊥) = ⊥, ZT, n1, colour rows land with ColourGain, PJ rows land;
  **no NoFix, no K-edge condition, no hint failure, no Tb**), the walk digraph on nodes has no directed cycle.
  Equivalently, the reversed relation is well-founded, which is the form `selfStarLand_of_wf` takes.
- **Conditional payoff (proved in Lean).** WalkAcyclic ⟹ (via `selfZExist` + `selfStarLand_of_wf`) in the minimal
  world, NoFix ∧ no K-edge bad pair ⟹ some node landing is a star. That is SelfStarLand without its hint hypothesis,
  hence KEdge. Then, with `star_W0`: W0 ∧ NoFix has a K-edge bad pair, and KS reduces to **KClose alone**.
- **Placement.** KEdge ⟸ WalkAcyclic ⟸ Walk2. The rung sits strictly below KEdge: a NoFix-free statement about
  self-landings, ZT and ColourGain.
- **Testability**: finitely refutable.
- **Hypothesis world**: the base world, which has models (V0 26/30 at H 6; nodes in most models).
- **Counterexample anatomy.** A directed cycle of length ≥ 4 (proved). That needs ≥ 4 nodes whose ≥ 4 distinct
  Z-lines form a polygon, consecutive lines meeting in a node. Room needs a closed chain of ≥ 4 height-2 elements of
  Z. The `poly H M SEED CNT r` corpus (new, `probes/planted_lat.py`) plants an r-gon of height-2 elements for this.
- **Evidence.**
  - WC0 (cycle exists) has 0 failures on H 6, poly H 7, poly H 10.
  - The 3-edge walk P3 also has 0 failures everywhere, so **WC0 is silent about cycles: no corpus hosts even the
    path a 4-cycle contains**.
  - The stronger Walk2 (= ¬P3) holds against its nearest refuted relative "no 2-edge walk" (P2 SAT: poly10 2/7,
    k4 3/9, width 1/4).
  - So Walk2 is `provisional`, and WalkAcyclic is supported only through it.
- **Mode**: signature inversion. NoFix is localized (it acts at pierced exits), and the extremal choice of self-colour
  is replaced by well-foundedness of the whole walk relation.
- **Limit**: gives KEdge, not KClose (D_p at K-edge bad-pair joins), the other half of KS.
- **Decisive open step: WalkMeasure.** Find ν on nodes with ν(τ) < ν(c) on every edge c ⇒ τ, or prove directly that
  no 3-edge walk exists (Walk2).
  - Rejected measures, from samples over 631 stored edges:
    - landing index i(c): i(τ) > i(c) on 422 edges, = on 153, < on 56;
    - i(row λ(c)): >, =, < all occur (76 / 412 / 122);
    - i(row m) − i(c): no consistent sign (one sign on 371 of 646 edges).
    - §321 also reports that |S(m)| and the colour count below m both fail.
  - Leads (samples only):
    - λ(row m) = λ(τ) on 602/631 edges, so the walk mostly follows the landing map of line rows m ↦ λ(m);
    - a star landing has λ(row m) = m on 2954/3764 node instances;
    - every observed 2-walk ends at a twoSelf star (|S| = 2).
  - Paper facts for the attempt:
    - closedness alone cannot exclude 4-gons (the `noTriangle` lfp argument leaves one atom of φ(T) per line, e.g.
      alternate vertices), so rows must enter;
    - for a node c the descent satisfies u_j ≥ ψ_c^j(⊤) with ψ_c(A) = φ(A) ⊔ c (induction: u_{j+1} = F(c,u_j) ≥
      φ(u_j) and c ≤ u_{j+1}), so λ(c) ≥ κ(c) := gfp ψ_c;
    - every non-initial walk vertex lies on two closed lines, so it is a closed atom (κ(τ) = τ).
  - Recommended first move (exact, direct round): narrow **which hypotheses P3's UNSAT uses**. Drop ColourGain, PJ-row
    landing, n1 and the high-column requirement one at a time, at poly H 10 and k 4. The surviving world names what the
    measure must read.

## Other programmes
**B. Walk2 (bounded form)**: `provisional`, one encoding.
- Statement: no witness walk with 3 edges through distinct nodes (base world).
- Payoff: Walk2 ⟹ WalkAcyclic ⟹ KEdge (above).
- Evidence: P3 0/30 H 6, 0/10 poly H 7, 0/7 poly H 10, 0/9 k 4, 0/4 width. The mutant P2 (nearest refuted relative)
  fails 2/7, 3/9 and 1/4; it was not run at H 6 or poly H 7.
- **Bounded shape warning.** Two-edge walks appear only from H 8, so walk length may grow with height. Walk2 must be
  pushed to H 12 and poly r = 5 before it counts.
- If Walk2 falls at greater height while WC stays 0, keep only WalkAcyclic and look for a height-type measure.

**C. LocalNoFix for KS / KClose** (signature inversion applied to the other half): `unprobed`, so silent.
- Candidate: KS (equivalently KClose, given KEdge) holds in W⁺ with NoFix weakened to pNF := "no μ-fixed colour lies
  on a second low landing" (fixed atoms allowed only unpierced).
- Payoff: KS_pNF ⟹ KS, since NoFix ⟹ pNF. In contradiction mode, a W0 model with a bad pair would then carry a
  *pierced* μ-fixed atom, which locates the certificate.
- Rationale: `witness_exit_fixed` and `colourGain_local` show that NoFix enters KEdge and ColourGain only through
  exits pierced by other landings.
- Probes owed: a world flag pNF in `walk_probe.py` (one guard literal), columns KS and KJ, mutant = KS under no NoFix
  at all (expected to fail: `s318_w0cg_hint_h6`-type models).

(Programme "hint is inert" is folded into the ladder audit: SSL0 probes plus Lean.)

## Probe scripts (`probes/`; run from `runs/` with `PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation`)
- **`make_walk_probe.py`** builds `walk_probe.py` from `uhb_probe.py` @ 735fbeb. Every anchor is asserted to match
  exactly once (`walk_header.txt`, `walk_enc.txt`, `walk_replay.txt`; the header is in the output).
  - The base world is enforced by the uhb encoding with `noTb noUnb`.
  - NoFix, noKedge and noSelfStar become guard literals gNF, gNK and gNSS.
  - The UHB frontier section is removed.
  - New exact variables: hcsx(t) (high-column), node(c,m), selfZ(c).
  - Sound edge literal e(c,t,m): node(c,m), selfZ(t), hcsx(t), ¬λ(t)=m, and no q with λ(q)=m below λ(t).
  - CY: nonempty set, each member has an edge into it.
  - P2/P3/P4: one-hot positions, distinct nodes, consecutive edges.
  - SW: a node with a sound star witness, and every atom t of m that is self ∧ high-column ∧ λ(t) ≠ m has an S-member
    below λ(t).
  - SZ/sZ: no node / some node.
  - Lattices are solved in a fork pool (`jobs J`) inside one invocation.
- Every SAT model is replayed by `wreplay` from the full table (assertion in the tester). The banked ones are replayed
  again by the independent `replay_cex.py`/`mdl.py`.
- `planted_lat.py`: a copy of the repo's, plus the `poly` corpus (an asserted planted r-gon of height-2 elements, height
  exactly H).
- Replay-only (samples, never evidence): `mdl.py`, `anat.py`, `collect.py` (pool of 383 stored minimal-world models
  with a bad pair and no K-edge bad pair, 327 with NoFix), `wstat.py`, `walk.py`, `cycall.py` (5861 stored models with
  a(⊥)=⊥ ∧ ZT: 0 cycles, longest walk 2), `edgestat.py`, `linerow.py`, `path2.py`.

### Exact runs (5 of 5 used; every column's SAT meaning is printed in its log)
| # | corpus | room reached | log |
|---|---|---|---|
| 1 | planted 6 5 3 30 3 | \|L\| 16–25, H 6, k 3 | `runs/run1_h6.txt` |
| 2 | poly 7 4 2 10 4 | \|L\| 18–33, H 7, largest rank level 5–9, planted 4-gon | `runs/run2_poly7.txt` |
| 3 | poly 10 3 5 10 4 maxn 34 | 7 lattices, \|L\| 19–34, H 10, rank level 4–9, 4-gon | `runs/run3_poly10.txt` |
| 4 | planted 8 4 7 10 4 maxn 33 | 9 lattices, \|L\| 18–33, H 8, k 4 | `runs/run4_k4.txt` |
| 5 | planted 8 7 11 8 3 maxn 40 | width 8–10, H 8; **timed out at 590 s after 4 of 5 lattices; dumps lost** | `runs/run5_width.txt` |

### Report lines (candidate | corpus | quantifier, SAT meaning | hypothesis models | candidate failures | mutant failures → verdict)
- SSL0 (SelfStarLand, hint failure replaced by "a node exists") | runs 1–5 exact | ∃F, SAT = fails |
  V0-type models present | **0/30, 0/10, 0/7, 0/9, 0/4** | mutant SSL0m (NoFix dropped = §321's refuted relative)
  22/30, 10/10, 7/7, 7/9, 4/4 → **holds with power**. Now implied by Lean modulo WalkAcyclic.
- SSL (control, §321 statement) | run 1, run 2 | SAT = fails | 0/30, 0/10 | SSLm 16/30 (reproduces §321), 8/10 →
  holds with power (encoding calibrated).
- SW (SelfWit fails, noKedge) | runs 1–5 | 0/30, 0/10, 0/7, 0/9, 0/4 | SWm (noKedge dropped) 20/30, 8/10, 6/7, 7/9,
  4/4 → **holds with power; now `selfWit` [Lean]** (tester agrees with proof). SWf (§321 world) 0/30.
- SZ0 (SelfZExist fails: NoFix + noKedge, hint free) | runs 1, 2 | 0/30, 0/10 | SZ0m (no NoFix) 24/30, 10/10 → holds
  with power; **now `selfZExist` [Lean]**. SZ (with hint failure) 0/30 with SZm 0/30 → **silent** (superseded).
- WC0 / WC / WCn (walk cycle; base / §321 / NoFix+noKedge world) | runs 1, 2, 3 (WC0 only on 3) | SAT = a cycle exists
  | 0 everywhere | room calibrator P3 0 everywhere → **silent** (no room for the ≥ 4-cycle anatomy).
- Walk2 = ¬P3 (no 3-edge walk, base world) | runs 1–5 | SAT = a 3-edge walk exists | 0/30, 0/10, 0/7, 0/9, 0/4 |
  mutant P2 ("no 2-edge walk"; refuted relative): run 3 2/7, run 4 3/9, run 5 1/4 (not run on 1, 2) → **holds with
  power on runs 3–5, silent on runs 1–2; `provisional`**. P4 0 on runs 1–3. P3f (§321 world) 0/30, 0/10.

### Pushes owed
- Walk2 and WC0: H 12 (poly 12), poly r = 5, k 5 (planted 8 4 9 8 5), width 5/5 lattices (rerun with fewer columns or a
  longer cap), H 8 k 3 (planted 8 5 5 15 3 maxn 32), and N ≥ 4.
- SSL0: k 5, H 8 k 3, and width lattice #4 (run 5 did not reach it).
- A worker's independent second encoding of P3/CY (down-set, e.g. on `ks_probe.py`) is owed before any rung counts.

## Counterexample bank (new; `cex/`, JSON {sets, F, statement, coords, info})
- `b29_p2_n27.json`: refutes "no 2-edge walk" (base world); |L| 27, H 8, width 7, k 4; walk 5 ⇒ 6 ⇒ 1.
- `b29_swm_n17.json`: refutes SelfWit without no-K-edge-bad-pair; |L| 17, H 6, width 4, k 3.
- `b29_ssl0m_n16.json`: refutes SSL0 without NoFix (μ-fixed atom 3); |L| 16, H 6, width 4, k 3.

## Already failed (do not repeat)
- Extremal self-colour choices for the star: largest S(m), most or fewest colours (49 sample misses, §321).
- Landing-index measures on the walk (above).
- Every located D_p family listed in the frontier (§308–§319).
- L2 (bad-pair-free sink, §320).
- Abstract SelfExist on landing sets (§320).
- KClose type restrictions K123, KX (§319).
- "NoFix breaks walk cycles": the role is local (item 2), so there is nothing for it to break.

## Hard constraints
- Sharpness boundary: SelfStarLand fails without NoFix (SSLm 16/30) and SelfWit fails without no-K-edge-bad-pair (SWm
  20/30).
- WalkAcyclic must hold without both, if the lead is right. Its proof may use ZT, closedness, ColourGain and rows, but
  not NoFix.
- Design rule (§318): hint uses NoFix beyond ColourGain. It is consistent with the above: the NoFix beyond ColourGain is
  `witness_exit_fixed`.
- No time estimates; solver output and samples are not proof.

## Formalization order
1. Install `SelfWalk.lean` (audit the faithfulness: Col = colours, k = landing index, Sm m = S(m), hNF = NoFix in the
   colour form; `hexCol` from `phi_low_colour`).
2. Glue lemma: a finite acyclic relation is well-founded (Mathlib `Finite.wellFounded_of_trans_of_irrefl` on the
   transitive closure, or a direct argument).
3. State KEdge′ in the repo's terms and derive it from `selfZExist` + `selfStarLand_of_wf` + glue.
4. WalkMeasure / Walk2. No sorry, no new axioms.

## Expected report
One verdict per programme in the §6 taxonomy:
- lead: WalkAcyclic (`provisional` via Walk2 / `refuted` / `proves`);
- B: Walk2;
- C: LocalNoFix;
- ladder items `selfWit`, `selfZExist`, `selfStarLand_of_wf`, `exitPierce`, `walk_no_three` (`normal form` /
  `conditional lemma` once installed).

## Frontier corrections
1. **"The walk can cycle; NoFix must break cycles" (§2 ladder, §321 open step): unsupported and misdirected.**
   - Cycles of length 2 and 3 are impossible (Lean `walk_no_three`, `join_of_two_atoms`).
   - No exact search has produced a walk of 3 edges (P3 0 on 5 corpora, including a planted 4-gon at H 10).
   - NoFix acts only locally: a case-A step leaves Z only at a μ-fixed atom (`witness_exit_fixed`).
2. **Case (A) as written omits that λ(τ) may lie outside Z**; then τ is μ-fixed (Lean). **Case (B) is not a branch:**
   a self-colour witness always exists (`selfWit`).
3. **SelfStarLand's hypothesis "hint fails" is inert** (SSL0, five corpora, mutant 22/30 … 4/4). The node it needs comes
   from `selfZExist`. Ladder line 60–63 should read: KEdge ⟸ `selfExist` ∧ SelfStarLand′ ⟸ WalkAcyclic [Lean
   conditional `selfStarLand_of_wf` + `selfZExist`].
4. The frontier says NoFix in `uhb_probe.py` is about "atoms q of Z". It is equivalent to the colour form φ(λ(c)) ≠ c
   used here, since a μ-fixed atom is a φ-value. Worth stating, because the Lean NoFix hypothesis takes the colour form.
5. The §321 mutant table, also stated in frontier §2 line 62, is reproduced exactly at H 6 (16/30) by an independent
   patch: encoding confirmed.
6. Room vector (§6) lacks two dimensions:
   - "polygon of Z-lines" (number of height-2 elements of Z in a closed chain). Planted corpora at k 3–5 and the width
     corpus never host a 3-edge walk, so the dimension needs the `poly` corpus or larger.
   - walk length, which reached 2.
7. `cycall.py` over 5861 stored models: walk length ≤ 2, 0 cycles (samples). The stored corpus cannot refute anything
   about walk termination. Record it in the vacuity map as "no room".
