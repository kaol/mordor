# Mordor — Bialgebraic & Dialgebraic Axioms Framework

An autonomous mathematics research program studying the **Commutation Lemma (CL)** for monotone bifunctions on complete lattices: when do the least and greatest fixed-point operators of a monotone bifunction F(x, y) commute — i.e., when does `lfp_x gfp_y F = gfp_y lfp_x F`?

Mordor is a formal system organized as three layers — **bialgebraic axioms** (algebra + coalgebra on one carrier), **dialgebraic axioms** (algebra and coalgebra fused), and a calculus of **bounds and interaction rules** governing how μ- and ν-axioms mix without collapse. The program combines this formal apparatus with exhaustive machine experiments: every claim in the research log is either proved, or enumerated and refuted to the last instance.

## Current status (v3.8 · The Proved Layer, Read Back to the Source)

**Proven:**
- **The Cut Lemma for every finitely generated cut under DCC** (round 26, §34.3z¹⁰⁵, Lean, standard axioms only): in a bounded lattice with DCC, every cut D = ↓g₁ ∪ … ∪ ↓g_k with ⊤ ∉ D has a witness, for every monotone F and every k (`AsyncGrid.cut_fingen_dcc`). This settles FG∞ for lattices, including the three-generator crossing case left open since §34.3z¹⁸. `cut_two` is the case k = 2.
  - **Idea.** The generator orbits uᵢ(t) = (F gᵢ)ᵗ ⊤ enter D by DCC. Their mixed-time meets W(t) = ⋀ᵢ uᵢ(tᵢ) form a finite grid, and the asynchronous meet step F(m_T, W(t)) ≤ ⋀_{i∈T} uᵢ(tᵢ + 1) holds on it. The grid becomes a finite lattice carrying a witness-free monotone map, which contradicts the finite Cut Lemma (`FinGen.cut_finite`, Sperner parity).
  - **Dual and chain-finite form** (§34.3z¹⁰⁶, `InfCapture`). The order dual handles a finitely generated complement under ACC (`cut_cofingen_acc`). So on every chain-finite lattice, Cut holds whenever D or its complement is finitely generated (`cut_chainfinite_of_finite_side`).
  - **Weaker hypothesis.** The proof needs only *one-sided grid capture*: finitely many rows in D below which every D-valued grid column lies (`cut_of_grid_capture`).
- **Finite Commutation Lemma** — CL holds on every finite chain (§20.5, round 12). Round 22 gives a short proof of a stronger statement: on a finite chain, one-sided **semi-commutation** b∘a ⊑ a∘b already forces μν = νμ (§30.3).
- **Sharpness** — a complete chain satisfies CL iff it is finite (§22.5); the Ladder Construction is also verified symbolically in z3 (§30.5).
- **Theorem A** — every complete lattice containing an infinite chain fails CL; failures can be genuinely two-dimensional (2^ω, §23).
- **L × Mₙ for end-finite L** (§34.3x–y, Lean): CL holds on L × K for every complete lattice L with finite proper principal ideals and filters and every finite K whose middle is an antichain (K = Mₙ, including C₃), e.g. Ω × C₃ and Ω × M₃. These lattices have both infinite principal ideals and infinite principal filters (`Strip.semi_of_prod_three`, `Strips.semi_of_prod_antichain`).
- **Chain-finite with finite principal ideals (or filters)** (round 26, §34.3t, Lean): on every chain-finite complete lattice whose proper principal ideals are all finite, or whose proper principal filters are all finite, the Cut Lemma, semi-CL and CL hold (`IdealFinite.semi_of_chainFinite_ideal` / `_filter`). The proof resets rows to joins of finitely many anchor rows and inducts on the regions that pin the remaining rows, in the Dershowitz–Manna order. Both classes are of unbounded height and width, e.g. Ω (chains of every length side by side), S∞′ and its rank-2 extension.
- **Edge-height ≤ 5** (round 26, §34.3f–h, Lean): the Cut Lemma holds in every bounded poset with no chain of seven elements, so semi-CL and CL hold on every such complete lattice, infinite ones included (D_ω, M_ω × C₂, **E_ω**). The height-3 case is a hand proof. Heights 4 and 5 are drat-trim-verified ground refutations, replayed in Lean by `bv_decide`. Per F, the same holds on any complete lattice whose subalgebra ⟨⊥, ⊤⟩_F has edge-height ≤ 5 (`semi_local5`).
- **CL fails under M0 too** (§34.3i, Lean): F(x, y) = min(x + 1, y ∸ 1) on ω + 1 preserves ω-sups and ω-infs, commutes, and has m ≠ n.
- **Semi-CL is local** (§34.3j, Lean): if semi-CL holds on [m, n], then m = n iff semi-commutation holds on [m, n]; unconditional at edge-height ≤ 5.
- **No-Room** — CL holds on lattices whose middle elements are all atom-and-coatom (edge-height ≤ 2, including infinite M_κ; §16.2, re-proved for all such lattices in §30.5). *Erratum:* earlier status lines said "height ≤ 3"; the argument does not reach edge-height 3 (§30.2(ii)).
- **Dialgebraic layer, thin model** (round 24): D1 holds when G is a right adjoint (μ^{F,G} = μ(G*∘F)), and dually D2. For meet-preserving G, δ₀ is iso ⟺ F(A₀) ∈ Im G. So the Lambek failure zone is the unit of G* ⊣ G, which overturns the §13.3 negative. D5 through an anti-automorphism is the Duality Theorem §22.1 (§32.2–§32.4).
- **The Cut Lemma is self-dual per F** (round 25): the down-set step Φ and the up-set step Ψ satisfy Φ ⊣ c∘Ψ∘c, so R_k ∩ U_j = ∅ ⟺ R_{k+j} ≠ L for any monotone a, b. The down-set and up-set forms of the lemma coincide for each F (§33.3).
- **Finite lattices, decided by SAT** (§30.1; DRAT-certified where marked): E₂ (Theorem B), E₃ (Theorem C), **E₄, E₅, B₄**, C₄×C₄, M₃×M₃, and **every lattice with ≤ 4 join-irreducibles** satisfy CL.

- **Machine-checked in Lean 4 + Mathlib** (round 26, `lean/`): stability, I1, fusion, I2; the Finite Commutation and Semi-Commutation Lemmas on finite chains; principal cuts; No-Room (CL at edge-height ≤ 2, M_κ for every κ); **Sharpness** (complete chains: CL ⟺ finite) and **Theorem A** (an infinite chain ⟹ CL fails), the infinite side included; Cut ⟺ R(F) = L, and on finite lattices "the gap is joins"; the Duality Theorem; the dialgebra theorems of round 24; orbit tightness; the self-duality of round 25; the axioms of the foundations themselves, derived in the thin model and, where Mathlib allows, in any category (`lean/Mordor/Axioms/`, foundations §11). Doing so found a wrong step in the log's L2 proof and a gap in its L1 proof (§34.1). Cut ⟹ semi-CL now holds per F on L itself, with no interval reduction (§34.2).

**Reductions (round 22):**
- **Cut Lemma ⟹ CL.** If every monotone F and every proper down-set D admit x ∈ D, y ∉ D with F(x, y) ≤ x or F(x, y) ≥ y, then semi-commutation (hence CL) holds; proved for principal cuts, machine-checked on 55,320 instances (§30.4). **New (§34.3m–n):** proved for every finitely generated cut of every bounded lattice, hence on **every finite lattice**, so semi-CL and CL hold on every finite lattice. **Machine-checked in Lean** (`FinGenAll.cl_finite`, standard axioms only) via a product Sperner lemma (`Sperner.odd_goods`: for Sperner labellings of the cells, the number of good maximal chains is odd).
- **Escape Lemma** and **Herbrand reduction** for lattices of bounded height (§30.5).
- **The gap is joins** (round 23): the Cut Lemma is equivalent to join-closure of the least down-set containing ⊥ closed under a and b⁻¹ (§31.1). No counterexample on any lattice with ≤ 8 elements, Π₄, B₅, C₃³; no translation-invariant sideways escape on D_ω or E_ω (§31.4–§31.6).
- **The Cut Lemma as a dialgebra L → 𝒪(L)** (round 24): transposed along sup ⊣ ↓, it is the principal-cut proposition μκ = ⊤. The comparison square is lax. Along the orbit it is tight for every F exactly on lattices where L ∖ {⊤} is a tree. That direction is proved; the converse holds on all 73 lattices of size 5–7, and the delay grows off trees (§32.6).
- **GPU census** (round 25, Radeon W6600; second batch §33.7): 2,123,185,877,470 bifunctions enumerated exactly on 17 lattices of ≤ 6 elements, plus 2.6·10⁸ heat-bath samples up to B5 and 7.3·10⁷ multicanonical ones. Zero tripwires and zero CL / semi-CL / Cut violators. Orbit lag is positive on exactly the 6 non-top-closed 6-element lattices, with exact rates for all six (the converse of orbit tightness, verified on every lattice with ≤ 6 elements). The heat-bath sampler matches the exact censuses to 0.3 % relative; on larger lattices the hard core is below 10⁻¹² under the uniform law, so it calibrates rather than searches (§33).

**Standing conjecture:** every chain-finite complete lattice satisfies CL. Formally (`lean/Mordor/Frontier.lean`), it follows from one statement: for every monotone F on a chain-finite complete lattice, R(F) is join-closed (§34.4a). Edge-height ≤ 5 is settled, in Lean (§34.3f–h), and so are all finite lattices (§34.3n, `cl_finite`). Per F, on any complete lattice, a finite (⊓, ⊔, F)-closure of {⊥, ⊤} already forces Cut and semi-CL (§34.3o). **New (§34.3z³⁸, Lean):** a finite *F*-closure suffices, with no ⊓/⊔-closure (`cutCells_of_finite_Fclosure`, via the poset theorem `RelativeCut.cut_cross`). In a counterexample the R(F)-relative cross-closure of {⊥, ⊤} is infinite (`crossClosure_infinite`), so the conjecture follows from Cut on countable chain-finite bounded posets. The ideal orbit always reaches ⊤ (`rk_eventually_top`), so Cut for F holds iff R(F) is closed under κ⁺r = r ⊔ a r ⊔ ⋁{y | b y ≤ r} (`cutMaps_iff_kstep`). R(F) = ⋃ₖ Rₖ, and ⋁R(F) is a finite join from one stage (`stable_support`). **(§34.3z³⁹)** An order automorphism commuting with F that has finitely many fixed points forces Cut for F (`cutCells_of_equivariant`). So translation-periodic counterexamples are impossible, and minimal counterexamples are rigid and term-generated. **(§34.3z⁴¹)** Sequential insertion reduces κ⁺-closure to Base + Insert (`kstep_of_base_insert`), but these are per-F equivalent to Cut (`cutMaps_iff_base_insert`). **(§34.3z⁴²)** Normal form (`cutMaps_of_bottom`): every counterexample can be normalized so that R(F) = {y | F(⊥, y) = ⊥}, a ≡ ⊥ on R and R = R₁. So the universal R-based statements, even the bottom critical pair, are equivalent to the conjecture, and delays are not invariants. **(§34.3z⁴³, Lean)** Chain-dependent CLL is *false* with DCC alone, already at k = 1 (`InfiniteCLL.not_cll_dcc`: a gap order with upward escape). FG∞ needs only max-only labellings. Max-only CLL holds for k = 1, 2 on every DCC poset (`cll_max_one`, `cll_max_two`), which gives two-generated cuts of bounded DCC posets (`cut_two_poset`). The smallest open case is max-only CLL for k = 3. Finite neighbourhoods {z : z ⊓ c ≠ ⊥, z ⊔ c ≠ ⊤} force CL with no chain condition (horizontal sums of finite lattices, e.g. chains of every length side by side), and a box-localization calculus extends this on chain-finite lattices (§34.3p, `Localize.lean`). Pinning and a reset lemma settle finitely many hubs (§34.3r–s). Iterating the reset proves Cut, hence CL, on every chain-finite lattice with finite proper principal ideals or with finite proper principal filters (§34.3t, `IdealFinite.lean`). A box criterion combines all of this with localization. The open frontier is chain-finite lattices with both infinite proper principal ideals and infinite proper principal filters that no box criterion closes. A corner lemma and a down-closed zone rule prove CL on L × K for every complete end-finite L (finite proper principal ideals and filters, e.g. Ω) and every finite lattice K (§34.3z″, `Layers.lean`), e.g. Ω × C₄; this subsumes the strip arguments of §34.3w–y. The proof needs only finitely many second coordinates among the values (`cut_prod_layers`). A case analysis on the corner F(⊥, ⊤), with collapse lemmas that bound one corner family through the anchor (⊥, ⊤) or (⊤, ⊥), proves CL on L₁ × L₂ for any two end-finite L₁, L₂, e.g. **Ω × Ω** (§34.3z‴, `Plane.lean`). Open: Ω × Ω × Ω, which funnels into the plane theorem relative to finitely many layers (Ω × Ω × C₂ first, §34.3z⁗; SAT experiments locate the missing information at generation depth 2 and state it as the finitary conjecture DC2, §34.3z⁶; DC2 is verified exhaustively by a lazy block solver on M_ω² (§34.3z⁷) and on M_ω² × C₂ (§34.3z⁸). Both have edge-height ≤ 5, so this independently confirms `cl_height5` by a height-free method, the one intended for Ω × Ω × C₂), and products with a factor that is not end-finite, and chain-finite lattices with infinite principal ideals and filters in general. (Finite posets were listed as open here until §34.3z³⁷ settled them; see below.) A skeleton theorem (§34.3z¹¹, `Skeleton.lean`) puts the rows of any counterexample on meets of the maximal elements of D and its columns on joins of the minimal elements of the complement. When both sets are finite the cut is closed (`cut_fingen`), so the open case is an infinite labelling. Conjecture FG∞ says finitely many maximal elements of D already suffice. It was first **proved in Lean for k ≤ 2** (`cut_principal_down`; `FGTwo.cut_two`, §34.3z¹⁴): every cut D = ↓p ∪ ↓q of a bounded lattice with DCC has a witness, with no condition on the complement. **It is now proved for every k** (`AsyncGrid.cut_fingen_dcc`, §34.3z¹⁰⁵; see the headline above). More generally (`FGTwo.cut_bouquet`, §34.3z¹⁶), every cut D = ⋃ᵢ ↓pᵢ whose generators, finitely or infinitely many, meet pairwise in one common element has a witness. So does every finite laminar family, one whose generators split recursively so that cross meets lie below the meet of the union (`Laminar.cut_laminar`, §34.3z¹⁷; for three generators: p₁ ⊓ p₃ = p₂ ⊓ p₃ ≤ p₁ ⊓ p₂). The crossing-meets case (three generators of which none meets both others in the common meet) was the open case for rounds §34.3z¹⁸–¹⁰⁴, and §34.3z¹⁰⁵ closes it. For finite families the problem reduces to indecomposable bags (`Crossing.cut_of_tree`, §34.3z¹⁸); every column has a generator row escaping D (`Crossing.column_lemma`); the meet-rows-only theory of a crossing triple is refuted by ground search at edge-height ≤ 6, and at edge-height 7 for strict crossing, all DRAT-verified (§34.3z¹⁹); by `Crossing.rows_to_meets` that theory loses nothing about rows, only the lattice structure among columns. A minimal common contracting column is the join of its row values (`Saturation.min_common_join`). Orbit-defined DCC is made first-order by bounding the orbits of smaller columns by those of a minimal state; the resulting tester (`experiments/fgcut/orbmin.py`, `orbfam.py`) recovers the sandwich and transport inductions with no height bound (§34.3z²¹). For the strict triple, the profile system of orbits from s and g₁(s) is a descent graph whose only unresolved node is the terminal row switch: g₁(x) ≤ p₂ only, h(x) with labels {1, 2} (§34.3z²², `MinSwitch.lean`). A minimal column contracted by the triple-meet row has the history-meet terminal property and a label fixed point K, Λ(y ⊓ g_K(y)) = K with |K| ≤ 2, whose row escapes sideways. That is the same obstruction (§34.3z²⁴, ²⁶, `HistoryFix.lean`). **New (§34.3z²⁹, §34.3z³³, Lean):** the Cut Lemma holds on every finite bounded poset in which the maximal elements of D have all meets (`CLL.cut_of_meets`), or dually the minimal elements of the complement have all joins. The proof is a mod-2 Hopf trace formula for cones (`ConeSperner.exists_full`), formalized with no topology, and needs no joins among columns. So the reduced theory has no finite model for any k, and in a counterexample the row-value closure of ⊤ is infinite. The only remaining obstruction to FG∞ is compactness. **New (§34.3z³⁶–³⁷, Lean):** the Cut Lemma holds on **every finite bounded poset** (`RelativeCut.cut_finite`, via the double-cone lemma `dcl`). The proof is a relative Lefschetz argument mod 2. Words over a face plus ⊤ or ⊥ subdivide the cone of chains of D ⊕ (C ∖ ⊤). Their label count is a chain map by a door lemma, and its trace is 1 by `ConeSperner.trace_chain`. A word labelled exactly by its face violates W1 or W2. **Later (§34.3z⁴³–⁵⁸):**
- *Max-only CLL at k = 3:* every descent-game and escape abstraction fails at non-contracting rows (§34.3z⁴⁵–⁵¹).
- *Edge-height 6:* the H = 6 ground refutation is still SAT at 797 and 1,180 terms (§34.3z⁵⁴).
- *Transport and new reductions in Lean* (`Transport.lean`):
  - duality transport, `cutCells_dual_iff`;
  - straddling finite subalgebras, `cut_of_straddle`;
  - the skeleton-grid witness, `grid_witness`;
  - maximal witness-free cuts, `exists_maximal_WFCut` (§34.3z⁵⁶–⁵⁷).
- *Outside frameworks:* `Axioms/Leibniz.lean` shows the unital Leibniz law collapses under cancellation (§34.3z⁵⁵).
- *The finite trace argument does not extend as it stands:* on the ladder ℕ ∪ {ω} the double-cone map is a locally finite chain map whose diagonal vanishes (§34.3z⁵⁸).

**Later (§34.3z⁵⁹–¹⁰⁶):**
- **The crossing case, locally (§34.3z⁶²–¹⁰⁴, Lean).** About forty rounds of local orbit analysis of three-generator cuts were all formalized in Lean. None closed the case on its own: each mechanism either reduced to the sandwich and equal-time synchronization, or stayed satisfiable in finite z3 profiles.
  - Feedback rays, transfer sets and sink cones.
  - Reciprocal orbits and aggregate fixed points.
  - Supports, cofactors, palettes and endpoint cycles.

  Two local results survive.
  - `two_outside_generator_responses` and `two_outside_anchor_responses`: at a column that every generator row contracts, at least two generator responses and at least two anchor responses lie outside D.
  - `no_equal_time_two`: three generator orbits from a common contracting column cannot all enter D at step 2.
- **The asynchronous meet grid (§34.3z¹⁰⁵).** Mixed-time meet columns supply the missing global step: the finite Cut Lemma on the grid lattice (headline above). The z3 label abstraction of the grid is UNSAT for every profile tested (k = 2, 3 with nᵢ ≤ 4; k = 4 with nᵢ ≤ 2), and each constraint family is necessary (`experiments/asyncgrid/`).
- **Infinite boundaries (§34.3z¹⁰⁶).**
  - Under a counterexample, every finite row family leaves a D-valued grid column uncaptured (`uncaptured_column_exists`). So finite-capture refinement terminates exactly when Cut holds for that F, and any termination measure must use F.
  - Finite Sperner good words exist at every stage (odd count) but need not be compatible under enlargement (`experiments/infcapture/`).

**Later (§34.3z¹⁰⁷–¹²³): the refinement and separator programs.**
- **Grid refinement does not terminate by local means (§34.3z¹⁰⁷–¹¹⁶, Lean).**
  - Pivot monotonicity, fresh-word transport and the first ideal-orbit stage are each refuted or equivalent to Cut
    (`first_stage_iff`).
  - Refinement by dominated rows is inert, and capturing rows have unconstrained orbits (`DominatedRows`).
  - Grid capture holds without a chain condition once entry times are given (`cut_of_grid_capture_upto`). Its ground
    instances do not help the edge-height-6 search: they are almost always satisfied by one orbit point.
- **Axis capture and bounded support (§34.3z¹¹⁷–¹¹⁸, Lean).** An axis-capture graph splits each finite row family into
  an axis escape or an interior mixed pivot with Alternative I (`axis_or_mixed`). At edge-height ≤ H a minimal mixed
  pivot has 2 ≤ |S| ≤ H − 1 and tᵢ + |S| ≤ H (`mixed_minimal_support`). Partial models nevertheless realize
  repeated new maxima, cross cells and boundary completion at constant height 3 (`experiments/sat/axis_*.py`,
  `cross_cells.py`).
- **Finite faithful images (§34.3z¹¹⁹, Lean).**
  - A witness-free structure has no finite faithful poset image (`faithful_image_impossible`). The lattice-congruence
    form is a corollary.
  - Half-filtration: a finite meet-closed family separating every cross pair forces a witness
    (`separating_family_witness`, and its dual).
  - On ω + 1 the coarsest D-saturated congruence has two classes and violates cut-separation, so finite index is not
    the obstruction.
- **Extremal separators (§34.3z¹²⁰–¹²³, Lean).**
  - Maximal separators exist under ACC and are ⊓-irreducible; aggregation has an exact criterion
    (`ExtremalSeparators`).
  - The refinement process is defined, with stopping conditions, persistence, the causal chain, and "a terminal run
    gives Cut" (`SeparatorStages`).
  - The closure-rank drop, the causal fork, and the contained branch at edge-height 6 via `cut_height5` are proved
    (`SeparatorRank`).
  - So are bounded meet and join supports, fresh tokens, fan collapse, and a generic potential-parent stage bound
    (`SeparatorAncestry`).
  - Search (`experiments/separation/`): f(H) = H − 1 is refuted for maximal separators by an exact height-4 instance,
    which needs 4 stages under every choice. Rank-only potentials, scalar or multiset, fail on that instance. The gap
    potential rank y − rank x survived the mutation tests of these rounds; exact search later refuted it for maximal
    separators (§34.3z¹³⁶, below).

**Later (§34.3z¹²⁴–¹⁴⁰): what the separator process can and cannot do, and the orbit-length conjecture.**
- **Proved in Lean.**
  - The crossing-interval order is well-founded (`IntervalRefinement`).
  - Interface traces, patching and pinning, and the infinite-antichain obstruction `atom_family_block`
    (`InterfaceTrace`).
  - Gap-parent and maximum-gap-drop runs force a witness within 2H + 1 stages (`GapPotential.cut_of_gap_parent`,
    `MaxGap.cut_of_max_gap_drop`).
  - The finite state graph, distance and optimal successors of the process (`ShortestRun`).
  - The response run transfers to finite lattices, so a uniform finite response bound would give Cut
    (`ResponseRun.cut_of_resp_bound`).
  - The gap implications hold for **any** sequence of finite meet-closed stages, and for runs with general
    (non-maximal) separators; a terminating general run gives a witness (`GeneralRun`, §34.3z¹³⁶).
- **Refuted by exact finite search** (SAT/CEGAR on fixed lattices, explicit families verified by simulation).
  - Every deterministic rule tested has run length growing with width at edge-height 3, where Cut is a theorem:
    - the response rule, 2k − 1 on near-pencils (§34.3z¹³²);
    - term-closure rules of depth ≤ 3, with or without meets, and the full closure (§34.3z¹³³);
    - lookahead rules (§34.3z¹³⁴);
    - SAT witnesses are *forced* runs, so no selection policy over closure-maximal separators helps.
  - **The maximal-separator conjectures fail at edge-height 3** (§34.3z¹³⁶): the existential minimum is k − 1 on
    near-pencils (k = 3..9). The line-cycle family and a minimal 6-element instance (M₃ with an extra bottom, three
    coatoms in a cycle) have no maximum-gap-descending maximal run. This refutes the finite forms of ∃-max-gap
    descent, ∃-gap-RP and shortest-run descent.
  - No local or bounded-lookahead progress lemma exists. A legal first move can cost a number of further stages that
    grows with width (§34.3z¹³⁸–¹³⁹).
- **Surviving, with exact evidence.** Restrict each bad pair's separator to the response F(x, y) or a maximal
  separator.
  - No instance without a descending run exists on any of the 162 closure systems on 4 points, nor on any decided
    5- or 6-point lattice.
  - The exact worst-case shortest run is **H − 1** on all 179 four-point closure systems and on the height-5
    lattices tested; chains attain H − 1.
  - Along some shortest run the lexicographic potential (−min rank x, max rank y) decreases in all 1,194,594 audited
    instances (§34.3z¹³⁷).

- **The R-orbit has length H (§34.3z¹⁴⁰).** Exact SAT on every finite lattice checked shows that the down-set orbit
  R₀ = ↓⊥, R_{k+1} = ↓(R_k ∪ a(R_k) ∪ b⁻¹(R_k)) reaches L after exactly H stages in the worst case, at edge-height
  H. The lattices checked are all 184 closure systems on 4 points and random lattices up to height 6 and |L| = 40.
  The orbit-height invariant behind this (OH: if ⊤ ∉ R_k, then R_k has an element of height ≥ k) also holds
  exactly. Lean (`OrbitHeight`) proves the chain *tight-stage upper principal cut ⇒ rising escape ⇒ OH ⇒ R_H = L ⇒
  Cut*, and its first cases (`escape`, `orbitHeight_one`). `InterfaceExtraction` shows that the line-cycle
  counterexamples to maximal descent force a lower witness via `atom_family_block`. The step then sharpens to the *tight-stage
  interval cell* (§34.3z¹⁴¹, exact on all lattices checked). It is proved in Lean whenever some top element is
  diagonal (m ≤ F(m, m): `upc_of_le_diag`, which covers 99.92 % of random tight stages), and at the first tight
  stage when a(⊥) ≠ ⊥. The non-diagonal residue, in which every top element entered through b, already occurs on
  the 4-element chain and is the open case. The brief's normalized form of this lemma (§34.3z¹⁴²) turns out to
  be the Cut Lemma itself: a lower cell at a maximal-height element of R(G) is a cell across R, and no such cell
  exists (`BottomMaxCell.R_no_cross_cell`). Proved there: **the Cut Lemma holds for F whenever R(F) has height ≤ 1**
  (`cutMaps_of_R_atomic`, a bouquet with centre ⊥); forced near-cells over atoms and below minimal non-members.

- **Rank-two cuts (§34.3z¹⁴²–¹⁵¹).**
  - **Cut holds whenever R(F) has height ≤ 1** (`BottomMaxCell.cutMaps_of_R_atomic`: an atomic cut is a bouquet
    with centre ⊥).
  - For height 2, Lean proves the incidence structure (blocks meet in ⊥ or one point) and isolated petals
    (`RankTwoIncidence`).
  - In a star of blocks it also proves that the bouquet induction fails only at a *relay* (`RelayDescent`). Every
    relay descends to a rigid terminal form F(⊥, u) = s, F(s, u) = F(b, u) = a ≤ u, u ⊓ F(a, u) = a, and the
    "private seed" alternative is impossible.
  - At edge-height 6, `cut_height5` on intervals gives escape cells below every proper non-member and above every
    nonzero member (`ClippedIntervalCut`).
  - Partial models show that the remaining contradictions need full intervals or the infinite cross-closure. Several
    proposed intermediate statements (normalized BottomMaxCell, "no escape", escape ladders) turned out equivalent
    to Cut itself.

- **Tight stages and height induction (§34.3z¹⁵²–¹⁶¹).**
  - Interval cells are located by the column orbit y ↦ m ⊔ F(m, y) (`ColumnOrbitCell`).
  - Old tops never carry cells, and upper witnesses transfer between tight stages (`TightTransfer`,
    `SingletonLowerTransfer`).
  - The orbit of an F-invariant interval runs inside the shifted global orbit (`IntervalOrbit`). Consequences:
    - given the orbit-height property at lower heights, every diagonal pre-fixed point c ≠ ⊤ enters by stage h(c);
    - feeder identity holds;
    - the orbit-height property, and Cut with it, at edge-height H reduces to *rigid* maps: a(⊥) = ⊥, b(⊤) = ⊤, and
      the diagonal fixes only ⊥ and ⊤ (`HeightInduction.top_mem_reduction`).
  - Feeder identity holds unconditionally at stages k ≤ 4 on every lattice of finite edge-height (`FeederStage`,
    §34.3z¹⁶²).
  - `cutMaps_of_riseAt`: the **Rise conjecture** (a rigid map has a good x < a(x)) at all heights ≤ H gives Cut at
    edge-height H. Rise is unproved; exact search found no counterexample on 271 lattices. Rise witnesses can need
    to enter as late as stage H − 1, so for rigid maps Rise is close to the orbit-height property itself.
- **Singleton lower transfer, the no-cell case (§34.3z¹⁶²–¹⁷¹, Lean, no certificates).**
  - **The configuration.** R_k and R_{k+1} are index-tight; m ∈ R_{k+1} ∖ R_k has height k + 1 and no interval cell;
    its feeder m′ = b(m) ∈ R_k has height k, with F(m′, m) ≤ m′. The column orbit gives y* = m ⊔ w with
    w = F(m, y*) ∥ m and w ⊓ m = m′ (`single_lower_meet`).
  - **Uniqueness is used globally.** SingletonLower asks that m be the only height-(k + 1) element of R_{k+1}. Under
    that hypothesis every localized side entry is equivalent to False (`SideEntry`, §34.3z¹⁶⁴). Without it, each
    localized form fails (|L| = 5, 7, 8). The remaining statement is therefore **SecondEntry**: in the
    uniqueness-free configuration some top z ≠ m lies in R_{k+1}.
  - **Proved reductions** (each implies the next):

    DescentWitness ⇒ UpCell ⇒ CanonicalTopParent ⇒ TopParent ⇒ SecondEntry.

    `singletonLower_of_upCell` packages this: UpCell in every no-cell configuration gives `SingletonLower`
    (§34.3z¹⁷²). UpCell says that some x ∈ R_k of height k has a cell at a column z > x with m ≰ z.

    - `DescentWitness` (`LateParent`, §34.3z¹⁶⁹): some top row x ∈ R_k and column v ≱ m such that the row x stays
      above x on its pre-fixed columns in (x, v].
    - `CanonicalTopParent` (§34.3z¹⁶⁸): some y ∈ R_k of height k has a(y) a second top, or some second top z has
      b(z) ∈ R_k and b(z) ≤ z. These are the two cell types of one row descent (`canonical_of_row_descent`).
    - `TopParent` (§34.3z¹⁶⁶): a second top with a fixed-edge parent of height k. It differs from SecondEntry only
      through late elements, and at k = 1 it *is* SecondEntry.
  - **Proved cases of SecondEntry or CanonicalTopParent.**
    - Some height-k element of R_k is diagonal post-fixed (`secondEntry_of_post_layer`, §34.3z¹⁶⁵). This covers
      k = 0 and needs no uniqueness, feeder identity or OHAt.
    - The feeder row stays above m′ on (m′, w] (`canonical_of_feeder_descent`); this holds in 35/46 rank-3
      configurations.
    - m′ < a(m′) (mechanism A), or a feeder drop with output r = F(m′, q) ≤ m′ (mechanism B).
  - **Structure of the residual case.**
    - A-parents of a top form an up-set of R_k (`a_parent_up`), and a maximum-height A-parent equals its A-normal
      form a^[i](q) with q terminal (`max_a_parent_normal`). Late B-parents are incomparable with their top
      (`late_b_parent_not_le`).
    - The raw feeder orbit from w ends exactly at a(m′) ≤ w (`rawOrbit_terminal`). In the residual case
      m′ ≰ a(m′), so the feeder descent must drop (`feeder_descent_leaves`, §34.3z¹⁷¹).
  - **Status.** UpCell, the weakest of these targets, has no counterexample: 80 rank-3 and 30 rank-4 closure
    systems (|L| up to 23), and 179 sweep lattices. It is unproved. DescentWitness has no counterexample either.

    Refuted on the way, each with a stored minimal model in `experiments/amalgamation/`:
    - every localized side entry;
    - StrongTopParent (every second top has an on-time parent), |L| = 13;
    - domination of late B-parents, |L| = 14;
    - a top below the drop output, |L| = 14;
    - the four drop-transfer selectors, |L| = 13–14;
    - configuration-free TopParent, |L| = 11.

    The missing step: after the forced drop, find another top row with an upward cell away from m. The witness rows
    are incomparable with m′, and no fixed order relation to r, a(m′) or w selects them. A proof must link
    incomparable tops through their entry routes into R_k.

    The witness can be taken *feeder-like*: b(x) ∈ R_{k−1} with b(x) < x, as for m′ (`feeder_b_lt`). This
    BComparableUpCell has no counterexample at rank 3 or 4. The common-source version b(x) = b(m′) is false at
    |L| = 11 (§34.3z¹⁷³). The witness can even be taken new at stage k, so its source is covered:
    b(x) ⋖ x (`strictBTop_has_cover_source`). Every drop of such a row casts an incomparable "shadow"
    F(b(x), u) above b(x) (`cross_shadow`). That shadow's entry history is not uniform (|L| = 14–24; §34.3z¹⁷⁴).
    When the shadow c is a new top, the source row either returns to its source, making c a same-source sibling
    of x (b(c) = b(x), `sibling_of_shadow`; 36/41 cases), or drops onto the previous layer (5/41). In the sibling
    case F(b(x), x ⊔ c) = c (`sibling_join`), and the sibling c carries the UpCell in 35/36 (§34.3z¹⁷⁵).
    More generally the source row is constant, F(b(x), ·) = c, on the whole drop interval (c, u]. So c has an
    UpCell unless F(c, z) is incomparable with z for every z ∈ (c, u] (`siblingShadow_upCell`; 31/36 pairs).
    In the remaining case the witness need not share the source: "some same-source sibling has an UpCell"
    (FamilyUpCell) is false at |L| = 13, where the feeder carries it (§34.3z¹⁷⁶–¹⁷⁸).
    The shadow chain down the B-sources always terminates in an exit (`dropChain_exit`, no orbit hypotheses). But
    neither its exit column nor "feeder or sibling" locates the witness (|L| = 19, §34.3z¹⁷⁹), so CoverUpCell has
    to be a whole-layer statement.
    A two-dimensional descent (row by B-source, column by the row map) always ends in a genuine cell
    (`cellState_cell`). Started from the feeder, it gives UpCell at depth 0 (`feeder_cell_dichotomy`; 209/267
    configurations). At depth 1 with a new column, that column is a same-source sibling of the feeder
    (`depthOne_lowerCell_sibling`) with an observed UpCell (33/33). That column is always a shadow, so
    `depthOne_shadow_upCell` proves the lift in the comparable case (32/33). At depth 2 the witness y has b(y) = z
    and is a z-shadow (24/24, comparable 22/24): the same mechanism one level up. Sibling-shadow configurations
    propagate upward (`climb_step`, `climb_next_config`). Inside the shadow interval the climb reaches stage k in
    only 6 of 19 depth-two cases, and the upper cone of larger shadow columns 14 of 19. The full off-target fibre
    of the source row reaches 19 of 19 (§34.3z¹⁸⁰–¹⁸³). The open content is now **TopFibre**: a stage-k
    sibling-shadow configuration with a comparable fibre column. It implies SingletonLower
    (`singletonLower_of_topFibre`) and has no counterexample (rank 2–4). The descent-seeded configuration graph never dead-ends on
    this corpus and always reaches a FibreTop configuration. That gives two precise targets, SeededStep and
    SeededTop (§34.3z¹⁸⁴). The graph is now defined in Lean (`SibConfig`, `SeedEdge`, `SeedReach`). The obvious
    separating invariant, anchoring below w, is refuted (§34.3z¹⁸⁵). SeededStep with B-edges only is false
    (|L| = 29: the root's only outcome is the upper cell a(z)). In the **top graph** (`TopEdge`: an outgoing sibling
    configuration or an A-edge), every node with an out-edge is already UpCell at its stage (`upCell_of_topEdge`), and
    `upCell_of_topGoal` reduces the seeded case to **TopGoal**: existential reachability of a stage-k UpCell top. It
    holds on 68/68 seeded roots below k, while universal continuation fails (|L| = 31) (§34.3z¹⁸⁶).
    TopGoal is the recursion `Good` (`good_iff_topGoal`). The local fork principle "a node with a child has a good
    child" is false for unreachable nodes (|L| = 17), but holds on all 116 forks reachable from feeder roots, and every
    A-child observed is good (56/56). The missing step is now: a B-child reachable from the feeder root is good
    (§34.3z¹⁸⁷). The rooted principle splits into AGood and BOnlyGoodChild (`nonemptyForkGoodChild_of_split`). Every A-child
    observed is a fixed point of a, so A-children continue by B-edges. All 17 all-bad forks in rooted models lie
    outside the root's upper cone (`topReach_ge`), which leaves **ConeForkGood** as the order-theoretic gap. The early
    column is genuine, since `htf` gives no lower-stage tightness, and in 2/2 cases it transfers to a Good B-source
    below z (§34.3z¹⁸⁸). An exact test refutes BOnlyGoodChild at the seeded root (|L| = 17, rank 3, minimized), and with it NonemptyForkGoodChild,
    ConeForkGood and TopGoal at non-early roots. Every counterexample needs a non-tight lower stage: none survives when all
    R_j are tight. The rescue is a **lift edge** c → s (h(s) ≤ h(c), c ⊔ s ∈ R_{h(s)}), which always witnesses
    non-tightness (`liftEdge_not_tight`). **LiftedTopGoal** (top edges plus lift edges) has no counterexample (exact, 65
    corpus lattices and the 6 counterexample lattices), implies UpCell (`upCell_of_liftedTopGoal`), and equals TopGoal under
    tightness (`topReach_of_liftReach_of_tight`) (§34.3z²²¹). A single lift at the root is not enough (early roots need two lifts inside R_1), but every lift lands on an
    atom of R_1. **AtomGood** (some atom of R_1 is Good; no descent) has no counterexample with ¬IC(m) as the only
    hypothesis on m (exact, ranks 3 and 4). It implies UpCell (`upCell_of_atomGood`) and equals it at k = 1
    (`atomGood_one_iff`), so its base case is IC↑ (§34.3z²²²). At k = 2, B-edges suffice. Canonical choices of the good atom (below w) and of the witness (below w) are
    refuted, but a comparable fibre column gives UpAt in its own row (`upAt_of_fibreCell`). So **TopFibreNew(1)**
    implies AtomGood(2) (`atomGood_two_of_topFibreNew`), and it has no counterexample (80 rank-3 lattices) (§34.3z²²³). Its minimal cores are global: up to 16 configurations, each top paired with its nopostlayer instance. Without
    nopostlayer it fails (|L| = 11), and the per-element form fails. The supported statement is the dichotomy
    "a diagonal post-fixed height-2 top or a fibre certificate", and it implies SecondEntry at k = 2
    (`secondEntry_two_of_dichotomy`) (§34.3z²²⁴). No canonical top decides it: the natural candidate c = F(b(c), w) fails exactly (|L| = 11, and |L| = 17 with
    atom sources), so both strategies now end at global existential statements (§34.3z²²⁵). At k = 1 the configuration network collapses to one monotone map G(y) = F(F(⊥, y), y) on
    {y ≱ m : F(⊥, y) an atom < y}. Among global extremal choices only the minimal level survives. **MinH2** asks for a
    height-2 column that is not a gap. It implies UpCell(1) with no tightness (`upCell_one_of_minH2`) (§34.3z²²⁶). It needs R_2 tightness
    (|L| = 11 without it; the claim in §34.3z²²⁶ that H₀ alone suffices is corrected in §34.3z²²⁸) but no R_1 tightness,
    feeder or nopostlayer. Its ¬IC(m) hypothesis is needed only along m's **column orbit**, the object of Strategy B:
    `MinH2Orbit` has no counterexample, and `secondEntry_one_of_minH2Orbit` (§34.3z²²⁸). Its cores reduce the orbit hypothesis to the limit: **MinH2W** needs only m ∈ R_2 \ R_1 of height 2,
    R_2 tight and w = F(m, y*) ∥ m, the gfp hypotheses of the IC↑ route (557 instances; `w_incomparable_of_orbitNoCell`,
    `secondEntry_one_of_minH2W`). Its witness lies inside ↓y* in some models and outside in others (§34.3z²²⁹). The statement generalizes to every stage. **MinLevelW**: with R_{k+1} tight, m ∈ R_{k+1} \ R_k of height k + 1
    and w ∥ m, some height-(k + 1) column y ≱ m covers c = F(p, y) ∈ R_k, p ≤ c, with F(c, y) comparable with y. It has no
    counterexample at k = 1, 2, 3 (557 / 204 / 88 instances). In Lean it gives **SingletonLower**
    (`upCell_of_minLevel`, `minUpCell_of_minLevelW`, `singletonLower_of_minLevelW`) (§34.3z²³⁰). Under R_{k+1} tightness the height condition is automatic, giving the height-free **RegionCellK**: some column
    g ≱ m is a cell of the row c = F(p, g) ∈ R_k (`minLevel_of_regionCellK`). Larger ground sets keep MinLevelW
    (k = 1: 640, k = 2: 248, k = 3: 116 instances) (§34.3z²³¹). At k = 1, with R_1 tight as well, the ⊥-descent from w passes through a unique atom c*. **DescPre** says that
    c* has a pre-fixed column v ≱ m in its own fibre (F(⊥, v) = c*, F(c*, v) ≤ v), and it has no counterexample (480).
    It gives UpCell(1) (`regionCell_of_fibre_pre`, `upCell_one_of_preFibre`), and it is proved when F(⊥, w) is an atom
    below m (`regionCell_of_x_le_m`) (§34.3z²³²). No canonical column works, but the cores show that the column can be taken to be a height-2 cover of c*:
    **DescPre2** has no counterexample (480), so at k = 1 not all covers of the descent atom inside its fibre can be gaps
    (§34.3z²³³). The join argument is proved for every k: a nonempty response-covered family of height-(k + 1) elements over a row
    c ∈ R_k collapses to {a(c)} (`fixed_of_responseCover`). DescPre2 needs exactly b-route tightness plus h(a(c*)) ≤ 2,
    and each alone fails. Response coverage itself is not forced by the gaps, because responses leave the fibre
    (§34.3z²³⁶). Without m the statement still holds: the atom of the ⊥-descent from ⊤ has a pre-fixed fibre cover whenever
    R_1 and R_2 are tight (**TopDescPre**, exact, 373 instances). The hypotheses on m only keep the witness off m
    (§34.3z²³⁹). TopDescPre is proved when a(⊥) is an atom (`preCover_of_a_bot_atom`); the open case is a(⊥) = ⊥ (§34.3z²⁴⁰). That case reduces to two exact statements about the row-c descent from ⊤: (A) c < a(c) ⟹ F(⊥, a(c)) = c, and
    (C) a(c) ≯ c ⟹ the descent hits c or the row c is pre-fixed below p (§34.3z²⁴¹). (A) is proved (`botDesc_a_fibre`) by the **descent lemma** (`le_of_botDesc`): if c lies on the ⊥-descent from ⊤
    and y ≤ F(⊥, c ∨ y), then y ≤ c. So TopDescPre holds whenever c < a(c); (C) remains (§34.3z²⁴³). (C) sharpens to (C′): if c ≰ a(c), the row-c descent from ⊤ meets c. It has no counterexample, and it follows from a
    nearly tightness-free drop lemma, F(⊥, z) = ⊥ at the row-c descent's drop columns (§34.3z²⁴⁴). The drop lemma is proved (`drop_bot`: with R_1 tight, c ≰ y and F(⊥, c ∨ y) ≤ y give y = ⊥), and with it (C′) (`rowDesc_meets`) and **TopDescPre** (`topDescPre`). With w ∥ m the witness can be kept off m (`topDescPre_offM`), so **MinLevelW holds at k = 1** (`minLevel_one_of_w_incomparable`, with R_1 tight) (§34.3z²⁴⁵). Every lemma lifts from row ⊥ to the row of a height-k element p, provided the descent stays above p. A tower of descent chains then gives **MinLevel and UpCell at every level, provided every stage up to the level of m is tight** (`minLevel_of_w_incomparable`, `minUpCell_full`). MinLevelW itself assumes only R_k and R_{k+1} tight, and R_1 non-tight is consistent with its hypotheses, so lower-stage tightness is the remaining gap (§34.3z²⁴⁶). That gap reduces to an m-free statement. Call p good if p ≤ a(p) or its row-p descent from ⊤ meets p. A good p ∈ R_j of height j gives a descent chain using R_{j+1} tightness alone (`descChain_of_good`), and **GoodBase ⟹ SingletonLower** is proved (`singletonLower_of_goodBase`). GoodBase (some good p at each level when R_{j+1} is tight) has no counterexample in the tested range (j = 1, 2), even when R_1 is non-tight and even with A-interval bases excluded (§34.3z²⁴⁷). At j = 1 the only open case is a(⊥) = ⊥ with R_1 non-tight. There, every local rule around the last ⊥-descent element d is refuted, and the R_2-tightness cores reach size 7, so GoodBase is a global fact (§34.3z²⁴⁸). The SingletonLower configuration does not force R_1 tight (exact, k = 2), and MinLevel certificate tops are always new at their stage (`minLevel_top_new`), so the non-tight elements of R_1 cannot replace the base. GoodBase(1) survives four more corpora (§34.3z²⁴⁹). Ahead-of-schedule elements of R_j (height > j) are never good when R_{j+1} is tight (`not_good_of_ahead`). With the drop lemma below a high top (`drop_below_top`), the case h(d) = 2 of GoodBase(1) reduces to D1: every atom q < d below F(⊥, z) is good, for z a drop column of d's row descent. D1 has no counterexample (§34.3z²⁵⁰). D1 reduces to a no-drop condition A3 (`good_of_noDrop`): every element x > q of q's row descent has q ≤ F(⊥, x). A3 has no counterexample, and several stronger shapes are refuted (§34.3z²⁵¹). More locally, SingletonLower ⇐ **FeedChain** (`singletonLower_of_feedChain`): in the singleton configuration, the lower feeder m′ is itself the top of a level-(k − 1) descent chain. FeedChain has no counterexample at k = 2 (171 configurations, including R_1-non-tight ones) or k = 3 (15) (§34.3z²⁵²). At level 1 the A-route case of FeedChain is proved (`descChain_one_of_pureA`: if b(m′) ∉ R_1, then q = F(⊥, m′) is an atom with a(q) = m′). In the B-route case, q = b(m′) satisfies F(q, m) = m′ and F(q, m′) = q (`feeder_B_facts`), and what remains is that m′ lies on the row-q descent. That claim has no counterexample and uses only the uniqueness of m (§34.3z²⁵³). Goodness propagates: a good top of a tight stage has an interval cell, and passes goodness to the next tight stage (`topGood_succ`). So **Cut at edge-height ≤ H follows from RestartGood** (`cutMaps_of_restartGood`): a good top at every tight stage that follows a non-tight one. This absorbs SingletonLower and the multi-top transfer, and GoodBase gives TightIC at every non-final stage (`tightIC_succ_of_goodBase`). RestartGood has no counterexample, restart worlds included; the height-keyed ascent claim HS is refuted at k = 4 (§34.3z²⁵⁶). A DL base is itself good (`base_good_of_DL`), so the restart rung is GoodBase one level down, and at the smallest restart exactly GoodBase(1)'s open case. The drop lemma needs only covering and stage-maximality, not heights or tightness (`good_of_coverDL`). Goodness certified by a later tight stage (BackGood) has no counterexample at (j, m) = (1, 2) on five corpora with power; adjoining a bottom shifts every stage by one, so failures lift upward (§34.3z²⁵⁷). At level 1 everything reduces to GoodAtom1, a good atom of the zero fibre when R_1 is not tight (`backGood1_one_of_goodAtom1`). Exactly one DL atom of the zero fibre is good, in every model tested, and a bad one is overshadowed by a partner that is good or deeper on the ⊥-descent (§34.3z²⁵⁸). A DL atom that is maximal in the zero fibre lies on the ⊥-descent (`botDesc_of_dl_max`), so with R_1 tight the zero fibre has exactly one DL atom (`dl_atom_unique_of_tight`), and in general every other DL atom is overshadowed (§34.3z²⁵⁹). GoodAtom1 splits by the height of d: if h(d) = 2 some atom below d is good (no counterexample; GoodBase(1)'s D1/A3 case), and if d is a bad atom it is overshadowed in R_1 (`overshadowed_of_bad_botEnd`) and a partner atom q with d ⊔ q in the zero fibre is good (no counterexample) (§34.3z²⁶⁰). Both cases are covered by one statement, LandGood: some good atom lies below the landing λ(d) of row d (the first element of height ≤ 2 on its descent). It has no counterexample, with power; the stronger form below F(d, λ(d)) is refuted (§34.3z²⁶¹). In the bad-atom case the witness is a partner q below λ(d) with d ⊔ q in the zero fibre (PartLand, no counterexample); pinning it below F(⊥, u) or F(d, λ(d)) fails (§34.3z²⁶²). A dominating row certifies from above: an atom below a zero-fibre row x is good once one cell holds at a height-2 element of x's descent (`good_of_dominating_desc`), so GoodAtom1 follows from Cert1 (`goodAtom1_of_cert1`). BotUp, the cell read on row ⊥ at the landing of a row x ≥ d, holds with power on every branch (§34.3z²⁶³). In case (a), the D1 atom stays below F(⊥, y) along row d's descent from its drop column to λ(d) (BotTrack, holds with power), but no local one-step lemma gives this (§34.3z²⁶⁴). With the context y ≤ t = F(d, z) the step does hold (StepT, no counterexample), and `botTrack_of_step` carries it along the descent, so case (a) reduces to two one-step statements below t (§34.3z²⁶⁵). The high steps follow from a one-cell inequality of row ⊥, PreDrop (`cov_of_preDrop`, no counterexample); the landing step onto λ(d) remains (§34.3z²⁶⁶). The PreDrop and Cov evidence comes from the closure corpus alone, since sweep 4 14 has no model of their hypothesis. In Lean, PreDrop, Cov and the landing step all reduce to one cell, BaseD: F(⊥, t) ≤ d (`cov_of_baseD`, `preDrop_of_baseD`), plus λ(d) ∉ Z for the landing (LamNZ: holds with power in case (a), fails in case (b)). BaseD follows from RowDrop, F(⊥, (F d)^(N−1)(⊤)) ≤ d (`baseD_of_rowDrop`). RowDrop holds with power on five closure corpora (branch N = 2) and fails without R_2 tightness. There, s = F(⊥, (F d)(⊤)) enters R_2 either through b(s) ≤ d or below a(d) (§34.3z²⁶⁷). **At height 6 this route fails** (§34.3z²⁶⁸). The corpora since §34.3z²⁵⁸ had height ≤ 5. On base-6 closure corpora RowDrop fails (|L| = 20), and so do BaseD, LamNZ and BotUp(a) (|L| = 21), all re-checked from the definitions. GoodAtom1, LandGood, PartLand (case b) and Cert1 (the hypothesis of `goodAtom1_of_cert1`) hold with power at height 6, and so does CertAtom: some atom q ∈ Z has a height-2 element z on its own row's descent with q ≤ F(⊥, z). GoodAtom1 is equivalent to one cell of an atom's own row (`goodAtom1_iff_ownCell1`), so Cert1 is GoodAtom1 with the cell read on row ⊥. A paired round, a frontier-only brief against a metatheory brief built blind from Go doctrine × sheaves, gave two new sufficient conditions that hold with power at height 6, each confirmed in two encodings (§34.3z²⁶⁹). BotOrbit says the landing map's orbit from ⊥ reaches a fixed point; AdjCert says Cert1 holds on a Z-row sharing an atom with d. BotOrbit sharpens to Orbit3, the orbit is fixed within three steps (holds with power), which follows from three one-step statements about d's landing (Fix1, L2, L1(e)), each holding with power at height 6 (§34.3z²⁷⁰). A frontier-only brief reduced GoodAtom1 to Fix1 ∧ L2 ∧ QE (`goodAtom_of_inCert`) and proposed DomCoLand, now proved (`domCoLand`, via `trap_of_tb`). A Z-row below another lands where it does, so dominated exits are fixed points of the landing map (`exitFixed_of_dom`). Cert1 and CertAtom are equivalent, and Orbit3 ⟸ Fix1 ∧ L2 ∧ QE (§34.3z²⁷³–²⁷⁴). QE is global: it needs (T) at every row of Z, and its anchor-free form fails. The single anchored statement OrbitDom implies GoodAtom1 and holds with power at height 6: the ⊥-orbit exits within two steps, and some Z-row above the exit atom exits to it (§34.3z²⁷⁵). A three-arm brief (two frontier-only controls and a metatheory arm reusing the library) produced three located certificates, each holding with power at height 6: TopCell (a height-2 row of Z certifies its atom), BreakCert (in case (b), the breakpoint of a trap along the ⊥-descent certifies) and JoinCert. OrbitDom was confirmed in a second encoding. Three supporting lemmas are proved: UpLand (`upTrap_land`), BreakExists (`breakExists`) and TopZ (`goodAtom_of_greatestZ`). A blind judge found no echo of the seed in the metatheory arm's candidates (§34.3z²⁷⁶). A direct round split BreakCert into BreakExit (the breakpoint row exits) and BreakDom (its exit is dominated). Four statements that held at height 5 failed at height 6 or 7, among them the tightness-free ExitBelow (UNSAT at height 6, refuted at height 7, |L| = 27). Heights alone pin descents at height 6, so tightness-free descent statements need room to fail at height 7. BreakCert, TopCell and OrbitDom hold with power at height 7 (§34.3z²⁷⁷). At height 8 BreakCert, OrbitDom and JoinCert fail (|L| = 33, two encodings each). Each locates its certificate a bounded number of steps along the ⊥-descent, which can jump levels once the height is 8. TopCell, Cert1 and BotOrbit hold through height 10, and GoodAtom1 has no counterexample at height 8 (§34.3z²⁷⁸). BotOrbit has a ranking: with dep(x) the deepest index of the ⊥-descent above x, StrictDep says dep strictly decreases along the μ-orbit of ⊥ until the orbit reaches a fixed point, and OneExit says the orbit's single exit lands on a fixed point. Both hold with power through height 10 in two encodings. Orbit3 fails at height 8, and anchor-free forms of the ranking fail already at height 5 (§34.3z²⁷⁹). The orbit is also short: Orbit4 (μ⁴(⊥) is a fixed point) holds with power through height 12 in two encodings, also under long ⊥-descents, and Orbit3 holds once the ⊥-descent has N ≥ 4 (§34.3z²⁸⁰). Wider lattices overturn both: Orbit3 fails with N = 4, and at height 12 (|L| = 59) the μ-orbit of ⊥ cycles between two atoms, so **BotOrbit, StrictDep and Orbit4 are refuted** in two encodings. GoodAtom1, Cert1 and TopCell hold on that lattice, and Cert1 holds through height 14. Every refuted rung is anchored at ⊥ (§34.3z²⁸¹). A frontier-only brief then showed, in Lean, that TopCell at a row of Z is equivalent to a good atom below that row (`topCell_iff_goodBelow`), that a row of Z has at most one good atom below it, and that a μ-fixed atom below a row makes that row a Cert1 witness. TopCert (some height-2 row of Z exits to an atom below it), which implies Cert1, holds with power at heights 11–12 and width 4–5 in two encodings (§34.3z²⁸²). TopCert is equivalent, in Lean, to a μ-fixed atom lying below the top layer (`fixedBelow_of_exitDom` with Lemma D). It holds at height 13 and width 6, and it needs only Tb and the landing of the rows of Z: the upper-cell half of (T) can be dropped (§34.3z²⁸³). A v1.0 brief then showed that TopCert lies above Cert1, so it is not a reduction, and that the upper-cell half of (T) at a row is exactly that row's landing (`ta_iff_lands`). It also showed that every row above a good atom exits (`goodUp`). Its lead, exactly one μ-fixed atom (OneFix), holds in two encodings at height 12 and is pushed in width and descent length (§34.3z²⁸⁵). Both halves now survive pushes in height (14), width (7) and descent length (6): there is at most one μ-fixed atom, and off branch g it lies below the top layer. The open target is the existence of a μ-fixed atom (§34.3z²⁸⁶). A direct proof attempt of uniqueness failed (§34.3z²⁸⁸). An outside brief then observed that uniqueness holds vacuously wherever existence fails, so it cannot lead to existence. It reduced GoodAtom1 to a μ-fixed atom or a stalling atom (`goodAtom1_iff_fixed_or_stall`). Its lead, **GoodTop**, moves existence into a larger world W0♭, where Tb is dropped at the height-2 rows: there, the absence of a μ-fixed atom makes some height-2 row of Z land on itself. In Lean, GoodTop implies existence in W0 (`certAtom_of_goodTop`, via `not_good_of_ahead`). GoodTop holds in two encodings and is pushed to height 14, width 7 and descent length 6 (§34.3z²⁸⁹). A second brief then showed, and Lean confirms, that GoodTop is the target in other words (`goodTop_iff_certAtom`). A landing-preserving normalization of the height-2 rows moves every W0♭ model without a self-landing row into W0 with the same μ. Its lead, TwoRowTb, weakens Tb at the atom rows to the meet columns of two descents. Existence survives this weakening in two encodings, pushed to height 14, width 7 and descent length 6 on capped corpora (§34.3z²⁹¹). Weakening further is refuted: every sub-world that anchors a meet factor at a landing fails at height 8–10 (§34.3z²⁹²). A third brief then gave the first proved case of the target. When the ⊥-descent is ⊤ > d > ⊥ with d an atom, d is μ-fixed (`certAtom_of_N1`). The proof follows the boundary of the staircase where two row descents still meet high (`landEq_of_above`). The same argument covers a uniform fibre and the case of a single atom below a height-2 d. Its lead, StairTb, keeps Tb at the atom rows only at those boundary points. It is pushed in two encodings on capped corpora (§34.3z²⁹³). A fourth brief closed N = 1 entirely: CertAtom holds whenever the ⊥-descent has one nonzero step (`certAtom_N1`). It also holds for every N whenever the atoms of Z that are values of row ⊥ have a common upper bound in Z (`certAtom_of_boundedAtoms`). The proof uses a staircase whose value row lies below the two descent rows (`pairStair`). The transfers of this argument to N ≥ 2 are refuted. The open case is now N ≥ 2 with unbounded colour atoms and a stuck joint colour row (§34.3z²⁹⁵). With exactly two colour atoms, the contradiction needs only three rows: row ⊥ and the two colour rows, with each colour row landing above the other colour. This holds in two encodings, pushed in height, width and N, and a staircase argument proves it except for one configuration (§34.3z²⁹⁷). A direct round then excluded that configuration. In Lean, CertAtom now holds at every N whenever there are at most two colour atoms (`certAtom_of_le_two_colours`). The open case is N ≥ 2 with at least three colour atoms and no common upper bound in Z (§34.3z²⁹⁸). CertAtom also holds when no element of Z lies above two colours, for any number of colours (`certAtom_of_thin`). The open case is a pair of colours joined inside Z. Its lead, PairSelf, constrains only the colour rows and the rows above colour pairs. It is pushed in two encodings (§34.3z³⁰⁰). A colour lying below every relevant landing now gives CertAtom in Lean (`selfLand`, `selfPair`, `certAtom_of_closed`). The open steps are D1 and D3 (§34.3z³⁰²). Three landings never form a colour triangle; this holds for the landings of arbitrary rows (`noTriangle`). In Lean, CertAtom now follows from two statements, hint (any two colour rows' landings share a colour) and PLS (`certAtom_of_hint_pls`, §34.3z³⁰⁶). PLS is a theorem in W0, proved by an atom trap (`plsTrap`, `pls_W0`), so CertAtom follows from hint alone (`certAtom_of_hint`, §34.3z³⁰⁷). Every located family of pair-joins at which λ(m) ≰ m is imposed leaves the relaxed world nonempty once height gives room (§34.3z³⁰⁸). hint is equivalent to any two colour-row landings sharing an atom of Z (`certAtom_of_pairMeet`). Its lead, UnionCornerDp, imposes λ(m) ≰ m only at the pair-joins on the staircases of hint-failing colour pairs; it holds with power in two encodings through height 12 (§34.3z³⁰⁹). It narrows to the frontier of the staircase of high meets, a walk from one landing to the other whose consecutive corners share a φ-value (`frontier_link`). λ(m) ≰ m at the frontier's pair-joins suffices through height 12, using Tb only at the colours the frontier carries (§34.3z³¹⁰). The closure passes between bad pairs: imposed on one pair's frontier, λ(m) ≰ m fails to exclude it, except for a 2-cycle of atom landings, which is closed by its own frontier (§34.3z³¹¹). In Lean, universality is needed only inside a forward-closed set of colours, so the target weakens from hint to ClosedHint: every sink of the colour digraph would have to be free of bad pairs (`certAtom_of_closedHint`). The brief's lead, closing a sink from its own frontiers, fails once width reaches 8; the frontier statement over all bad pairs survives (§34.3z³¹²). That statement, UHB, now holds in two independent encodings through height 10 and width 9, and in one through height 12, width 11 and five atoms under a pair-join (§34.3z³¹³). UHB splits on whether a colour of a bad pair lies below its own landing (PLS's configuration). Without one, the interior frontier pair-joins alone suffice (InteriorClose, two encodings); with one, the self-colour landings and the interior frontier of the pairs containing them suffice (SelfClose) (§34.3z³¹⁴). SelfClose now holds in two encodings, and localizes to the star of one self-colour plus all self-colour landings; per-pair forms are refuted (§34.3z³¹⁵). A sharper statement, DD, needs λ(m) ≰ m only at the joins of bad pairs and at the landings of colours in exactly the configuration `pls_W0` excludes; it holds with power in two encodings on every room dimension, width included (§34.3z³¹⁶). Its join half does not narrow: restricting to K-edge pairs, 2-cycles, atom landings or colour landings is refuted, the first by room in the number of colours under one pair-join (§34.3z³¹⁷). Those failures are star configurations: a height-2 element of Z with a set of atoms landing at it whose crossing atoms all land above one of them; PLS and kSelf are the two extreme cases of one Lean lemma (`star_W0`). With stars in place of PLS landings the join half does narrow, to joins of pairs linked in the colour digraph (KS, two encodings) (§34.3z³¹⁸). Its structural half, KEdge (without star configurations, a failure of hint shows up on an edge of the colour digraph), holds in two encodings and uses neither Tb at the colour rows nor any λ(m) ≰ m: only landings, ColourGain and NoFix (§34.3z³¹⁹). Its first step is proved in Lean: if no bad pair is a K-edge, some colour lies below its own landing (`selfExist`, from `noTriangle`; no Tb, no NoFix) (§34.3z³²⁰). Its remaining step holds in two encodings in a located form: under NoFix the star sits at the landing of a self-colour, and NoFix is exactly what makes it appear (§34.3z³²¹). In Lean, NoFix acts in the self-colour walk only at exit landings, every non-star self-colour landing has a self-colour witness, and the star follows once the walk has no cycle (`selfWit`, `selfStarLand_of_acyclic`); KEdge is reduced to WalkAcyclic (§34.3z³²²). Corpora with planted paths of height-2 elements give the walk room: three-edge walks appear at height 10, refuting the stronger Walk2, and no walk cycle appears (§34.3z³²³). Then a hinge lemma closed it: under ZT, closed lines (and every landing is closed) cannot form a cycle linked atom to atom (`noClosedCycle`), so the walk is acyclic and KEdge is a theorem. In Lean, CertAtom now follows from KHint: it is enough that every pair of colours joined by an edge of the colour digraph shares a colour (`certAtom_of_kHint`). The open target is KHint in W0 ∧ NoFix, whose relaxed form KClose holds in two encodings (§34.3z³²⁴). KClose does not localize to one pair; its defect moves forward along edges of the colour digraph (§34.3z³²⁵). In Lean, KHint is needed in one forward-closed set of colours only (`certAtom_of_closedKHint`), and in W0 ∧ NoFix every sink of the colour digraph contains a bad pair joined by an edge (`fixFree_closed_kbad`). The lead, SKUL, locates the defect at the frontier of such a pair or one landing step beyond it. It holds with power in two encodings, and its payoff to CertAtom is a paper proof; without the landing step it fails, at a 2-cycle sink whose corners land at an upstream self-landing pair-join (§34.3z³²⁶). SKUL survives a smaller world: it needs only the landings, NoFix, no star configuration, ColourGain and Tb at the colours below frontier corners, and its landing-step violator can be taken to be a fixed point of the landing map. On 2-cycle sinks it needs neither ColourGain nor NoStar, only NoFix and Tb at the third colour lying below a frontier corner (§34.3z³²⁷). Without NoFix the same base holds in certificate form: every 2-cycle of atom landings has a frontier pair-join that self-lands, lands at a self-landing pair-join, or exits to a colour below it. In Lean such a Cert1 row gives a μ-fixed atom (`fixed_of_cert1`), so this certificate form would exclude 2-cycles from W0 ∧ NoFix (§34.3z³²⁸). Brief run 32 moves the certificate to the bottom B of the 2-cycle's whole high staircase, the meet of the two last high descent elements: B lies in Z for any F (`twoCycle_B_Z`), and if B is a Cert1 row there is a μ-fixed atom (`fixed_of_twoCycle_bCert`), so BCert excludes 2-cycles from W0 ∧ NoFix without ColourGain. BCert, and SinkToCycle (every fix-free forward-closed colour set contains a 2-cycle), hold with power in two encodings; together with the base they would give CertAtom (§34.3z³²⁹). Both hold with power through height 12; BCert's use of Tb is not local to B, since it also needs Tb at the join of the 2-cycle (§34.3z³³⁰). The bottom B is one of the cycle atoms exactly in a mixed regime, where the join is itself a staircase corner of height 2 in Z (`twoCycle_mixed_corner`); excluding that regime in W0 is one of BCert's open steps (§34.3z³³¹). Brief run 33 turned from single 2-cycles to whole sinks: an atom landing is a colour (`atomLanding_colour`) and every atom λ-cycle is a fix-free closed set (`atomLanding_closed_fixFree`). Its lead, AllAtomSink (every member of a fix-free sink lands at an atom), holds with power through height 11, but at height 12 a fix-free sink mixes an atom landing with an exit and contains no 2-cycle; this refutes AllAtomSink and SinkToCycle. On that model the meet of the sink's last high elements is the μ-fixed atom, so the sink-wide certificate SC_min, which implies CertAtom, survives. The lpp certificates for 2-cycles are also refuted at height 12 (§34.3z³³²). SC_min fails there too: a fix-free sink of three colours has its meet at ⊥. What survives is a pair form, KEdgeCert: some edge c → c′ of the colour digraph inside the sink has U_c ⊓ U_c′ a Cert1 row. It is BCert on 2-cycle sinks and holds with power on the one height-12 lattice that has room. Its meet lies in Z whenever the two landings share no atom (`lastHigh_meet_Z_of_inf`) (§34.3z³³³). A corpus of 350 lattices of height at least 12 and width at least 10 then refutes both KEdgeCert and BCert: a fix-free 2-cycle sink whose two last highs meet at ⊥, with the only μ-fixed atom in another sink. What survives is UFix, which says some colour of every fix-free sink has a μ-fixed atom below its last high. Under NoFix that is CertAtom itself, so its content is where the witness sits (§34.3z³³⁴). Brief run 34 then turned to a global argument: cut the lattice at a high w ≥ φ(⊤), restrict F to ↓w, and lift a fixed atom of the restriction back (ReflectΦ). ReflectΦ holds with power in two encodings through width 13 and height 13. It lifts the exit atom but not always the landing, and Lean proves it for rows that do not leak past w (`reflect_top`, `reflect_of_leakStep`). The other half, that a flat cut exists, turns out to be CertAtom restated, and every relaxation of it tested fails (§34.3z³³⁵). ReflectΦ only needs the target's own world W0N, and Lean reduces it to one case: row q lands on a line of Z above q. In that case, every exact run has the line landing on itself, which W0N forbids (§34.3z³³⁶). ReflectΦ is now proved in W0N (`reflectPhi_W0N`), as is brief run 34's P3: a self-landing restricted line is a Cert1 row (`lineCert`). The restriction route therefore needs only a cut with Tb_w at its atom rows (ReduceΦ_A), plus the thin variant (§34.3z³³⁷). The induction itself is now a Lean theorem: `certAtom_of_reduceA_IH` proves CertAtom from ReduceΦ_A ("a minimal counterexample has an atom cut", allowed to assume CertAtom on every proper interval [⊥, w]). The thin variant is discharged by `hk2_restrictF_thin` (§34.3z³³⁸). The case with no candidate cut is proved (`certAtom_of_noCut`). Tests of "a Tb_w violator forces a fixed atom" are silent, because every μ-fixed atom lies below φ(⊤) (§34.3z³³⁹). Brief run 35 raises the map before cutting: a μ-fixed atom of any raise G ≥ F with the same row ⊥ lifts to F (`fixed_of_raise`), the descent-envelope hull envN is such a raise in W0, and so CertAtom follows from an atom cut of envN (ReduceN, IH form). Its NoFix-free relaxation RN4 holds with power in two encodings at H8 and H12, while the same statement for F or for F^T is refuted; JLand is proved (`certAtom_of_JLand`). Envelopes lie above landings (`iter_le_envE`), so at the cut Λ = φ(⊤) ∨ ⋁ λ(x) only atoms under two or more lines of Z can violate (§34.3z³⁴⁰). No single canonical cut works: Λ and φ(⊤) both fail to be envN atom cuts at height 12, and a landing-closed candidate cut need not exist; but every landing-closed candidate cut that exists is an envN atom cut (LC1), with power in two encodings at H8 and in one at H12. In Lean, an atom under several lines of Z is no violator once their landings share a lower bound outside it (`envNv_noViol_common`) (§34.3z³⁴¹). Brief run 36 stopped naming the cut: every envN violator at every candidate cut is itself a μ-fixed atom (EnvViolFix), so under NoFix any candidate cut is clean. This is proved in Lean in every case but one (`dip_land`, `envViol_fixed_viaLine`), and the remaining case, an atom under lines of Z whose dipping landings are all lines above it, now implies CertAtom with no induction hypothesis (`certAtom_of_envViolFix2`). EnvViolFix holds with power in two encodings at H8 and at H13 (§34.3z³⁴²). **EnvViolFix, and with it CertAtom, is now a theorem** (`envViolFix_W0`, `certAtom_all`): meeting the descents of the lines above a violating atom, each shifted to its last index above the violating column, gives one sequence from ⊤ that row c cannot leave, and the trap of §337 along it forces either a self-landing line or the atom's own exit. GoodAtom1 follows for every map (`goodAtom1_all`) (§34.3z³⁴³). Above level 1, Cut needs BackGood1 at every level. Brief run 37 carried any level down to level 1 through a diagonal base r ≤ F(r, r), whose upper interval embeds its stages exactly (`backGood1At_of_diag`), so BackGood1, RestartGood and Cut hold for every map once they hold on the diagonal-free residue with R_k non-tight (`backGood1_all_of_diagFree`, `cutMaps_all_of_diagFree`). That residue statement (ResGood) and its certificate form CertAtomK hold with power in two encodings at levels 2, 3 and 4; BackGood(j, m ≥ 2) of §34.3z²⁵⁷ is refuted (§34.3z³⁴⁴). The certificate can be normalised to an on-time row maximal below q with a landing outside R_k (CKmox, exact runs at levels 2 and 3), but the level-1 base row has no descent-good analogue: descent-good rows need not certify and need not exist, and rounding the interval above one breaks the second stage (§34.3z³⁴⁵). ResGood is exactly the landing cell q ≤ F(q, λ_k q) of an on-time q (`isGood_iff_cellK`), so CertAtomK's row is unused by its own payoff. Brief run 38 replaced the row by a virtual base row, the join Φ_q of the rows of all lower covers of q, which reduces to φ = F(⊥, ·) at level 1. The level-1 trap transfers to it without naming a row (`envViol_goodK`), and its target form PhiCert holds with power in two encodings; what remains is a violator with all lower covers in R_{k−1}, from a level-k restriction induction (§34.3z³⁴⁶). The full base is used at one step only, a late lower cover with a cell at q's landing; such a cover is diagonal pre-fixed, so the level-k violator lemma holds for every on-time q given OHAt below k, unconditionally for k ≤ 4 and so at every edge-height ≤ 6 (`envViol_goodK_ohBelow`, `lateCover_le_four`). A full-base q need not exist (§34.3z³⁴⁷). Brief run 39 showed that a violator never comes from F itself: a violator at q is the same as a dip at q (`violator_of_dip`, `good_of_dip`), and on every lattice tested some model has no rising and no dipping on-time row, in two encodings. The restriction F ⊓ w to a cut inherits the level-k world (`Rk_restrict_sub`, `restrict_tight`, `diagFree_restrict`), but models with no cut exist as well, so the open content is PhiCert itself (§34.3z³⁴⁸). Goodness of a restricted map does not in general carry back across a cut (§34.3z³⁴⁹, banked counterexample), but it does when the cut lies above Φ_g(⊤) (`good_of_phiTransfer`), so the restriction route is open only where no such cut exists. That case is the main one: in most residue models no row rises or dips and no cut exists at all, often because the tops of the base rows of R_{k−1} join to ⊤ (§34.3z³⁵⁰). Brief run 40 replaced the cut in the level-k trap by the row's own cell: a cell at an on-time row's first landing forces that landing out of R_k (`landExit_of_ownCell`), CellFix holds, and PhiCert is equivalent to ResGood, whose open content is producing one such cell (§34.3z³⁵¹). No extremal landing names the producer: a good row's landing is maximal only because its height is k + 1, and "every exiting (or maximal) landing carries a good row" is refuted (§34.3z³⁵²). The off-target fibre is down-closed (`shadowFibre_downClosed`), so FibreTop is a property of the fibre's own points
    (`fibreTopAt_iff_mem`), and a stable fibre is the interval (c, U]. But neither branch of the fibre-join dichotomy
    forces FibreTop at a given configuration: exhaustive search refutes the stable branch at |L| = 8, where the fibre
    is a single point, and the jump branch at |L| = 11. TopFibre is existential over sibling configurations
    (§34.3z¹⁸⁹). The `htf` alternative is equivalent to UpCell (`htf_concl_iff`). Family transfers fail (same-source rescue
    |L| = 13, orbit escape |L| = 8). An exact ablation shows that UpCell survives dropping every `htf` hypothesis except
    the no-interval-cell condition at m: without it, an entirely bad nonempty family with ¬UpCell exists at |L| = 6. The
    hypothesis-minimal **MinUpCell** implies SingletonLower and is **proved at k = 0** (`upCell_zero`) (§34.3z¹⁹⁰). It
    reduces further to MinDescentWitness, which has no counterexample under the same minimal hypotheses. Its witness
    cannot be anchored at w, y* or the feeder (|L| = 18, 20) (§34.3z¹⁹¹). Without UpCell, every candidate interval of a top row
    contains a saturated drop q = x ⊔ F(x, q) (`saturated_shadow`), but its B-source need not lie below the row
    (|L| = 6, 7). Models with an initial pair and ¬UpCell exist once ¬IC(m) is dropped (|L| = 6, 14), so ¬IC(m) has to
    be used after the pair is found (§34.3z¹⁹²). Re-applying it at the join of m and a saturated drop (`joinProbe`, proved) gives r ∥ m,
    but on the corpus the probe returns only w, q or F(x, q). Outside the meet row, no height-k row below m can use w
    (`eq_meet_of_row_below`) (§34.3z¹⁹³). Under ¬UpCell every height-k row is stationary without any initial pair, a
    target A-parent (a(x) = m), or non-ascending (`noUpCell_rowTypes`). Off-m initial pairs are not a general route:
    in 241 of 981 valid models only rows below m carry the UpCell (§34.3z¹⁹⁴). The pure A-chain aⁿ(⊥) has height ≤ k up to stage k (`pureA_height_le`), so the
    stage-0 terminal case is closed: under ¬UpCell every non-ascending row has a B-entered terminal source at a
    positive stage (`noUpCell_nonAscending_terminal`) (§34.3z¹⁹⁵). More generally, ascending elements of R_k have height ≤ k (`ascending_height_le`),
    so a non-ascending row lies only below non-ascending A-chains (`nonAscending_chain`, unconditional). The B-genealogy
    of its terminal source ends pure-B or at a first A-entry (`terminalBAncestry`). Pure-B cannot be excluded without
    ¬IC(m) (|L| = 4) (§34.3z¹⁹⁶). In the dominant case x ≤ q′ either x = q′ (A1: b(x) < x or b(x) ∥ x) or x ⋖ q′
    (A2, where b(q′) ≠ x under ¬UpCell). Every A1/A2 subcase other than the excluded ones occurs once ¬IC(m) is
    dropped; the fibre lemmas that would handle A1 need R_k tightness (§34.3z¹⁹⁷). Without R_k tightness the A1 fibre argument still works, with one
    explicit exception, an old height-(k+1) cover (`a1_upCell_or_exceptional`). On the data, A1 fibres have FibreTop
    in 740 of 746 configurations under ¬IC(m), and in only 4 of 446 without it (§34.3z¹⁹⁸). The sharp certificate `A1Cert` gives UpCell, but exact search refutes "an A1
    fibre forces A1Cert" (|L| = 7). It survives once the ¬UpCell row-type exclusions are added (**A1RowTypeCert**: no
    counterexample; both ¬IC(m) and the exclusions are necessary). Under ¬UpCell it would leave every genuine A1
    configuration with an empty fibre (`noUpCell_a1_fibre_empty`) (§34.3z¹⁹⁹). It is equivalent to its forbidden-row form (`a1RowTypeCert_iff`) and has no
    counterexample on the sweep or 15 complete closure lists. The forbidden row is usually a(c) itself, but no
    construction from the configuration's own data yields it in every case (§34.3z²⁰⁰). Its certificate is not tied to the configuration, to c's same-source siblings,
    or to the up-set of p: each of those localizations is refuted (|L| = 7, 10, 14) (§34.3z²⁰¹). The dominant branch (the forbidden row is a(c)) is refuted at rank 3 (|L| = 14).
    Following the A-orbit of c finds the forbidden row in about 90% of cases, but at |L| = 20 it is disconnected from the
    configuration in every sense tested (§34.3z²⁰²). Any forbidden row or A1Cert forces a second top (`secondEntry_of_A1BadForbidden`).
    SingletonLower already follows from the weaker **MinSecondEntry** (`singletonLower_of_minSecondEntry`), which has no
    counterexample (§34.3z²⁰³). In a proof of MinSecondEntry by contradiction, R_k is tight (`tight_of_not_secondEntry`)
    and rows off m have no cells. At k = 1 a counterexample contains a second cell-free element e ∈ R_1 below
    w = F(m, y*), off m (`exists_cellFree_off_one`); that pair alone is not contradictory without uniqueness (|L| = 7)
    (§34.3z²⁰⁴). At k = 1 the bottom row supplies the descent-witness condition (`row_cell_of_bot_le_one`): an **LT pair**
    (x ∈ R_1 of height 1, v ≱ m, x < v, F(x, v) ≤ v, F(⊥, v) ≤ x) gives SecondEntry (`secondEntry_of_LTPair`), and UpCell
    holds outright when F(⊥, w) is an atom below m (`upCell_of_bot_side_le_one`). The uniqueness-free **MinLT**, which
    implies MinSecondEntry at k = 1 (`secondEntry_one_of_minLT`), has no counterexample (exact; sweep and 5- and
    6-point closures) (§34.3z²⁰⁵). Fixing the column of the LT pair fails (DescLT, |L| = 7; OrbitLT, |L| = 10), but its row is canonical: the
    atom where the ⊥-descent from w* passes height 1. **RowLT2** (that row carries an LT pair) has no counterexample
    and implies MinSecondEntry at k = 1 (`secondEntry_one_of_rowLT2`) (§34.3z²⁰⁶). The k = 1 content is a **bare two-stage lemma**: with R_1 and R_2 tight and h(m) = 2 (m need not be new),
    that row has an interval cell off m (**TightRowCell2**, no counterexample, exact; each hypothesis essential), and it
    implies MinSecondEntry at k = 1 (`secondEntry_one_of_tightRowCell2`) (§34.3z²⁰⁷). It splits into **IC3** (the descent atom off m has an interval
    cell, from the single hypothesis that b(z) = ⊥ forces h(z) ≤ 1) and **DeepFree** (a descent atom below m is F(⊥, w*);
    needs ¬IC(m) and R_2 tightness), both without counterexample; `secondEntry_one_of_IC3_deepFree` (§34.3z²⁰⁸). Key lemma proved: under T1b a cell-free row x = F(⊥, w) has no pre-fixed column z > x with F(⊥, z) ≤ w
    (`no_preColumn_of_cellFree`), so the IC-lemma holds whenever the column fixed point of x lies below y*
    (`ic_of_preColumn_le`) (§34.3z²⁰⁹). A second excluded column type (`no_kl2Column`) reduces the IC-lemma to **KL2E**, an existence statement
    that does not mention T1b and has no counterexample (`ic_of_KL2E`) (§34.3z²¹⁰). KL2E has no canonical witness (exact refutations), but under T1b a cell-free row always yields a
    one-column **gap configuration** (`exists_gap`), so the IC-lemma is equivalent to its impossibility (§34.3z²¹¹). In a
    gap, T1b on all other elements forces F(⊥, g) = ⊥ at g = F(x, v) (exact), so the contradiction is localized at g;
    `no_kl3Column` unifies the column lemmas (§34.3z²¹²). Every T1b instance used lies above x, and the
    IC-lemma holds with T1b restricted to (x, ⊤] (exact) (§34.3z²¹³). The gap shape is forced by cell-freeness and T1b↑ alone
    (`exists_wgap`, no y*), and the minimal cores of IC↑ use the greatest-fixed-point property at most once, at an
    element above w outside y* (§34.3z²¹⁴). That element is usually y* ⊔ F(x, y*), but restricting the property
    to such joins fails at |L| = 16 (§34.3z²¹⁵). Orbit families fail at |L| = 20: the property cannot be localized, because a
    restricted version admits a non-greatest fixed point of m (§34.3z²¹⁶). With T1b on (x, ⊤] only, the IC-lemma reduces to excluding the gap for the
    greatest fixed point y* (`ic_of_noGap_up`); for any other fixed point the gap is forced (`exists_gap_up`) (§34.3z²¹⁷). At the
    final transition of g ⊓ u_n along m's column orbit, T1b↑ elsewhere forces F(⊥, g ⊓ u_n) = ⊥ (exact, non-vacuous);
    without y = y* the local step is refuted at |L| = 16 (§34.3z²¹⁸). In Lean the final transition exists (`exists_final_transition`), and IC↑ follows from the localized claim
    **TransitionWitness** (`ic_of_transitionWitness`) (§34.3z²¹⁹).
- **The orbit-height property OHAt H** (⊤ ∈ R_H for every monotone map at edge-height ≤ H; `HeightInduction.OHAt`):
  - **H ≤ 3:** ordinary Lean proofs (`ohAt_two`, `ohAt_three`, §34.3z¹⁵⁸).
  - **H = 4:** three independent `bv_decide` certificates. Like `cut_height5`, each trusts `Lean.ofReduceBool` and
    `Lean.trustCompiler`.
    - `OHHeight4.ohAt_4'` (§34.3z¹⁵⁹): a 407-clause drat-trim core over 40 ground F-terms of the orbit-height ground
      theory (`GroundOH.OHCx`, Horn rules of the orbit).
    - `OHHeight4R.ohAt_4R` (§34.3z¹⁶⁰): through the rigid theory `OHCxR`, which adds the rigid hypotheses and the
      lower-height consequences. `OHRigid.top_mem_or_ohCxR` reduces every map to that theory, using only the true orbit.
    - `OHCube4.ohAt_4c` (§34.3z¹⁶¹): a 25-leaf cube-and-conquer case tree on the boundary orbits
      u = (x ↦ F(x, ⊤))ⁿ(⊥) and d = (y ↦ F(⊥, y))ⁿ(⊤).
  - **H = 5: paused** (`experiments/sat/oh5_work/`, resume instructions there). Larger certificate campaigns were
    set aside in favour of the structural programme above.
    - In a rigid map u₁ = d₁ = F(⊥, ⊤), so the case split runs over (n, m), with n + m ≤ 7: u reaches ⊤ after n steps
      and d reaches ⊥ after m.
    - 9 of the 10 cases are refuted by the ground search.
    - The last case, (3, 3), is split 3 × 3. 5 of its 9 sub-cases are refuted; 4 are unfinished after multi-day
      `oh_cube.py` runs.
    - The certificate pipeline (`oh_cert.py`, `oh_cert_lean.py`) is validated at H = 4.
    - At H = 5 single leaves have cores of about 2 000 clauses, which makes `bv_decide` expensive.
  - Cut at edge-height ≤ 5 is already known (`cut_height5`). The value of OHAt 5 and OHAt 6 is the stronger orbit
    theorem, and the induction hypothesis for the next height: OHAt ≤ 5 plus the reduction would make OHAt 6, hence
    Cut at edge-height 6, a question about rigid maps only.

**Open frontier now.** Chain-finite Cut, equivalently join-closure of R(F) (`Frontier.lean`), for cuts where **both**
Max D and Min Dᶜ are infinite; at bounded height, edge-height 6 is the first open case. The sharpest concrete target is now a
choice-free one (§34.3z¹⁴⁰): the **tight-stage upper principal cut**. At a stage where R_k has height exactly k and
⊤ ∉ R_{k+1}, some element m ∈ R_k of height k has a witness cell x ≤ m < y. By `OrbitHeight.cutMaps_of_tightUPC`
it gives Cut at every finite edge-height. The statement is false for an arbitrary m, so a proof must use the
orbit. Inside that programme, singleton lower transfer is reduced to **UpCell** in the residual no-cell
configuration (`singletonLower_of_upCell`), and further to **TopFibre** (`singletonLower_of_topFibre`; see
above). The existential general-separator conjectures remain as an alternative:
- **GSB(H):** every instance of edge-height H has a response-or-maximal run of at most H − 1 stages;
- **GD(H):** some such run has strictly decreasing maximum gap.

Through `cut_of_terminal_grun` and `cut_of_max_gap_drop_general`, either one at H = 6, in the witness-free setting,
gives Cut at edge-height 6. The finite tests are evidence only: transferring an existential run from finite lattices
is blocked by the stuck test (§34.3z¹³²), and §34.3z¹³⁹ shows that a proof must plan the run globally. Also still
open:
- the poset form of FG∞ at k = 3 (max-only CLL);
- Ω × Ω × Ω;
- products with a factor that is not end-finite.

## Repository layout

| Path | Contents |
|---|---|
| `docs/00-foundations.md` | The formal system: ambient setting, bialgebraic & dialgebraic axioms, bounds, interaction rules, metatheorems, with status tags; the CL program and the Cut Lemma interface (§0–§10, v3.7) |
| `docs/00-foundations-double.md` | Draft: the axioms raised to double categories (horizontal monads, vertical comonads, dialgebras as universal squares, tabulator bounds, equipment interaction rules); its model E(L) restates the bridge as representability of μΘ (§34.3z⁶¹, `Axioms/Double.lean`) |
| `docs/01-early-notes.md` | Early revision notes and first exploration findings (v1.1–v1.2) |
| `docs/rounds/` | The research log, one file per exploration round (rounds 2–26, versions v1.3 → v3.8) |
| `docs/02-the-source.md` | The framework's Tolkien vocabulary read back to its source; the sharpened axioms (I11 = CL guarded by the Cut Lemma) |
| `docs/README.md` | Index to the research log with one-line summaries |
| `experiments/` | The machine-experiment stack: exact realizability CSP solver, E₃ census pipeline, validation harness |
| `gpu/` | GPU census of the projection F ↦ (a, b): exact enumeration and heat-bath MCMC with tripwires (PyTorch, ROCm/CUDA/CPU); see `gpu/README.md` |
| `experiments/sat/` | Round 22: direct SAT encoding (CaDiCaL via PySAT), DRAT certification, semi-commutation and Cut Lemma sweeps, z3 theories. Round 26, §34.3z¹⁵⁹–¹⁶¹: the orbit-height ground theory (`oh_ground.py`), cube-and-conquer (`oh_cube.py`) and Lean certificate generators (`oh_lean.py`, `oh_cert.py`, `oh_cert_lean.py`); `oh5_work/` holds the OHAt 5 run in progress |
| `lean/` | Round 26: Lean 4 / Mathlib proofs of the log's proved core (Mathlib is a lake dependency, not committed) |
| `data/gpu-2026-10/` | Round 25: results.jsonl and batch.log of the first GPU run |
| `experiments/finite_support/`, `experiments/asyncgrid/`, `experiments/infcapture/` | Round 26, §34.3z⁹⁷–¹¹⁵: z3 orbit and support profiles of the crossing case, the asynchronous-grid label abstraction (`reduced_grid.py`), good-word compatibility, grid refinement, dominated and capturing rows |
| `experiments/separation/` | Round 26, §34.3z¹²⁰–¹³⁹: the extremal-separator process on finite lattices (bitset search, replayable records), rank, ancestry and potential audits; response, term and lookahead rules with exact SAT maxima; exact CEGAR for existential minima and descent-free instances (`exist_cegar.py`, `nodesc_sweep.py`); the line-cycle family; restricted, local and lookahead progress audits |
| `experiments/amalgamation/` | Round 26, §34.3z¹⁴⁰: exact R-orbit stages (SAT for a = gfp, b = lfp), slow joins, the orbit length, the orbit-height invariant, rising escape and the tight-stage upper principal cut |
| `experiments/intervals/` | Round 26, §34.3z¹²⁴–¹²⁶: anchor envelopes, safe selection, Veinott and antichain-pin experiments |
| `experiments/dialgebra/` | Round 24: thin-model dialgebra censuses (transposition, failure zone, D5), the Cut Lemma transposition, orbit-laxity z3 searches |
| `data/` | Machine-experiment results (JSON) |

## The machine method, in one paragraph

CL fails on a lattice L exactly when some interval of L carries a **commuting polar pair** (a, b) — monotone, bound-fixing, a∘b = b∘a — is **realizable** as the derived pair of a monotone bifunction (a(x) = gfp_y F(x, y), b(y) = lfp_x F(x, y)). Realizability is an exact finite constraint problem on F: pin cells F(x, a(x)) = a(x), F(b(y), y) = b(y), the strong exclusions (E2⁺: y ≰ a(x) ⟹ F(x, y) ∉ ↑y; E3⁺: b(y) ≰ x ⟹ F(x, y) ∉ ↓x), and monotonicity in both coordinates. The solver (unary domains → AC-3 on cover arcs → MRV DFS) is exact — validated against the exhaustive chain-4 ground truth, 223 = 223. Censuses kill commuting pairs in bulk with sound relaxations only (T1 block unary tables, 40-cell interface sub-CSPs); every survivor is refuted by the exact solver. See `experiments/README.md`. Since round 22 the same criterion is also solved directly as one SAT instance per interval, with the pair (a, b) as variables (`experiments/sat/`).

## Reproducing the censuses

The census pipeline is a single self-contained TypeScript program (`experiments/e3-two-crossing-census.ts`); each two-crossing class is one parameter line. Each class census runs in about a minute in a sandboxed TypeScript runner. Anchors and tripwires for revalidation are listed in `experiments/README.md`.

## Reading the log

Start with `docs/README.md`. Each round file is self-contained prose: what was asked, what the machine found, what was proved, what remains open, and an honest-scope section stating exactly what the round does *not* cover. Errata are recorded in place and withdrawn explicitly — audits are themselves censuses.