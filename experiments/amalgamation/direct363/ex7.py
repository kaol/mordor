"""§34.3z³⁶³ (direct round): ex7.py = direct361/ex6.py + columns NBx / NBv (brief run 44's proviso NB).
b-fixed u: b(u) = u, encoded as N(u, u) ∧ ¬N(u, w) for every lower cover w of u (N(y, u) ⟺ b(y) ≤ u).
  NBv   SAT = a W(k) ∧ DiagFree(k) model with a b-fixed u, 1 <= h u <= k-1, u ∉ R_{h u}    SAT refutes NB in the world
  NBm   mutant: b-fixed u ∉ R_{h u - 1};  NBa: b-fixed u ≰ a(⊥)
  NBA   SAT = b-fixed u (1<=h u<=k-1) and x < u, u <= F(x,u), x minimal such (lower covers fail), x ∉ R_{h x}   (proof lemma A)
  NBC   mutant-ish: as NBA without minimality;  NBB  SAT = b-fixed u with NO x < u, u <= F(x,u), x ∈ R_{h u - 1}   (proof lemma B)
  CHi   SAT = b-fixed u and a Kleene index i (x_0 = ⊥, x_{i+1} = F(x_i,u)) with x_i ∉ R_i      (chain lemma)
  CHh   SAT = b-fixed u and a chain element x_i ≠ ⊥ with x_i ∉ R_{h x_i};  CHl: last x_{m-1} < u = x_m with x_{m-1} ∉ R_{h u - 1}
  CHs   SAT = chain step w = x_j -> c = x_{j+1} ≠ w with c ≰ a(w) and b(c) ≰ w;  CHs2: c ≰ a(w) and b(c) ∉ R_j
  CHim  mutant of CHi: x_i ∉ R_{i-1} (i >= 1)
  NBD   SAT = b-fixed u with NO x < u, u <= F(x,u), F(x,x) <= x  (diag-pre witness);  NBDc: x restricted to lower covers of u
  G4    SAT = t, 1<=h t<=k-1, t <= F(t,t), t ∉ R_{h t};  G5: F(t,t) = t instead;  G4m: t ∉ R_{h t - 1}
  NBE   SAT = b-fixed u with NO s < u, u <= F(s,u), (s = ⊥ or F(s,s) <= s);  NBF: (s = ⊥ or F(s,s) = s)
  NBBm  mutant of NBB: x ∈ R_{h u - 2} demanded instead
  NBx   SAT = such a model with a b-fixed u, 1 <= h u <= k-1 (stage membership not asked)
Mutant: flag nodf (DiagFree dropped). Replay recomputes b by Kleene iteration.
"""
"""§34.3z³⁶¹ (direct round): ex6.py = ex5.py + columns XSL / XSLm (brief run 43's XSecondLine, Lean
good_of_secondLine_ohBelow). A SECOND LINE of an on-time exit row q ∈ X is a descent point D of some row x ≥ q (any
x ≠ ⊤, any step i) with h D = k+1, q ≤ D, D ≠ λ_q.
  XSL   SAT = a W(k) ∧ DiagFree(k) model in which NO exit row q ∈ X has a second line (X ≠ ∅)   SAT refutes XSecondLine
  XSLm  mutant: SAT = a model in which SOME exit row has no second line (refutes "every exit row has one")
Replay: every descent of every row recomputed by brute force.
"""
"""§34.3z³⁵⁷ (verdict on brief run 42): ex5.py = ex4.py + columns MCcM / MChM (M = cycle length 3..8), worker
encoding of the brief's lead, independent of its sc2.py (order-encoded F; fixed-length one-hot positions P(i, q),
each position exactly one row, each row at most one position; meet via Below(t) = every cycle row is >= t,
IsMeet(t) = Below(t) and no upper cover of t is Below).
  MCcM  SAT = a CHORDLESS simple cycle c_0 -> ... -> c_{M-1} -> c_0 of height-k rows q < lambda_q (Xr, any height-k
        row), no edge c_i -> c_j for j != i+1 mod M, and HT at the meet t: F(t, y) not <= t for every h y >= k+2.
        Use with flag noworld.                                SAT refutes chordless MeetCycle (MCc)
  MChM  mutant: chords allowed (the brief's refuted MC)
  MCnM  hypothesis models: a chordless simple cycle of length M (no HT at the meet)
§34.3z³⁵⁵ (direct round): ex4.py = ex3.py + columns SKr (SAT = X ≠ ∅ and no sink of X RISES, q < a q), SKf (SAT =
X ≠ ∅ and no sink is FED: good and not rising, i.e. F(q, λ) = q = b λ). SinkCell anatomy.
§34.3z³⁵⁴ (direct round): ex2.py + ablation flags onlyTK, onlyAH, TKj (j = 0..k), AHj: the world replaced by ONE
family of tightness consequences: TK_j: for x ∈ R_j and h y ≥ k+2, F(x, y) ≰ x (no lower cell at a high column);
AH_j: for x ∈ R_j, h(a x) ≤ k+1.  onlyTK = TK_k, onlyAH = AH_k.
§34.3z³⁵³ (verdict on brief run 41): ORDER-encoding second encoding of the exit-up digraph candidates, written
from brief.md's statements (not from the brief's one-hot pc8.py). Base encoding copied from brief348/probes/rg6.py
(P order-ideal F, Q = ↓a, N = ↑b, stages R, descents D/E). New objects, on-time q (h q = k, q ≠ ⊤):
  LD(q,z)  first landing: E(q,i,z), h z ≤ k+1, and E(q,i-1,·) has height > k+1
  X(q)     R(k,q) ∧ ∃ z: LD(q,z) ∧ q < z ∧ ¬R(k,z)                      (exit-up row)
  ED(c,e)  X(c) ∧ X(e) ∧ c ≠ e ∧ ∃ z ≥ e: LD(c,z) ∧ ¬LD(e,z)           (edge: e ≤ λ_c, λ_e ≠ λ_c)
  GD(q)    Q(q,q) ∨ ∃ i E(q,i,q)                                        (IsGood)
Columns (SAT = a W(k) ∧ DiagFree(k) model in which ...):
  vac   the world alone
  NCC   some nonempty S ⊆ X in which every member has an out-edge into S   (= a directed cycle)   SAT refutes C1
  NCCm  mutant: NCC with edges e ≤ λ_c only (landings may coincide)
  NCCa  mutant: NCC over Xa = on-time q with q < λ_q (exit from R_k dropped), edges as NCC
  NCCc  NCCr plus: for EVERY s of height k-1 the edge relation on Xr ∩ ↑s is ACYCLIC (rank function); i.e. a cycle
        exists but no cycle has a common lower element of height k-1 (CycCover fails)
  NCCn  NCCr plus: NO element s of height k-1 lies below every point of S (cycles outside TightCycle.noCycleK_cover)
  NCCr  mutant: NCC over Xr = ANY height-k q ≠ ⊤ with q < λ_q (R_k membership and exit dropped)
  NCCt  mutant: NCC with tightness of R_{k+1} relaxed to h ≤ k+2 (stT not assumed)
  SK    no sink of X is good (X = ∅ included)                                                   SAT refutes C2
  SKm   mutant: some sink of X is not good  (refutes EverySinkGood)
  SKs   mutant: no SOURCE of X (no in-edge) is good  (class-restricted existential with another class)
Every SAT model is replayed by brute force (Kleene a, b; stages by definition; X, edges, cycles, sinks recomputed).
  python3 ex2.py k COLS CORPUS... [part i n]"""
import sys, itertools, json, collections, time
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation'); sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from pysat.solvers import Cadical153
from tight_probe import lattices
argv = sys.argv[1:]; k = int(argv[0]); COLS = argv[1].split(','); rest = argv[2:]
NOW = 'noworld' in rest; ABL = set(a for a in rest if a in ('noNT', 'noTop', 'onlyZT', 'tight1', 'tightk') or a[:2] in ('TK', 'AH', 'HT')); rest = [a for a in rest if a not in ('noworld', 'noNT', 'noTop', 'onlyZT', 'tight1', 'tightk') and a[:2] not in ('TK', 'AH', 'HT')]; NODF = 'nodf' in rest; BR = [a for a in rest if a in ('r1T', 'r1n')]; rest = [a for a in rest if a not in ('nodf', 'r1T', 'r1n')]
part = None
if 'part' in rest:
    j = rest.index('part'); part = (int(rest[j + 1]), int(rest[j + 2])); rest = rest[:j] + rest[j + 3:]
print('k', k, 'cols', COLS, 'corpus', rest, 'nodf' if NODF else '', BR, 'part', part, flush=True)

def replay(L, F):
    n = L.n; le = L.le; h = L.rank; top = L.top
    for x in range(n):
        for y in range(n):
            for x2 in range(n):
                if le[x][x2]: assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]]
    def a(x):
        v = top
        while F[x][v] != v: v = F[x][v]
        return v
    def b(y):
        v = 0
        while F[v][y] != v: v = F[v][y]
        return v
    A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
    R = [{0}]
    for _ in range(k + 1):
        D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
        R.append({w for w in range(n) if any(le[w][g] for g in gen)})
    def desc(g):
        out = [top]
        for _ in range(L.height + 1): out.append(F[g][out[-1]])
        return out
    good = lambda g: le[g][A[g]] or g in desc(g)
    return A, B, R, desc, good

def run(L):
    n = L.n; le = L.le; h = L.rank; top = L.top; H = L.height; jn = L.join
    if H <= k + 1: return None
    pool = {}; S = Cadical153(); add = S.add_clause
    def v(*key):
        if key not in pool: pool[key] = len(pool) + 1
        return pool[key]
    def iff_or(t, lits):
        add([-t] + lits)
        for l in lits: add([t, -l])
    def iff_and(t, lits):
        for l in lits: add([-t, l])
        add([t] + [-l for l in lits])
    P = lambda x, y, u: v('P', x, y, u)
    for x in range(n):
        for y in range(n):
            add([P(x, y, 0)])
            for u in range(n):
                for w in L.covers_dn[u]: add([-P(x, y, u), P(x, y, w)])
            for u, w in itertools.combinations(range(n), 2):
                if not le[u][w] and not le[w][u]: add([-P(x, y, u), -P(x, y, w), P(x, y, jn[u][w])])
            for x2 in L.covers_up[x]:
                for u in range(n): add([-P(x, y, u), P(x2, y, u)])
            for y2 in L.covers_up[y]:
                for u in range(n): add([-P(x, y, u), P(x, y2, u)])
    post = lambda x, y: P(x, y, y)
    Q = lambda x, u: v('Q', x, u)
    for x in range(n):
        for u in range(n): iff_or(Q(x, u), [post(x, y) for y in range(n) if le[u][y]])
    pre = lambda x, y: v('pre', x, y)
    for x in range(n):
        for y in range(n): iff_and(pre(x, y), [-P(x, y, u) for u in range(n) if not le[u][x]])
    N = lambda y, u: v('N', y, u)
    for y in range(n):
        for u in range(n): iff_or(N(y, u), [pre(x, y) for x in range(n) if le[x][u]])
    R = lambda i, w: v('R', i, w)
    for w in range(n): add([R(0, w)] if w == 0 else [-R(0, w)])
    for i in range(k + 1):
        for y in range(n):
            lits = []
            for u in range(n):
                t = v('bR', i, y, u); iff_and(t, [R(i, u), N(y, u)]); lits.append(t)
            iff_or(v('bin', i, y), lits)
        for w in range(n):
            lits = [R(i, w)]
            for x in range(n):
                t = v('aR', i, x, w); iff_and(t, [R(i, x), Q(x, w)]); lits.append(t)
            lits += [v('bin', i, y) for y in range(n) if le[w][y]]
            iff_or(R(i + 1, w), lits)
    def desc(g):
        if ('desc', g) in pool: return
        pool[('desc', g)] = 0
        for i in range(H + 1):
            for u in range(n):
                if i == 0: add([v('D', g, 0, u)])
                iff_and(v('E', g, i, u), [v('D', g, i, u)] + [-v('D', g, i, w) for w in L.covers_up[u]])
            for u in range(n):
                lits = []
                for val in range(n):
                    t = v('DP', g, i, val, u); iff_and(t, [v('E', g, i, val), P(g, val, u)]); lits.append(t)
                iff_or(v('D', g, i + 1, u), lits)
    stT = v('stT')
    def world():
        if 'onlyZT' in ABL:            # only: F(⊥, y) ≠ ⊥ for h y ≥ k+2 (tbK at ⊥)
            for y in range(n):
                if h[y] >= k + 2: add([P(0, y, u) for u in range(n) if u != 0])
            return
        for a in [a for a in ABL if a[:2] == 'HT']:   # HTj: TK at EVERY x with h x <= j (no stages)
            j = int(a[2:])
            for x in range(n):
                if h[x] > j: continue
                for y in range(n):
                    if h[y] >= k + 2: add([-pre(x, y)])
        if any(a[:2] == 'HT' for a in ABL): return
        fam = [a for a in ABL if a[:2] in ('TK', 'AH')]
        if fam:
            for a in fam:
                j = int(a[2:])
                for x in range(n):
                    for y in range(n):
                        if a[:2] == 'TK' and h[y] >= k + 2: add([-R(j, x), -pre(x, y)])
                        if a[:2] == 'AH' and h[y] >= k + 2: add([-R(j, x), -Q(x, y)])
            return
        if 'tight1' in ABL or 'tightk' in ABL:   # only: R_j tight (h ≤ j), j = 1 or k
            j = 1 if 'tight1' in ABL else k
            for z in range(n):
                if h[z] > j: add([-R(j, z)])
            return
        if 'noTop' not in ABL: add([-R(k + 1, top)])
        for z in range(n):
            if h[z] > k + 2: add([-R(k + 1, z)])
            elif h[z] == k + 2: add([-stT, -R(k + 1, z)])
        if 'noNT' not in ABL: add([R(k, z) for z in range(n) if h[z] > k])
        if 'r1T' in BR:
            for z in range(n):
                if h[z] > 1: add([-R(1, z)])
        if 'r1n' in BR: add([R(1, z) for z in range(n) if h[z] > 1])
        if not NODF:
            for i in range(1, k):
                for r in range(n):
                    if h[r] >= i: add([-R(i, r), -P(r, r, r)])

    on = [q for q in range(n) if h[q] == k and q != top]
    lowz = [z for z in range(n) if h[z] <= k + 1]
    for q in on:
        desc(q)
        for i in range(H + 1): iff_or(v('low', q, i), [v('E', q, i, z) for z in lowz])
        for z in lowz:
            lits = []
            for i in range(1, H + 1):
                t = v('LDi', q, z, i); iff_and(t, [v('E', q, i, z), -v('low', q, i - 1)]); lits.append(t)
            iff_or(v('LD', q, z), lits)
        lits = []
        for z in lowz:
            if le[q][z] and z != q:
                t = v('Xz', q, z); iff_and(t, [v('LD', q, z), -R(k, z)]); lits.append(t)
        xo = v('Xo', q); iff_or(xo, lits); iff_and(v('X', q), [R(k, q), xo])
        la = v('Xao', q); iff_or(la, [v('LD', q, z) for z in lowz if le[q][z] and z != q]); iff_and(v('Xa', q), [R(k, q), la]); iff_and(v('Xr', q), [la])
        iff_or(v('GD', q), [Q(q, q)] + [v('E', q, i, q) for i in range(H + 1)])
    def ED(c, e, mut):
        key = ('ED', c, e, mut)
        if key not in pool:
            lits = []
            for z in lowz:
                if le[e][z]:
                    t = v('EDz', c, e, z, mut); iff_and(t, [v('LD', c, z)] + ([] if mut is True else [-v('LD', e, z)])); lits.append(t)
            o = v('EDo', c, e, mut); iff_or(o, lits); xv = {'a': 'Xa', 'r': 'Xr'}.get(mut, 'X'); iff_and(v(*key), [v(xv, c), v(xv, e), o])
        return v(*key)
    sels = {}
    if not NOW: world()
    for col in COLS:
        s = v('sel', col); sels[col] = s
        if col == 'vac': continue
        assert col[:3] in ('MCc', 'MCh', 'MCn') or col in ('NCC', 'NCCm', 'NCCa', 'NCCr', 'NCCn', 'NCCc', 'NCCt', 'SK', 'SKm', 'SKs', 'SKr', 'SKf', 'XSL', 'XSLm', 'NBx', 'NBv', 'NBm', 'NBa', 'NBA', 'NBC', 'NBB', 'NBBm', 'NBD', 'NBDc', 'G4', 'G5', 'G4m', 'NBE', 'NBF', 'CHi', 'CHh', 'CHl', 'CHs', 'CHs2', 'CHim'), ('unknown column', col)
        if col[:3] in ('MCc', 'MCh', 'MCn'):
            M = int(col[3:]); chordless = col[:3] in ('MCc', 'MCn')
            Pq = lambda i, q: v('MP', col, i, q)
            if M > len(on): add([-s]); continue
            for i in range(M):
                add([-s] + [Pq(i, q) for q in on])
                for a1 in range(len(on)):
                    for a2 in range(a1 + 1, len(on)): add([-Pq(i, on[a1]), -Pq(i, on[a2])])
            for q in on:
                for i in range(M):
                    for j in range(i + 1, M): add([-Pq(i, q), -Pq(j, q)])
            for i in range(M):
                for q in on:
                    for e in on:
                        if e == q: continue
                        add([-s, -Pq(i, q), -Pq((i + 1) % M, e), ED(q, e, 'r')])
                        if chordless:
                            for j in range(M):
                                if j in (i, (i + 1) % M): continue
                                add([-s, -Pq(i, q), -Pq(j, e), -ED(q, e, 'r')])
            Ch = {}
            for q in on:
                Ch[q] = v('MCh_', col, q); iff_or(Ch[q], [Pq(i, q) for i in range(M)])
            Bl = {}
            for t in range(n):
                Bl[t] = v('MBl', col, t); iff_and(Bl[t], [-Ch[q] for q in on if not le[t][q]])
            for t in range(n):
                im = v('MIM', col, t); iff_and(im, [Bl[t]] + [-Bl[u] for u in L.covers_up[t]])
                for y in range(n):
                    if h[y] >= k + 2 and col[:3] != 'MCn': add([-s, -im, -pre(t, y)])
            continue
        if col in ('NBx', 'NBv', 'NBm', 'NBa'):
            lits = []
            for u in range(n):
                if not 1 <= h[u] <= k - 1: continue
                t = v('BF', col, u); iff_and(t, [N(u, u)] + [-N(u, w) for w in L.covers_dn[u]] + ([-R(h[u], u)] if col == 'NBv' else [-R(h[u] - 1, u)] if col == 'NBm' else [-Q(0, u)] if col == 'NBa' else [])); lits.append(t)
            add([-s] + lits)
            continue
        if col in ('CHi', 'CHh', 'CHl', 'CHs', 'CHs2', 'CHim'):
            lits = []
            for u in range(n):
                if not 1 <= h[u] <= k - 1: continue
                dn = [w for w in range(n) if le[w][u]]
                E = lambda i, w: v('CE', u, i, w)
                for w in dn: add([E(0, w)] if w == 0 else [-E(0, w)])
                for i in range(h[u]):
                    for w in dn:
                        ts = []
                        for z in dn:
                            t = v('CEt', u, i, z, w); ts.append(t)
                            iff_and(t, [E(i, z), P(z, u, w)] + [-P(z, u, w2) for w2 in range(n) if not le[w2][w]])
                        iff_or(E(i + 1, w), ts)
                bf = [N(u, u)] + [-N(u, w) for w in L.covers_dn[u]]
                for i in range(h[u] + 1):
                    for w in dn:
                        if col == 'CHi': bad = [-R(i, w)]
                        elif col == 'CHim':
                            if i == 0: continue
                            bad = [-R(i - 1, w)]
                        elif col in ('CHs', 'CHs2'):
                            if i + 1 > h[u]: continue
                            for c in dn:
                                if c == w: continue
                                bb = [-N(c, w)] if col == 'CHs' else [-v('bR', i, c, z) for z in range(n)]
                                t = v('CHb2', col, u, i, w, c); iff_and(t, bf + [E(i, w), E(i + 1, c), -Q(w, c)] + bb); lits.append(t)
                            continue
                        elif col == 'CHh':
                            if w == 0: continue
                            bad = [-R(h[w], w)]
                        else:
                            if w == u or i + 1 > h[u]: continue
                            bad = [E(i + 1, u), -R(h[u] - 1, w)]
                        t = v('CHb', col, u, i, w); iff_and(t, bf + [E(i, w)] + bad); lits.append(t)
            add([-s] + lits)
            continue
        if col in ('G4', 'G5', 'G4m'):
            lits = []
            for t in range(n):
                if not 1 <= h[t] <= k - 1: continue
                c = [P(t, t, t), -R(h[t] - (1 if col == 'G4m' else 0), t)] + ([pre(t, t)] if col == 'G5' else [])
                x = v('G4t', col, t); iff_and(x, c); lits.append(x)
            add([-s] + lits)
            continue
        if col in ('NBE', 'NBF'):
            lits = []
            for u in range(n):
                if not 1 <= h[u] <= k - 1: continue
                ws = []
                for x in range(n):
                    if not le[x][u] or x == u: continue
                    c = [P(x, u, u)] + ([] if x == 0 else [pre(x, x)] + ([P(x, x, x)] if col == 'NBF' else []))
                    t = v('NBEw', col, u, x); iff_and(t, c); ws.append(-t)
                t = v('NBEu', col, u); iff_and(t, [N(u, u)] + [-N(u, w) for w in L.covers_dn[u]] + ws); lits.append(t)
            add([-s] + lits)
            continue
        if col in ('NBD', 'NBDc'):
            lits = []
            for u in range(n):
                if not 1 <= h[u] <= k - 1: continue
                xs = [x for x in range(n) if le[x][u] and x != u and (col == 'NBD' or x in L.covers_dn[u])]
                ws = []
                for x in xs:
                    t = v('NBDw', col, u, x); iff_and(t, [P(x, u, u), pre(x, x)]); ws.append(-t)
                t = v('NBDu', col, u); iff_and(t, [N(u, u)] + [-N(u, w) for w in L.covers_dn[u]] + ws); lits.append(t)
            add([-s] + lits)
            continue
        if col in ('NBA', 'NBC', 'NBB', 'NBBm'):
            ge = lambda x, u: P(x, u, u)   # u <= F(x,u)  (P(x,y,w) <=> w <= F(x,y))
            lits = []
            for u in range(n):
                if not 1 <= h[u] <= k - 1: continue
                bf = [N(u, u)] + [-N(u, w) for w in L.covers_dn[u]]
                if col in ('NBA', 'NBC'):
                    for x in range(n):
                        if not le[x][u] or x == u or h[x] < 1: continue
                        mn = [-ge(x2, u) for x2 in L.covers_dn[x]] if col == 'NBA' else []
                        t = v('NBAx', col, u, x); iff_and(t, bf + [ge(x, u), -R(h[x], x)] + mn); lits.append(t)
                else:
                    j = h[u] - 1 if col == 'NBB' else h[u] - 2
                    if j < 0: continue
                    t = v('NBBu', col, u); iff_and(t, bf + [-v('NBBw', col, u, x) for x in range(n) if le[x][u] and x != u]); lits.append(t)
                    for x in range(n):
                        if le[x][u] and x != u: iff_and(v('NBBw', col, u, x), [ge(x, u), R(j, x)])
            add([-s] + lits)
            continue
        if col in ('XSL', 'XSLm'):
            hk1 = [D for D in range(n) if h[D] == k + 1]
            for q in on:
                nsl = v('NSL', q)   # nsl -> q has no second line
                for x in range(n):
                    if not le[q][x] or x == top: continue
                    desc(x)
                    for i in range(H + 1):
                        for D in hk1:
                            if le[q][D]: add([-nsl, -v('E', x, i, D), v('LD', q, D)])
                if col == 'XSL': add([-s, -v('X', q), nsl])
                else: add([-v('XSLw', q), v('X', q)]); add([-v('XSLw', q), nsl])
            add([-s] + [v('X', q) for q in on])
            if col == 'XSLm': add([-s] + [v('XSLw', q) for q in on])
            continue
        if col in ('NCC', 'NCCm', 'NCCa', 'NCCr', 'NCCn', 'NCCc', 'NCCt'):
            mut = {'NCC': False, 'NCCm': True, 'NCCa': 'a', 'NCCr': 'r', 'NCCn': 'r', 'NCCc': 'r', 'NCCt': False}[col]; Sm = lambda q: v('S', col, q)
            add([-s] + [Sm(q) for q in on])
            if col == 'NCCc':
                Rr = len(on)
                for s0 in range(n):
                    if h[s0] != k - 1: continue
                    up = [q for q in on if le[s0][q]]
                    for q in up:
                        add([-s, -v('RK', s0, q, Rr)])
                    for c in up:
                        for e in up:
                            if c == e: continue
                            for j in range(Rr):
                                add([-s, -ED(c, e, 'r'), -v('RK', s0, e, j), v('RK', s0, c, j + 1)])
                            add([-s, -ED(c, e, 'r'), v('RK', s0, c, 1)])
            if col == 'NCCn':
                for s0 in range(n):
                    if h[s0] == k - 1: add([-s] + [Sm(q) for q in on if not le[s0][q]])
            for c in on:
                add([-Sm(c), v({'a': 'Xa', 'r': 'Xr'}.get(mut, 'X'), c)])
                ts = []
                for e in on:
                    if e == c: continue
                    t = v('Sout', col, c, e); iff_and(t, [Sm(e), ED(c, e, mut)]); ts.append(t)
                add([-Sm(c)] + ts)
        elif col in ('SK', 'SKm', 'SKs'):
            for c in on:
                outs = [ED(c, e, False) for e in on if e != c]
                ins = [ED(e, c, False) for e in on if e != c]
                if col == 'SK': add([-s, -v('X', c), -v('GD', c)] + outs)
                if col == 'SKs': add([-s, -v('X', c), -v('GD', c)] + ins)
                if col == 'SKm':
                    t = v('SKmw', c); iff_and(t, [v('X', c), -v('GD', c)] + [-o for o in outs])
            if col == 'SKm': add([-s] + [v('SKmw', c) for c in on])
        elif col in ('SKr', 'SKf'):
            add([-s] + [v('X', c) for c in on])
            for c in on:
                outs = [ED(c, e, False) for e in on if e != c]
                rise = v('RISE', c); iff_or(rise, [Q(c, u) for u in range(n) if le[c][u] and u != c])
                if col == 'SKr': add([-s, -v('X', c), -rise] + outs)
                else: add([-s, -v('X', c), -v('GD', c), rise] + outs)
    out = []
    for col in COLS:
        ok = S.solve(assumptions=[sels[col]] + ([] if col == 'NCCt' else [stT]) + [-sels[d] for d in COLS if d != col])
        if not ok: out.append((col, 'unsat', None)); continue
        val = set(l for l in S.get_model() if l > 0)
        F = [[max((u for u in range(n) if v('P', x, y, u) in val), key=lambda u: h[u]) for y in range(n)] for x in range(n)]
        for x in range(n):
            for y in range(n): assert all(le[u][F[x][y]] == (v('P', x, y, u) in val) for u in range(n))
        A, B, Rs, dsc, good = replay(L, F)
        assert NOW or ABL or (top not in Rs[k + 1] and all(h[z] <= k + (2 if col == 'NCCt' else 1) for z in Rs[k + 1]) and any(h[z] > k for z in Rs[k])), 'world'
        assert NOW or ABL or NODF or not any(h[r] >= i and le[r][F[r][r]] for i in range(1, k) for r in Rs[i]), 'DF'
        def lam(q): return next((z for z in dsc(q) if h[z] <= k + 1), top)
        Xs = [q for q in on if q in Rs[k] and le[q][lam(q)] and lam(q) != q and lam(q) not in Rs[k]]
        def edge(c, e, mut=False): return c != e and le[e][lam(c)] and (mut or lam(e) != lam(c))
        sinks = [c for c in Xs if not any(edge(c, e) for e in Xs)]
        sources = [c for c in Xs if not any(edge(e, c) for e in Xs)]
        Xa = [q for q in on if q in Rs[k] and le[q][lam(q)] and lam(q) != q]
        def cyc(mut, base=None):
            Sx = set(Xs if base is None else base)
            while True:
                T = {c for c in Sx if any(edge(c, e, mut) for e in Sx)}
                if T == Sx: return sorted(Sx)
                Sx = T
        if col in ('NCC', 'NCCm'): assert cyc(col == 'NCCm'), 'cycle replay'
        if col == 'NCCa': assert cyc(False, Xa), 'cycle replay a'
        if col == 'NCCr': assert cyc(False, [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]), 'cycle replay r'
        if col == 'NCCt': assert cyc(False), 'cycle replay t'
        if col[:3] in ('MCc', 'MCh', 'MCn'):
            M = int(col[3:])
            cy = [next(q for q in on if v('MP', col, i, q) in val) for i in range(M)]
            assert len(set(cy)) == M
            for i in range(M):
                c0 = cy[i]; e0 = cy[(i + 1) % M]
                assert lam(c0) != top and le[c0][lam(c0)] and lam(c0) != c0, 'row'
                assert edge(c0, e0), 'cycle edge'
                if col[:3] in ('MCc', 'MCn'):
                    for j in range(M):
                        if j not in (i, (i + 1) % M): assert not edge(c0, cy[j]), 'chord'
            mt = cy[0]
            for q in cy: mt = L.meet[mt][q]
            assert col[:3] == 'MCn' or all(not le[F[mt][y]][mt] for y in range(n) if h[y] >= k + 2), 'HT at meet'
            out.append((col, 'SAT', dict(F=F, cycle=cy, lam=[lam(q) for q in cy], meet=mt, hmeet=h[mt])))
            continue
        if col == 'NCCc':
            Cy = cyc(False, [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]); assert Cy, 'cycle replay c'
            for s0 in range(n):
                if h[s0] == k - 1: assert not cyc(False, [q for q in Cy if le[s0][q]]), 'acyclic-above replay'
        if col == 'NCCn':
            Cy = cyc(False, [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]); assert Cy, 'cycle replay n'
            assert not [s0 for s0 in range(n) if h[s0] == k - 1 and all(le[s0][q] for q in Cy)], 'cover replay n'
        if col in ('NBx', 'NBv', 'NBm', 'NBa'):
            bf = [u for u in range(n) if 1 <= h[u] <= k - 1 and B[u] == u and (col == 'NBx' or (col == 'NBv' and u not in Rs[h[u]]) or (col == 'NBm' and u not in Rs[h[u] - 1]) or (col == 'NBa' and not le[u][A[0]]))]
            assert bf, 'NB replay'
            out.append((col, 'SAT', dict(F=F, X=bf, sinks=[], good=[]))); continue
        if col in ('CHi', 'CHh', 'CHl', 'CHs', 'CHs2', 'CHim'):
            bf = []
            for u in range(n):
                if not (1 <= h[u] <= k - 1 and B[u] == u): continue
                ch = [0]
                for _ in range(h[u]): ch.append(F[ch[-1]][u])
                for i, w in enumerate(ch):
                    if col == 'CHi' and w not in Rs[i]: bf.append((u, i, w))
                    if col == 'CHim' and i >= 1 and w not in Rs[i - 1]: bf.append((u, i, w))
                    if col in ('CHs', 'CHs2') and i + 1 < len(ch) and ch[i + 1] != w:
                        c = ch[i + 1]
                        if not le[c][A[w]] and (not le[B[c]][w] if col == 'CHs' else B[c] not in Rs[i]): bf.append((u, i, w, c))
                    if col == 'CHh' and w != 0 and w not in Rs[h[w]]: bf.append((u, i, w))
                    if col == 'CHl' and w != u and i + 1 < len(ch) and ch[i + 1] == u and w not in Rs[h[u] - 1]: bf.append((u, i, w))
            assert bf, 'chain replay'
            out.append((col, 'SAT', dict(F=F, X=bf, sinks=[], good=[]))); continue
        if col in ('NBE', 'NBF'):
            ok = lambda x: x == 0 or (le[F[x][x]][x] and (col == 'NBE' or F[x][x] == x))
            bf = [u for u in range(n) if 1 <= h[u] <= k - 1 and B[u] == u and not any(le[x][u] and x != u and le[u][F[x][u]] and ok(x) for x in range(n))]
            assert bf, 'NBE replay'
            out.append((col, 'SAT', dict(F=F, X=bf, sinks=[], good=[]))); continue
        if col in ('G4', 'G5', 'G4m'):
            bf = [t for t in range(n) if 1 <= h[t] <= k - 1 and le[t][F[t][t]] and (col != 'G5' or F[t][t] == t) and t not in Rs[h[t] - (1 if col == 'G4m' else 0)]]
            assert bf, 'G replay'
            out.append((col, 'SAT', dict(F=F, X=bf, sinks=[], good=[]))); continue
        if col in ('NBD', 'NBDc'):
            bf = [u for u in range(n) if 1 <= h[u] <= k - 1 and B[u] == u and not any(le[x][u] and x != u and (col == 'NBD' or x in L.covers_dn[u]) and le[u][F[x][u]] and le[F[x][x]][x] for x in range(n))]
            assert bf, 'NBD replay'
            out.append((col, 'SAT', dict(F=F, X=bf, sinks=[], good=[]))); continue
        if col in ('NBA', 'NBC', 'NBB', 'NBBm'):
            gef = lambda x, u: le[u][F[x][u]]
            if col in ('NBA', 'NBC'):
                bf = [(u, x) for u in range(n) if 1 <= h[u] <= k - 1 and B[u] == u for x in range(n) if le[x][u] and x != u and h[x] >= 1 and gef(x, u) and x not in Rs[h[x]] and (col == 'NBC' or not any(gef(x2, u) for x2 in L.covers_dn[x]))]
            else:
                j0 = 1 if col == 'NBB' else 2
                bf = [u for u in range(n) if 1 <= h[u] <= k - 1 and B[u] == u and h[u] - j0 >= 0 and not any(le[x][u] and x != u and gef(x, u) and x in Rs[h[u] - j0] for x in range(n))]
            if not bf: print('DBG', [(u, h[u], B[u], [(x, gef(x,u), x in Rs[h[u]-1]) for x in range(n) if le[x][u] and x != u]) for u in range(n) if 1 <= h[u] <= k-1 and B[u]==u]); print('Rs', [sorted(r) for r in Rs[:3]])
            assert bf, 'NB lemma replay'
            out.append((col, 'SAT', dict(F=F, X=bf, sinks=[], good=[]))); continue
        if col in ('XSL', 'XSLm'):
            def sl(q): return [D for x in range(n) if le[q][x] and x != top for D in set(dsc(x)) if h[D] == k + 1 and le[q][D] and D != lam(q)]
            assert Xs, 'X nonempty'
            if col == 'XSL': assert all(not sl(q) for q in Xs), 'XSL replay'
            else: assert any(not sl(q) for q in Xs), 'XSLm replay'
        if col == 'SK': assert not any(good(c) for c in sinks)
        if col == 'SKm': assert any(not good(c) for c in sinks)
        if col == 'SKs': assert not any(good(c) for c in sources)
        if col == 'SKr': assert Xs and not any(le[c][A[c]] and A[c] != c for c in sinks)
        if col == 'SKf': assert Xs and not any(good(c) and not (le[c][A[c]] and A[c] != c) for c in sinks)
        out.append((col, 'SAT', dict(F=F, X=Xs, sinks=sinks, good=[q for q in on if q in Rs[k] and good(q)], lam={q: lam(q) for q in Xs})))
    S.delete()
    return out

T = collections.Counter(); models = []
for idx, L in enumerate(lattices(rest)):
    if part and idx % part[1] != part[0]: continue
    t0 = time.time(); r = run(L)
    if r is None: continue
    w = max(sum(1 for z in range(L.n) if L.rank[z] == lv) for lv in range(L.height + 1))
    line = []
    for col, st, m in r:
        T[col, st] += 1
        if m and 'cycle' in m: line.append(f"{col}:{st}(cycle={m['cycle']} lam={m['lam']} meet={m['meet']} h={m['hmeet']})")
        else: line.append(f'{col}:{st}' + (f"(X={m['X']} sinks={m['sinks']} good={m['good']})" if m and col != 'vac' else ''))
        if m: models.append(dict(col=col, idx=idx, sets=L.S, F=m['F'], k=k))
    print(f'  #{idx} n={L.n} H={L.height} w={w} ' + ' '.join(line) + f' {time.time() - t0:.0f}s', flush=True)
print('TOTAL', dict(T), flush=True)
if models: json.dump(models, open('ex7_' + '_'.join(COLS[:3]) + '_' + '_'.join([str(k)] + rest[:5] + ([f'p{part[0]}'] if part else [])) + '.json', 'w'))
