"""pc9.py (§34.3z³⁵⁷, worker): pc8.py + column GS (GoodIsSink, brief run 42 programme B).
  GS    SAT = a W(k) ∧ DiagFree(k) model with a GOOD member c of X that has an out-edge c -> e in the exit-up digraph
                                                         SAT refutes GoodIsSink
  (mutant on the same corpus: SKm, "some sink is not good")
pc8.py (brief run 41, outside briefer): pc7.py + the EXIT-UP DIGRAPH columns.
  X = on-time rows q ∈ R_k (h q = k, q ≠ ⊤) whose first landing λ_q (first descent element of height ≤ k+1) lies
      OUTSIDE R_k and ABOVE q ("exit-up").  Edge c → e (c ≠ e in X) iff e ≤ λ_c and λ_e ≠ λ_c.
      Sink: c ∈ X with no outgoing edge.  good(c): a(c) ≥ c or c on row c's descent from ⊤.
  NCC   SAT = a W(k) ∧ DiagFree(k) model with a NONEMPTY S ⊆ X in which every c ∈ S has an out-edge and an in-edge
        inside S (a closed cycle).              SAT refutes NoClosedCycle_k (lift of WalkHinge.noClosedCycle)
  NCCm  mutant: edges e ≠ c, e ≤ λ_c WITHOUT λ_e ≠ λ_c          (level-1 relative with 'L e ≠ L c' weakened)
  SK    SAT = a model in which NO sink of the digraph is good (incl. X empty)        SAT refutes SinkCert_k
  SKm   mutant: SAT = some sink is NOT good                          SAT refutes "every sink is good"
§34.3z³⁵¹ (verdict on brief run 40): pc6.py + columns CXw, CL, CLc (worker encoding, independent of brief rg-scripts).
  CXw  SAT = W(k) ∧ DiagFree(k) model with an on-time q ∈ R_k whose first landing λ_q (first descent element of height
       ≤ k+1) carries q's own cell q ≤ F(q, λ_q) and lies in R_k              expected UNSAT (landExit_of_ownCell)
  CL   SAT = an on-time q ∈ R_k that is NOT good (no a q ≥ q, q never on its descent) while every x ∈ R_k with q ≤ x
       lands first at λ_q                                       SAT refutes "CommonLanding(q) ⟹ q good"
  CLn  CL + some x ∈ R_k with q < x exists (non-degenerate)
  CLc  mutant: CL with the common landing asked only of the x ∈ R_k covering q (and q itself)
§34.3z³⁵⁰ (direct round): pc5.py + columns NPC, NPC0, NPCa (the no-Φ-cut world). SAT of each = a W(k) ∧ DiagFree(k)
model where no on-time q ∈ R_k rises (a q ≥ q) or dips (pc4 NDIPw clauses), and for every w ≠ ⊤ with h(w) ≥ k+2:
  NPC   NOT a Φ-cut: some x ∈ R_k ∩ ↓w has F(x, w) ≰ w, or some on-time x ∈ R_k ∩ ↓w has a lower cover r with F(r, ⊤) ≰ w
  NPC0  NOT a cut: some x ∈ R_k ∩ ↓w has F(x, w) ≰ w                                (ΦTop dropped: fewer models)
  NPCa  NPC, and also no on-time q is good by its descent (q never on row q's descent from ⊤)
SAT refutes "rise ∨ dip ∨ Φ-cut" (NPC) / "rise ∨ dip ∨ cut" (NPC0).
§34.3z³⁴⁹ (direct round): pc5.py = pc4.py + columns CT0, CT0t, CT0m, CT1 (CutTransfer stated on F alone).
  SAT of every CT column = a W(k) ∧ DiagFree(k) model with an on-time g ∈ R_k (h g = k, g ≠ ⊤) that is NOT good
  (a(g) ≱ g and row g's descent from ⊤ never equals g) and some w ≠ ⊤, g ≤ w, with (F g)^i w = g for some i, and:
  CT0   h(w) ≥ k+2, F(g, w) ≤ w                                     SAT refutes CT0 (CutTransfer without TopAbs)
  CT0t  CT0 + F(g, ⊤) ≤ w (TopAbs)                                  expected UNSAT (proved: good_of_topAbs)
  CT0m  mutant: h(w) ≥ k+2 only (no F(g, w) ≤ w)                     SAT refutes the mutant
  CT1   CT0 + w a cut: F(x, w) ≤ w for every x ∈ R_k ∩ ↓w            SAT refutes CT1
  CT2   CT1 + base TopAbs: F(r, ⊤) ≤ w for every r ∈ R_{k−1}          SAT refutes CT2 (level-1 analogue: w ≥ F(⊥, ⊤))
  CT0c  CT0 + Φ_g(⊤) ≤ w (only F(g, w) ≤ w of the cut)               SAT refutes CT0c
  CT2c  CT1 + Φ_g(⊤) ≤ w (F(r, ⊤) ≤ w for the lower covers r of g)     SAT refutes CT2c
pc4 header follows.
§34.3z³⁴⁸ (verdict on brief run 39): pc3.py + columns NDIPw, NDIPm (worker encoding of SelfDip). pc3 header follows.
§34.3z³⁴⁷ (direct round): pc2.py + columns LL, LLm, FB, FB2, PCf. pc2 header follows.
§34.3z³⁴⁶ (verdict on brief run 38): second encoding of PhiCert, CKox, CellFix (+ mutants).
Base: brief run 37's one-hot encoding (amalg_sat.Enc: F one-hot, A = a exact gfp, r[i][z] stages), NOT the order
encoding of rg2/rg3/rg4. Φ_q(z) = ⨆_{r ⋖ q} F(r, z) is computed by an explicit one-hot JOIN CHAIN over the lower
covers r_1..r_c of q: J_0 = ⊥, J_{m+1} = J_m ∨ F(r_m, z) (join table of L), Φ_q(z) = J_c.
Landing LAND(q, z): descent index i holds z (h z ≤ k+1) and index i−1 holds an element of height > k+1.
World W(k) ∧ DiagFree(k) (flag nodf drops DiagFree). Columns (SAT = a world model in which ...):
  vac   the world alone
  PC    no on-time q ∈ R_k rises (q < a q) or has Φ_q(λ_k q) = q          SAT refutes PhiCert
  PF    no on-time q ∈ R_k has Φ_q(λ_k q) = q (mutant: rise alternative dropped)
  CKox  no on-time q ∈ R_k, on-time r ∈ R_{k−1}, r ≤ q, with F(r, λ_k q) = q and λ_k q ∉ R_k   SAT refutes CKox
  CF    some on-time q ∈ R_k has F(q, λ_k q) = q and Φ_q(λ_k q) ≠ q       SAT refutes CellFix
  CFm   some on-time q ∈ R_k with q < a q has Φ_q(λ_k q) ≠ q              (mutant of CellFix: hypothesis replaced by rise)
  LL    some on-time q ∈ R_k with q < λ_k q, λ_k q ⊓ Φ_q(⊤) ≤ q and Φ_q(λ_k q) ≠ q   SAT refutes LateCover
        (the configuration the full base excludes in envViol_goodK's last branch)
  LLL   LL with a lower cover r ∉ R_{k−1}, F(r, λ) ≤ r (the late-cell case; Φ_q(λ) ≠ q then automatic)
  LLLm  LLL without the meet condition (mutant)
  LLm   LL without λ_k q ⊓ Φ_q(⊤) ≤ q (mutant)
  LLF   some on-time q ∈ R_k with q < λ_k q, λ_k q ⊓ Φ_q(⊤) ≤ q and a lower cover outside R_{k−1}   SAT refutes MeetFull
  LLFm  LLF without the meet condition (mutant)
  FB    no on-time q ∈ R_k has all lower covers in R_{k−1}                   SAT refutes FullBaseExists
  FB2   no on-time q ∈ R_k with ≥ 2 lower covers has them all in R_{k−1}    (mutant of FB)
  flag loc: no world; LL/LLm only assume TK (no lower cell at a column of height ≥ k+2) and h(a x) ≤ k+1 at x = q
        and at q's lower covers, with q ∈ R_k; flag loc2: the same at every x ≤ q;
        flag loc3: the same at every x ∈ R_k with x ≤ λ
  PCf   no on-time full-base q ∈ R_k rises or is Φ-fixed                    SAT refutes PhiCertFull
  NDIPw no on-time q ∈ R_k rises (q < a q) or DIPS: first landing λ (h ≤ k+1, predecessor high) with
        λ ⊓ Φ_q(⊤) ≤ q (Φ_q(⊤) as a one-hot join chain)                     SAT refutes SelfDip
        replay adds an own brute-force violator search: for every on-time q, every column y with h y ≥ k+2,
        (⨅_{x ∈ R_k, q ≤ x} E_x(y)) ⊓ Φ_q(⊤) ≰ q, E_x(y) = ⨅ {desc_x[j+1] : y ≤ desc_x[j]}
  NDIPm mutant: NDIPw also forbidding every on-time q with Φ_q(λ_q) = q (that is ¬PhiCert; expected UNSAT)
Every SAT model is replayed by brute force (direct345/ivl.stagesOf: Kleene a, b; stages by definition).
  python3 pc2.py k COLS CORPUS... [nodf] [part i n]"""
import sys, collections, json, time
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
from amalg_sat import Enc
from tight_probe import lattices
from ivl import stagesOf
argv = sys.argv[1:]; k = int(argv[0]); COLS = argv[1].split(','); rest = argv[2:]
NODF = 'nodf' in rest; LOC3 = 'loc3' in rest; LOC = 'loc' in rest or 'loc2' in rest or LOC3; LOC2 = 'loc2' in rest; rest = [a for a in rest if a not in ('nodf', 'loc', 'loc2', 'loc3')]
part = None
if LOC: NODF = True
import os
LOCSET = os.environ.get('LOCSET', 'qcov'); NOQL = os.environ.get('NOQL') == '1'; ANYD = os.environ.get('ANYD') == '1'; NOLATE = os.environ.get('NOLATE') == '1'; NOQR = os.environ.get('NOQR') == '1'; KL = int(os.environ.get('KL', '0'))   # §347 ablations (loc only)
if 'part' in rest:
    j = rest.index('part'); part = (int(rest[j + 1]), int(rest[j + 2])); rest = rest[:j] + rest[j + 3:]
print('k', k, 'cols', COLS, 'corpus', rest, 'nodf' if NODF else '', 'part', part, flush=True)
T = collections.Counter(); models = []
for idx, L in enumerate(lattices(rest)):
    if part and idx % part[1] != part[0]: continue
    n = L.n; le = L.le; h = L.rank; top = L.top; NO = L.height + 1; jn = L.join
    if L.height < k + 2: continue
    t0 = time.time(); K = k + 1
    E = Enc(L, K); f = lambda a, b, u: E.v('f', a, b, u); r = lambda i, z: E.v('r', i, z); add = E.S.add_clause
    A = lambda x, g: E.v('A', x, g)
    if not LOC:
        add([-r(K, top)])
        for z in range(n):
            if h[z] > K: add([-r(K, z)])
        add([r(k, z) for z in range(n) if h[z] > k])
    if not NODF:
        for i in range(1, k):
            for x in range(n):
                if h[x] >= i and x != top: add([-r(i, x)] + [f(x, x, v) for v in range(n) if not le[x][v]])
    DV = {}
    def D(p, i, z):
        if p not in DV:
            DV[p] = 1
            for zz in range(n): add([E.v('DD', p, 0, zz)] if zz == top else [-E.v('DD', p, 0, zz)])
            for ii in range(NO):
                for zz in range(n):
                    lits = []
                    for v in range(n): o = E.v('DDs', p, ii, v, zz); E.iff_and(o, [E.v('DD', p, ii, v), f(p, v, zz)]); lits.append(o)
                    E.iff_or(E.v('DD', p, ii + 1, zz), lits)
        return E.v('DD', p, i, z)
    LV = {}
    def LAND(q, z):
        if (q, z) not in LV:
            o = E.v('LAND', q, z); lits = []
            for i in range(1, NO + 1):
                for w in range(n):
                    if h[w] > k + 1:
                        t = E.v('LANDi', q, z, i, w); E.iff_and(t, [D(q, i - 1, w), D(q, i, z)]); lits.append(t)
            E.iff_or(o, lits); LV[(q, z)] = o
        return LV[(q, z)]
    JV = {}
    def PHI(q, z, val):                    # literal: Φ_q(z) = val, via the join chain
        cov = L.covers_dn[q]; c = len(cov)
        if (q, z) not in JV:
            JV[(q, z)] = 1
            J = lambda m, v: E.v('J', q, z, m, v)
            for v in range(n): add([J(0, v)] if v == 0 else [-J(0, v)])
            for m in range(c):
                for v in range(n):
                    for w in range(n): add([-J(m, v), -f(cov[m], z, w), J(m + 1, jn[v][w])])
                for v in range(n):
                    for v2 in range(v + 1, n): add([-J(m + 1, v), -J(m + 1, v2)])
        return E.v('J', q, z, c, val)
    sel = {c: E.v('SEL', c) for c in COLS}
    onq = [q for q in range(n) if q != top and h[q] == k]
    lowz = [z for z in range(n) if h[z] <= k + 1]
    for c in COLS:
        s = sel[c]
        if c in ('PC', 'PF'):
            for q in onq:
                if c == 'PC':
                    for v in range(n):
                        if le[q][v] and v != q: add([-s, -r(k, q), -A(q, v)])
                for z in lowz: add([-s, -r(k, q), -LAND(q, z), -PHI(q, z, q)])
        elif c == 'CKox':
            for q in onq:
                for z in lowz:
                    for rr in range(n):
                        if le[rr][q] and h[rr] == k - 1:
                            add([-s, -r(k, q), -r(k - 1, rr), -LAND(q, z), -f(rr, z, q), r(k, z)])
        elif c in ('NDIPw', 'NDIPm'):
            for q in onq:
                for v in range(n):
                    if le[q][v] and v != q: add([-s, -r(k, q), -A(q, v)])
                for z in lowz:
                    for v in range(n):
                        if le[L.meet[z][v]][q]: add([-s, -r(k, q), -LAND(q, z), -PHI(q, top, v)])
                    if c == 'NDIPm': add([-s, -r(k, q), -LAND(q, z), -PHI(q, z, q)])
        elif c in ('CT0', 'CT0t', 'CT0m', 'CT1', 'CT2', 'CT2c', 'CT0c'):
            SG = lambda g: E.v('SG', c, g); SW = lambda w: E.v('SW', c, w); EW = lambda i, z: E.v('EW', c, i, z)
            ws = [w for w in range(n) if w != top and h[w] >= k + 2]
            add([-s] + [SG(g) for g in onq]); add([-s] + [SW(w) for w in ws])
            for i1 in range(len(onq)):
                for i2 in range(i1 + 1, len(onq)): add([-SG(onq[i1]), -SG(onq[i2])])
            for i1 in range(len(ws)):
                for i2 in range(i1 + 1, len(ws)): add([-SW(ws[i1]), -SW(ws[i2])])
            for g in onq:
                add([-SG(g), r(k, g)])
                for v in range(n):
                    if le[g][v]: add([-SG(g), -A(g, v)])
                for i in range(NO + 2): add([-SG(g), -D(g, i, g)])
                for w in ws:
                    if not le[g][w]: add([-SG(g), -SW(w)]); continue
                    if c != 'CT0m':
                        for v in range(n):
                            if not le[v][w]: add([-SG(g), -SW(w), -f(g, w, v)])
                    if c == 'CT0t':
                        for v in range(n):
                            if not le[v][w]: add([-SG(g), -SW(w), -f(g, top, v)])
                    if c == 'CT2':
                        for x in range(n):
                            for v in range(n):
                                if not le[v][w]: add([-SW(w), -r(k - 1, x), -f(x, top, v)])
                    if c in ('CT2c', 'CT0c'):
                        for x in L.covers_dn[g]:
                            for v in range(n):
                                if not le[v][w]: add([-SG(g), -SW(w), -f(x, top, v)])
                    if c in ('CT1', 'CT2', 'CT2c'):
                        for x in range(n):
                            if le[x][w]:
                                for v in range(n):
                                    if not le[v][w]: add([-SW(w), -r(k, x), -f(x, w, v)])
            for z in range(n):
                if z in ws: E.iff_and(EW(0, z), [SW(z)])
                else: add([-EW(0, z)])
            for i in range(NO + 1):
                for z in range(n):
                    lits = []
                    for v in range(n):
                        for g in onq:
                            o = E.v('EWs', c, i, v, g, z); E.iff_and(o, [EW(i, v), SG(g), f(g, v, z)]); lits.append(o)
                    E.iff_or(EW(i + 1, z), lits)
            for g in onq: add([-SG(g)] + [EW(i, g) for i in range(NO + 2)])
        elif c in ('NPC', 'NPC0', 'NPCa'):
            for q in onq:
                for v in range(n):
                    if le[q][v]: add([-s, -r(k, q), -A(q, v)])
                for z in lowz:
                    for v in range(n):
                        if le[L.meet[z][v]][q]: add([-s, -r(k, q), -LAND(q, z), -PHI(q, top, v)])
                if c == 'NPCa':
                    for i in range(NO + 1): add([-s, -r(k, q), -D(q, i, q)])
            for w in range(n):
                if w == top or h[w] < k + 2: continue
                lits = []
                for x in range(n):
                    if not le[x][w]: continue
                    for v in range(n):
                        if le[v][w]: continue
                        o = E.v('nhc', c, w, x, v); add([-o, r(k, x)]); add([-o, f(x, w, v)]); lits.append(o)
                    if c != 'NPC0' and h[x] == k:
                        for rr in L.covers_dn[x]:
                            for v in range(n):
                                if le[v][w]: continue
                                o = E.v('npt', c, w, x, rr, v); add([-o, r(k, x)]); add([-o, f(rr, top, v)]); lits.append(o)
                add([-s] + lits)
        elif c == 'CXw':
            xs = []
            for q in onq:
                for z in lowz:
                    if not le[q][z]: continue
                    for v in range(n):
                        if not le[q][v]: continue
                        o = E.v('CX', q, z, v); xs.append(o)
                        for l in (r(k, q), LAND(q, z), f(q, z, v), r(k, z)): add([-o, l])
            add([-s] + xs)
        elif c in ('CL', 'CLc', 'CLn'):
            SG = lambda g: E.v('SG', c, g)
            add([-s] + [SG(g) for g in onq])
            for g in onq:
                add([-SG(g), r(k, g)])
                for v in range(n):
                    if le[g][v]: add([-SG(g), -A(g, v)])
                for i in range(NO + 1): add([-SG(g), -D(g, i, g)])
                xs = [x for x in range(n) if le[g][x] and x != g and x != top and (c != 'CLc' or x in L.covers_up[g])]
                if c == 'CLn': add([-SG(g)] + [r(k, x) for x in xs])
                for z in lowz:
                    for x in xs: add([-SG(g), -LAND(g, z), -r(k, x), LAND(x, z)])
        elif c in ('LLF', 'LLFm'):
            xs = []
            for q in onq:
                for z in lowz:
                    if not (le[q][z] and z != q): continue
                    x = E.v('X', c, q, z); xs.append(x)
                    add([-x, r(k, q)]); add([-x, LAND(q, z)]); add([-x] + [-r(k - 1, rr) for rr in L.covers_dn[q]])
                    if c == 'LLF':
                        for v in range(n):
                            if not le[L.meet[z][v]][q]: add([-x, -PHI(q, top, v)])
            add([-s] + xs)
        elif c in ('LL', 'LLm', 'LLL', 'LLLm'):
            xs = []
            for q in onq:
                for z in lowz:
                    if not (le[q][z] and z != q) and not (NOQL and c in ('LLL', 'LLLm')): continue
                    x = E.v('X', c, q, z); xs.append(x)
                    if not NOQR: add([-x, r(k, q)])
                    if ANYD and c in ('LLL', 'LLLm'): add([-x] + [D(q, i, z) for i in range(NO + 1)])
                    else: add([-x, LAND(q, z)])
                    if c not in ('LLL', 'LLLm'): add([-x, -PHI(q, z, q)])
                    if LOC:                # local world: TK and a-height at q and its lower covers only
                        for X in ([v for v in range(n) if le[v][z]] if LOC3 else [v for v in range(n) if le[v][q]] if LOC2 else {'qcov': [q] + list(L.covers_dn[q]), 'q': [q], 'cov': list(L.covers_dn[q]), 'none': []}[LOCSET]):
                            gd = [-x] + ([-r(k, X)] if LOC3 else [])
                            for y in range(n):
                                if h[y] > k + 1:
                                    for v in range(n):
                                        if le[v][X]: add(gd + [-f(X, y, v)])
                            for g in range(n):
                                if h[g] > k + 1: add(gd + [-A(X, g)])
                    if c in ('LLL', 'LLLm'):          # a late lower cover with a lower cell at λ
                        ls = []
                        for rr in L.covers_dn[q]:
                            t = E.v('LT', q, z, rr); ls.append(t)
                            if not NOLATE: add([-t, -r(KL if KL else k - 1, rr)])
                            add([-t] + [f(rr, z, v) for v in range(n) if le[v][rr]])
                        add([-x] + ls)
                    if c in ('LL', 'LLL'):
                        for v in range(n):
                            if not le[L.meet[z][v]][q]: add([-x, -PHI(q, top, v)])
            add([-s] + xs)
        elif c in ('FB', 'FB2', 'PCf'):
            for q in onq:
                cov = L.covers_dn[q]
                if c == 'FB2' and len(cov) < 2: continue
                full = [-r(k - 1, rr) for rr in cov]
                if c in ('FB', 'FB2'): add([-s, -r(k, q)] + full)
                else:
                    for v in range(n):
                        if le[q][v] and v != q: add([-s, -r(k, q), -A(q, v)] + full)
                    for z in lowz: add([-s, -r(k, q), -LAND(q, z), -PHI(q, z, q)] + full)
        elif c in ('NCC', 'NCCm', 'SK', 'SKm', 'GS'):
            XQ = {}
            for q in onq:
                zs = []
                for z in lowz:
                    if not le[q][z] or z == q: continue
                    o = E.v('XZ', q, z); E.iff_and(o, [r(k, q), LAND(q, z), -r(k, z)]); zs.append(o)
                xq = E.v('XQ', q); E.iff_or(xq, zs); XQ[q] = xq
            def EG(c0, e0, mut):
                key = ('EGm' if mut else 'EG', c0, e0)
                if key in E.vars: return E.vars[key]
                o = E.v(*key); ds = []
                for z in lowz:
                    if not le[e0][z]: continue
                    t = E.v(key[0] + 'z', c0, e0, z)
                    E.iff_and(t, [LAND(c0, z)] if mut else [LAND(c0, z), -LAND(e0, z)]); ds.append(t)
                dz = E.v(key[0] + 'any', c0, e0); E.iff_or(dz, ds)
                E.iff_and(o, [XQ[c0], XQ[e0], dz]); return o
            if c in ('NCC', 'NCCm'):
                mut = c == 'NCCm'; SS = lambda q: E.v('SS', c, q)
                add([-s] + [SS(q) for q in onq])
                for q in onq:
                    add([-SS(q), XQ[q]])
                    outs, ins = [], []
                    for e in onq:
                        if e == q: continue
                        o = E.v('SE', c, q, e); add([-o, SS(e)]); add([-o, EG(q, e, mut)]); outs.append(o)
                        p = E.v('SP', c, q, e); add([-p, SS(e)]); add([-p, EG(e, q, mut)]); ins.append(p)
                    add([-SS(q)] + outs); add([-SS(q)] + ins)
            else:
                def GD(q):
                    key = ('GD', q)
                    if key in E.vars: return E.vars[key]
                    o = E.v(*key)
                    E.iff_or(o, [A(q, v) for v in range(n) if le[q][v]] + [D(q, i, q) for i in range(NO + 1)]); return o
                def SINK(q):
                    key = ('SINK', q)
                    if key in E.vars: return E.vars[key]
                    o = E.v(*key); E.iff_and(o, [XQ[q]] + [-EG(q, e, False) for e in onq if e != q]); return o
                if c == 'SK':
                    for q in onq: add([-s, -SINK(q), -GD(q)])
                elif c == 'GS':
                    ws = []
                    for q in onq:
                        for e in onq:
                            if e == q: continue
                            t = E.v('GSw', q, e); E.iff_and(t, [XQ[q], GD(q), EG(q, e, False)]); ws.append(t)
                    add([-s] + ws)
                else:
                    bs = []
                    for q in onq:
                        o = E.v('SKB', q); add([-o, SINK(q)]); add([-o, -GD(q)]); bs.append(o)
                    add([-s] + bs)
        elif c in ('CF', 'CFm'):
            xs = []
            for q in onq:
                for z in lowz:
                    x = E.v('X', c, q, z); xs.append(x)
                    add([-x, r(k, q)]); add([-x, LAND(q, z)]); add([-x, -PHI(q, z, q)])
                    if c == 'CF': add([-x, f(q, z, q)])
                    else: add([-x] + [A(q, v) for v in range(n) if le[q][v] and v != q])
            add([-s] + xs)
    line = []
    for c in COLS:
        ok = E.S.solve(assumptions=[sel[c]] + [-sel[d] for d in COLS if d != c])
        if not ok: T[c, 'unsat'] += 1; line.append(f'{c}:unsat'); continue
        F = E.decode(); Av, Bv, R = stagesOf(range(n), le, top, 0, F, K, L.height)
        if not LOC: assert top not in R[K] and all(h[z] <= K for z in R[K]) and any(h[z] > k for z in R[k]), 'world'
        if not NODF: assert not any(h[x] >= i and x != top and le[x][F[x][x]] for i in range(1, k) for x in R[i]), 'DF'
        def desc(p):
            out = [top]
            for _ in range(NO + 1): out.append(F[p][out[-1]])
            return out
        def lam(q): return next((z for z in desc(q) if h[z] <= k + 1), None)
        def phi(q, z):
            v = 0
            for rr in L.covers_dn[q]: v = jn[v][F[rr][z]]
            return v
        Q = [q for q in R[k] if q != top and h[q] == k]
        rises = lambda q: le[q][Av[q]] and Av[q] != q
        if c == 'PC': assert not any(rises(q) or (lam(q) is not None and phi(q, lam(q)) == q) for q in Q)
        if c == 'PF': assert not any(lam(q) is not None and phi(q, lam(q)) == q for q in Q)
        if c == 'CKox': assert not any(lam(q) is not None and lam(q) not in R[k] and F[rr][lam(q)] == q for q in Q for rr in R[k - 1] if h[rr] == k - 1 and le[rr][q])
        if c == 'CF': assert any(lam(q) is not None and F[q][lam(q)] == q and phi(q, lam(q)) != q for q in Q)
        if c == 'CFm': assert any(rises(q) and lam(q) is not None and phi(q, lam(q)) != q for q in Q)
        fb = lambda q: all(rr in R[k - 1] for rr in L.covers_dn[q])
        if c in ('LLL', 'LLLm'): assert any(lam(q) is not None and (NOQL or (le[q][lam(q)] and lam(q) != q)) and (c == 'LLLm' or le[L.meet[lam(q)][phi(q, top)]][q]) and any(rr not in R[k - 1] and le[F[rr][lam(q)]][rr] for rr in L.covers_dn[q]) for q in Q)
        if c in ('LL', 'LLm'): assert any(lam(q) is not None and le[q][lam(q)] and lam(q) != q and phi(q, lam(q)) != q and (c == 'LLm' or le[L.meet[lam(q)][phi(q, top)]][q]) for q in Q)
        if c in ('NDIPw', 'NDIPm'):
            for q in Q:
                assert not rises(q)
                l = lam(q); assert l is not None
                assert not le[L.meet[l][phi(q, top)]][q], 'dip'
                ds = desc(q)
                def Ex(x, y):
                    dx = desc(x); v = top
                    for j in range(len(dx) - 1):
                        if le[y][dx[j]]: v = L.meet[v][dx[j + 1]]
                    return v
                rows = [x for x in R[k] if le[q][x]]
                for y in range(n):
                    if h[y] < k + 2: continue
                    m = top
                    for x in rows: m = L.meet[m][Ex(x, y)]
                    assert not le[L.meet[m][phi(q, top)]][q], ('violator', q, y)
        if c in ('CT0', 'CT0t', 'CT0m', 'CT1', 'CT2', 'CT2c', 'CT0c'):
            good = lambda g: le[g][Av[g]] or g in desc(g)
            def wit():
                for g in Q:
                    if good(g): continue
                    for w in range(n):
                        if w == top or h[w] < k + 2 or not le[g][w]: continue
                        if c != 'CT0m' and not le[F[g][w]][w]: continue
                        if c == 'CT0t' and not le[F[g][top]][w]: continue
                        if c == 'CT2' and not all(le[F[x][top]][w] for x in R[k - 1]): continue
                        if c in ('CT2c', 'CT0c') and not all(le[F[x][top]][w] for x in L.covers_dn[g]): continue
                        if c in ('CT1', 'CT2', 'CT2c') and not all(le[F[x][w]][w] for x in R[k] if le[x][w]): continue
                        z = w
                        for _ in range(NO + 2):
                            if z == g: return (g, w)
                            z = F[g][z]
                        if z == g: return (g, w)
                return None
            wt = wit(); assert wt is not None, 'CT replay'; line.append(f'{c}wit={wt}')
        if c in ('NPC', 'NPC0', 'NPCa'):
            for q in Q:
                assert not le[q][Av[q]], 'rise'
                l = lam(q); assert l is not None and not le[L.meet[l][phi(q, top)]][q], 'dip'
                if c == 'NPCa': assert q not in desc(q)
            for w in range(n):
                if w == top or h[w] < k + 2: continue
                hc = all(le[F[x][w]][w] for x in R[k] if le[x][w])
                pt = all(le[F[rr][top]][w] for x in R[k] if le[x][w] and h[x] == k for rr in L.covers_dn[x])
                assert not (hc and (pt or c == 'NPC0')), ('cut', w)
        if c == 'CXw':
            assert any(lam(q) is not None and le[q][F[q][lam(q)]] and lam(q) in R[k] for q in Q), 'CX replay'
        if c in ('CL', 'CLc', 'CLn'):
            good = lambda g: le[g][Av[g]] or g in desc(g)
            def clq(g):
                if good(g): return False
                l = lam(g)
                ab = [x for x in R[k] if le[g][x] and x != g and (c != 'CLc' or x in L.covers_up[g])]
                if c == 'CLn' and not ab: return False
                return all(lam(x) == l for x in ab)
            wit = [g for g in Q if clq(g)]; assert wit, 'CL replay'; line.append(f'{c}wit={wit}')
        if c in ('LLF', 'LLFm'): assert any(lam(q) is not None and le[q][lam(q)] and lam(q) != q and not fb(q) and (c == 'LLFm' or le[L.meet[lam(q)][phi(q, top)]][q]) for q in Q)
        if c == 'FB': assert not any(fb(q) for q in Q)
        if c == 'FB2': assert not any(fb(q) for q in Q if len(L.covers_dn[q]) >= 2)
        if c == 'PCf': assert not any(fb(q) and (rises(q) or (lam(q) is not None and phi(q, lam(q)) == q)) for q in Q)
        if c in ('NCC', 'NCCm', 'SK', 'SKm', 'GS'):          # brute-force replay of the exit-up digraph
            good = lambda g: le[g][Av[g]] or g in desc(g)
            Xb = [q for q in Q if lam(q) is not None and lam(q) not in R[k] and le[q][lam(q)] and lam(q) != q]
            lm = {q: lam(q) for q in Xb}
            def edge(c0, e0, mut): return c0 != e0 and le[e0][lm[c0]] and (mut or lm[e0] != lm[c0])
            if c in ('NCC', 'NCCm'):
                mut = c == 'NCCm'; S = set(Xb)
                while True:
                    T2 = set(x for x in S if any(edge(x, e, mut) for e in S) and any(edge(p, x, mut) for p in S))
                    if T2 == S: break
                    S = T2
                assert S, 'NCC replay'; line.append(f'{c}S={sorted(S)}')
            else:
                sinks = [x for x in Xb if not any(edge(x, e, False) for e in Xb)]
                if c == 'GS': assert any(good(x) and any(edge(x, e, False) for e in Xb) for x in Xb), 'GS replay'
                elif c == 'SK': assert not any(good(x) for x in sinks), 'SK replay'
                else: assert any(not good(x) for x in sinks), 'SKm replay'
                line.append(f'{c}X={len(Xb)}sinks={sinks}')
        T[c, 'SAT'] += 1; line.append(f'{c}:SAT')
        models.append(dict(col=c, idx=idx, sets=L.S, F=F, k=k))
    print(f'  #{idx} n={n} H={L.height} ' + ' '.join(line) + f' {time.time() - t0:.0f}s', flush=True)
    E.S.delete()
print('TOTAL', dict(T), flush=True)
if models:
    json.dump(models, open('pc8_' + '_'.join(COLS[:2]) + '_' + '_'.join([str(k)] + rest[:5] + (['loc3'] if LOC3 else ['loc2'] if LOC2 else ['loc'] if LOC else ['nodf'] if NODF else []) + ([f'p{part[0]}'] if part else [])) + '.json', 'w'))
