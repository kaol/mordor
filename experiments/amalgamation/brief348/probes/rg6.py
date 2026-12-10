"""BRIEF RUN 39 copy (rg6.py) of direct347/rg5.py with columns (each SAT = a model of W(k) ∧ DiagFree(k) in which ...):
  NDIP  no on-time q (q ∈ R_k, h q = k, q ≠ ⊤) has q ≤ a q, and none has a dip: first landing λ (index i ≥ 1) with
        λ ⊓ Φ_q(⊤) ≤ q.            SAT refutes SelfDip, the normal form of O2 on L (no violator at any q; replayed by brute force)
  NCW   NDIP and no CUT w: w ≠ ⊤, h w ≥ k+2, F(x, w) ≤ w for every x ∈ R_k ∩ ↓w (StageSub), and the restricted stage
        R_k^{F⊓w} has an element of height ≥ k+1.   SAT = the no-cut base world has a model; refutes "Dip ∨ Cut"
  NCP   NCW and no on-time q with Φ_q(λ_q) = q (PhiCert witness).   SAT refutes NoCutPhiCert (the lead's open step)
  NCPm  mutant: NCW and no on-time q with FULL base (all lower covers in R_{k-1}) and Φ_q(λ_q) = q (PhiCertB relative)
Origin below.
§34.3z³⁴⁷ (direct round): rg3.py + columns LL, LLm (second encoding of LateCover). Earlier header follows.
§34.3z³⁴⁵ (direct round; copy of verdict344/rg2.py + BaseRow columns). Origin: §34.3z³⁴⁴: independent encoding of ResGood(k) and CertAtomK(k).
Written from the Lean statements (DiagBackGood.lean), not from the brief's resgood.py.
ORDER encoding (not one-hot): P(x,y,u) ⟺ u ≤ F(x,y); each P(x,y,·) a principal ideal (down-closed, join-closed);
monotone in x and y.  a(x): Q(x,u) ⟺ u ≤ a(x) ⟺ ∃ y ≥ u post-fixed (y ≤ F(x,y)).  b(y): N(y,u) ⟺ b(y) ≤ u ⟺
∃ x ≤ u pre-fixed (F(x,y) ≤ x).  R_0 = {⊥}; R_{k+1}(w) ⟺ R_k(w) ∨ ∃x (R_k(x) ∧ Q(x,w)) ∨ ∃ y ≥ w, ∃ v (R_k(v) ∧ N(y,v)).
Descents of candidate rows order-encoded: D(g,0,·) = everything; D(g,i+1,u) ⟺ ∃ v (E(g,i,v) ∧ P(g,v,u)), E = exact value.
World W(k): ⊤ ∉ R_{k+1}; R_{k+1} tight (h ≤ k+1); R_k non-tight; DiagFree(k) unless 'nodf'.
Columns (each SAT = a model of W(k) in which ...):
  vac  W(k) alone (hypothesis models)
  RG   no g ∈ R_k, g ≠ ⊤, h(g) ≥ k is good (g ≤ a g or descent meets g)   SAT refutes ResGood(k)
  RGo  mutant: as RG, but R_{k+1} only needs h ≤ k+2 (tightness offset)    SAT = offset world has no good element
  CK   no (q ∈ R_k, h q = k; r ∈ R_{k-1}, r ≤ q; λ_k(q)) with F(r, λ_k q) = q   SAT refutes CertAtomK(k)
  CKb  mutant: CK with r = ⊥ only
  CKm  CK with r maximal in R_{k-1} ∩ ↓q                            SAT refutes "some maximal row certifies"
  CKo  CK with h(r) = k - 1                                         SAT refutes "an on-time row certifies"
  CKx  CK with λ_k q ∉ R_k                                          SAT refutes "an exiting landing certifies"
  CKl  no q ∈ R_k, h q = k, with q = b(λ_k q)  (no row r)           SAT refutes "q is the least fixed point of F(·, λ_k q)"
  CKmox CK with r maximal, on time and λ_k q ∉ R_k at once
  CKA  no q (h q = k, in R_k, landing at height ≤ k+1) such that some on-time r ≤ q is in R_{k-1} and EVERY on-time
       r ≤ q in R_{k-1} has F(r, λ_k q) = q                         SAT refutes "all on-time rows below q certify"
  DGC  some on-time r ∈ R_{k-1} whose row descent from ⊤ meets r certifies NO q (q ∈ R_k, h q = k, r < q,
       F(r, λ_k q) = q)                                              SAT refutes DGC ("descent-good rows certify")
  DGCp mutant: DGC with "descent-good" weakened to "pre-diagonal" (F(r, r) ≤ r)
  EDG  no on-time r ∈ R_{k-1} is descent-good                       SAT refutes EDG (existence)
  CKlr CKl with additionally F(r, λ_k q) = q for some r ∈ R_{k-1}, r ≤ q   SAT refutes CKl ∧ CK jointly
  LL   some on-time q ∈ R_k with first landing λ (= λ_k q) above q, λ ⊓ Φ_q(⊤) ≤ q and Φ_q(λ) < q
       (Φ_q(y) = ⨆_{r ⋖ q} F(r, y); "Φ_q(⊤) ≤ v" guessed by an element v; "Φ_q(λ) < q" by a lower cover r' of q
       above every F(r, λ))                                          SAT refutes LateCover
  LLm  mutant: LL without λ ⊓ Φ_q(⊤) ≤ q
Every model is replayed by brute force (Kleene iteration for a and b, stage sets by definition).
  python3 rg2.py k COLS CORPUS... [nodf] [part i n]"""
import sys, itertools, json, collections, time
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation'); sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from pysat.solvers import Cadical153
from tight_probe import lattices
argv = sys.argv[1:]; k = int(argv[0]); COLS = argv[1].split(','); rest = argv[2:]
NODF = 'nodf' in rest; BR = [a for a in rest if a in ('r1T', 'r1n')]; rest = [a for a in rest if a not in ('nodf', 'r1T', 'r1n')]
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
        add([-R(k + 1, top)])
        for z in range(n):
            if h[z] > k + 2: add([-R(k + 1, z)])
            elif h[z] == k + 2: add([-stT, -R(k + 1, z)])
        add([R(k, z) for z in range(n) if h[z] > k])
        if 'r1T' in BR:
            for z in range(n):
                if h[z] > 1: add([-R(1, z)])
        if 'r1n' in BR: add([R(1, z) for z in range(n) if h[z] > 1])
        if not NODF:
            for i in range(1, k):
                for r in range(n):
                    if h[r] >= i: add([-R(i, r), -P(r, r, r)])
    sels = {}
    world()
    for col in COLS:
        s = v('sel', col); sels[col] = s
        if col in ('RGo', 'vac'): continue
        if col == 'RG':
            for g in range(n):
                if g == top or h[g] < k: continue
                desc(g)
                add([-s, -R(k, g), -Q(g, g)])
                for i in range(H + 1): add([-s, -R(k, g), -v('E', g, i, g)])
        elif col in ('DGC', 'DGCp'):
            ch = [r for r in range(n) if h[r] == k - 1]
            X = lambda r: v('X', col, r)
            add([-s] + [X(r) for r in ch])
            for r in ch:
                add([-X(r), R(k - 1, r)])
                if col == 'DGC':
                    desc(r); add([-X(r)] + [v('E', r, i, r) for i in range(H + 1)])

                if col == 'DGCp':
                    for u in range(n):
                        if not le[u][r]: add([-X(r), -P(r, r, u)])
                for q in range(n):
                    if h[q] != k or not le[r][q]: continue
                    desc(q)
                    if ('lowd', q) not in pool:
                        pool[('lowd', q)] = 0
                        for i in range(H + 1): iff_or(v('low', q, i), [v('E', q, i, z) for z in range(n) if h[z] <= k + 1])
                    for i in range(H + 1):
                        for z in range(n):
                            if h[z] > k + 1: continue
                            cl = [-X(r), -R(k, q), -v('E', q, i, z), -P(r, z, q)] + [P(r, z, w) for w in L.covers_up[q]]
                            if i > 0: cl.append(v('low', q, i - 1))
                            add(cl)
        elif col in ('LL', 'LLm'):
            xs = []
            for q in range(n):
                if h[q] != k or q == top: continue
                cov = L.covers_dn[q]
                desc(q)
                if ('lowd', q) not in pool:
                    pool[('lowd', q)] = 0
                    for i in range(H + 1): iff_or(v('low', q, i), [v('E', q, i, z) for z in range(n) if h[z] <= k + 1])
                for i in range(1, H + 1):
                    for z in range(n):
                        if h[z] != k + 1 or not le[q][z]: continue
                        x = v('LX', col, q, i, z); xs.append(x)
                        add([-x, R(k, q)]); add([-x, v('E', q, i, z)]); add([-x, -v('low', q, i - 1)])
                        ys = []
                        for r2 in cov:
                            y = v('LY', col, q, z, r2); ys.append(y)
                            for r in cov:
                                for u in range(n):
                                    if not le[u][r2]: add([-y, -P(r, z, u)])
                        add([-x] + ys)
                        if col == 'LL':
                            gs = []
                            for w in range(n):
                                if not le[L.meet[z][w]][q]: continue
                                g = v('LG', q, w); gs.append(g)
                                for r in cov:
                                    for u in range(n):
                                        if not le[u][w]: add([-g, -P(r, top, u)])
                            add([-x] + gs)
            add([-s] + xs)
        elif col in ('NDIP', 'NCW', 'NCP', 'NCPm'):
            ons = [q for q in range(n) if h[q] == k and q != top]
            for q in ons:
                cov = L.covers_dn[q]; desc(q)
                if ('lowd', q) not in pool:
                    pool[('lowd', q)] = 0
                    for i in range(H + 1): iff_or(v('low', q, i), [v('E', q, i, z) for z in range(n) if h[z] <= k + 1])
                add([-s, -R(k, q), -Q(q, q)])
                for wp in range(n):
                    if ('phiLE', q, wp) in pool: continue
                    add([v('phiLE', q, wp)] + [P(r, top, u) for r in cov for u in range(n) if not le[u][wp]])
                for i in range(1, H + 1):
                    for z in range(n):
                        if h[z] > k + 1: continue
                        base = [-s, -R(k, q), -v('E', q, i, z), v('low', q, i - 1)]
                        for wp in range(n):
                            if le[L.meet[z][wp]][q]: add(base + [-v('phiLE', q, wp)])
                        if col in ('NCP', 'NCPm'):
                            AL = lambda t: v('AL', q, z, t)
                            for t in [q] + list(cov):
                                if ('ALd', q, z, t) not in pool:
                                    pool[('ALd', q, z, t)] = 0
                                    iff_and(AL(t), [-P(r, z, u) for r in cov for u in range(n) if not le[u][t]])
                            cl = base + [-AL(q)] + [AL(r2) for r2 in cov]
                            if col == 'NCPm': cl += [-R(k - 1, r) for r in cov]
                            add(cl)
            if col != 'NDIP':
                for w in range(n):
                    if w == top or h[w] < k + 2: continue
                    dn = [x for x in range(n) if le[x][w]]
                    if ('cutd', w) not in pool:
                        pool[('cutd', w)] = 0
                        hc = v('hc', w); ts = []
                        for x in dn:
                            for u in range(n):
                                if le[u][w]: continue
                                t = v('hcT', w, x, u); add([-t, R(k, x)]); add([-t, P(x, w, u)]); ts.append(t)
                        add([hc] + ts)
                        Rw = lambda i, z: v('Rw', w, i, z); Qw = lambda x, z: v('Qw', w, x, z); Nw = lambda y, u: v('Nw', w, y, u)
                        for x in dn:
                            for y in dn:
                                for z in dn:
                                    if le[z][y]: add([Qw(x, z), -P(x, y, y)])
                                add([v('prew', w, x, y)] + [P(x, y, u) for u in dn if not le[u][x]])
                        for y in dn:
                            for u in dn:
                                for x in dn:
                                    if le[x][u]: add([Nw(y, u), -v('prew', w, x, y)])
                        add([Rw(0, 0)])
                        for i in range(k):
                            for y in dn:
                                for u in dn: add([v('binw', w, i, y), -Rw(i, u), -Nw(y, u)])
                            for z in dn:
                                add([Rw(i + 1, z), -Rw(i, z)])
                                for x in dn: add([Rw(i + 1, z), -Rw(i, x), -Qw(x, z)])
                                for y in dn:
                                    if le[z][y]: add([Rw(i + 1, z), -v('binw', w, i, y)])
                        nt = v('ntw', w)
                        for z in dn:
                            if h[z] >= k + 1: add([nt, -Rw(k, z)])
                    add([-s, -v('hc', w), -v('ntw', w)])
        elif col == 'EDG':
            for r in range(n):
                if h[r] != k - 1: continue
                desc(r)
                for i in range(H + 1): add([-s, -R(k - 1, r), -v('E', r, i, r)])
        elif col in ('CK', 'CKb', 'CKm', 'CKo', 'CKx', 'CKl', 'CKlr', 'CKmox', 'CKA'):
            for q in range(n):
                if h[q] != k: continue
                desc(q)
                low = lambda i: v('low', q, i)
                if ('low', q, 0) not in pool or ('lowd', q) not in pool:
                    pool[('lowd', q)] = 0
                    for i in range(H + 1): iff_or(low(i), [v('E', q, i, z) for z in range(n) if h[z] <= k + 1])
                for i in range(H + 1):
                    for z in range(n):
                        if h[z] > k + 1: continue
                        base = [-s, -R(k, q), -v('E', q, i, z)] + ([low(i - 1)] if i > 0 else [])
                        bq = [-N(z, q)] + [N(z, w) for w in L.covers_dn[q]]     # clause part: ¬(b z = q)
                        if col == 'CKl': add(base + bq); continue
                        if col == 'CKA':
                            on = [r for r in range(n) if le[r][q] and h[r] == k - 1]
                            if not on: continue
                            e = v('eA', q)
                            for r in on: add([e, -R(k - 1, r)])
                            cl = base + [-e]
                            for r in on:
                                t = v('tA', q, i, z, r); add([-t, R(k - 1, r)]); add([-t, -P(r, z, q)] + [P(r, z, w) for w in L.covers_up[q]])
                                cl.append(t)
                            add(cl); continue
                        for r in range(n):
                            if not le[r][q] or (col == 'CKb' and r != 0) or (col in ('CKo', 'CKmox') and h[r] != k - 1): continue
                            cl = base + [-R(k - 1, r), -P(r, z, q)] + [P(r, z, w) for w in L.covers_up[q]]
                            if col in ('CKm', 'CKmox'): cl += [R(k - 1, r2) for r2 in range(n) if r2 != r and le[r][r2] and le[r2][q]]
                            if col in ('CKx', 'CKmox'): cl += [R(k, z)]
                            if col == 'CKlr': cl += bq
                            add(cl)
    res = {}
    for col in COLS:
        cs = {'RGo': 'RG', 'vac': None}.get(col, col)
        asm = ([sels[cs]] if cs else []) + [-sels[c] for c in sels if c != cs] + ([] if col == 'RGo' else [stT])
        t0 = time.time(); sat = S.solve(assumptions=asm)
        res[col] = (sat, round(time.time() - t0, 1))
        if sat:
            m = set(l for l in S.get_model() if l > 0)
            F = [[max((u for u in range(n) if P(x, y, u) in m), key=lambda u: h[u]) for y in range(n)] for x in range(n)]
            for x in range(n):
                for y in range(n): assert all((P(x, y, u) in m) == le[u][F[x][y]] for u in range(n)), 'not principal'
            A, B, Rs, dsc, good = replay(L, F)
            for i in range(k + 2):
                assert Rs[i] == {w for w in range(n) if R(i, w) in m}, ('stage mismatch', i)
            assert top not in Rs[k + 1] and all(h[z] <= k + 1 + (col == 'RGo') for z in Rs[k + 1]) and any(h[z] > k for z in Rs[k])
            if 'r1T' in BR: assert all(h[z] <= 1 for z in Rs[1])
            if 'r1n' in BR: assert any(h[z] > 1 for z in Rs[1])
            if not NODF: assert not any(h[r] >= i and le[r][F[r][r]] for i in range(1, k) for r in Rs[i])
            if col in ('LL', 'LLm'):
                def phi(q, y):
                    out = 0
                    for r in L.covers_dn[q]: out = L.join[out][F[r][y]]
                    return out
                def lam(q):
                    d = dsc(q) if callable(dsc) else dsc[q]
                    return next((z for z in d if h[z] <= k + 1), None)
                ok = False
                for q in Rs[k]:
                    if h[q] != k or q == top: continue
                    l = lam(q)
                    if l is None or not le[q][l] or l == q: continue
                    if phi(q, l) == q or not le[phi(q, l)][q]: continue
                    if col == 'LL' and not le[L.meet[l][phi(q, top)]][q]: continue
                    ok = True
                assert ok, 'LL replay'
            if col in ('NDIP', 'NCW', 'NCP', 'NCPm'):
                from bf import C as _C
                c = _C(L.S, F, k, L)
                assert c.world() and c.diagfree()
                on = c.ontime()
                assert not any(c.aGood(q) or c.dip(q) for q in on), 'dip replay'
                assert not any(c.violator(q) for q in on), 'violator replay'
                if col != 'NDIP':
                    for w in range(n):
                        if w == top or h[w] < k + 2: continue
                        hcut = all(le[F[x][w]][w] for x in Rs[k] if le[x][w])
                        dom = [x for x in range(n) if le[x][w]]
                        Gl = [[L.meet[F[x][y]][w] if (le[x][w] and le[y][w]) else 0 for y in range(n)] for x in range(n)]
                        Rw_ = c.stages(Gl, dom, w, c.bot, k)
                        assert not (hcut and any(h[z] >= k + 1 for z in Rw_[k])), 'cut replay'
                if col in ('NCP', 'NCPm'):
                    for q in on:
                        lam = c.land(q)[1]
                        if lam is None: continue
                        if col == 'NCPm' and not c.full(q): continue
                        assert c.Phi(q, lam) != q, 'phicert replay'
                res[col] += ({'witness': 'replayed'},)
            if col in ('RG', 'RGo'): assert not any(good(g) for g in Rs[k] if g != top and h[g] >= k)
            if col in ('CK', 'CKb', 'CKm', 'CKo', 'CKx', 'CKl', 'CKlr', 'CKmox', 'CKA'):
                for q in Rs[k]:
                    if h[q] != k: continue
                    d = dsc(q); i = next((i for i, z in enumerate(d) if h[z] <= k + 1), None)
                    if i is None: continue
                    lam = d[i]
                    def okr(r):
                        if col == 'CKb' and r != 0: return False
                        if col in ('CKo', 'CKmox') and h[r] != k - 1: return False
                        if col in ('CKm', 'CKmox') and any(r2 != r and le[r][r2] and le[r2][q] for r2 in Rs[k - 1]): return False
                        if col in ('CKx', 'CKmox') and lam in Rs[k]: return False
                        if col == 'CKlr' and B[lam] != q: return False
                        return True
                    if col == 'CKl': assert B[lam] != q
                    elif col == 'CKA':
                        on = [r for r in Rs[k - 1] if le[r][q] and h[r] == k - 1]
                        assert not (on and all(F[r][lam] == q for r in on))
                    else: assert not any(F[r][lam] == q for r in Rs[k - 1] if le[r][q] and okr(r))
            if col in ('DGC', 'DGCp', 'EDG'):
                def lamk(q):
                    d = dsc(q); return next((z for z in d if h[z] <= k + 1), None)
                def certifies(r):
                    return any(h[q] == k and le[r][q] and lamk(q) is not None and F[r][lamk(q)] == q for q in Rs[k])
                on = [r for r in Rs[k - 1] if h[r] == k - 1]
                if col == 'EDG': assert not any(r in dsc(r) for r in on)
                elif col == 'DGC': assert any(r in dsc(r) and not certifies(r) for r in on)
                else: assert any(le[F[r][r]][r] and not certifies(r) for r in on)
            res[col] = res[col][:2] + (dict(sets=L.S, F=F, k=k),)
    S.delete()
    return res, ()

T = collections.Counter(); models = []
for idx, L in enumerate(lattices(rest)):
    if part and idx % part[1] != part[0]: continue
    t0 = time.time(); r = run(L)
    if r is None: print(f'  #{idx} n={L.n} H={L.height} skip', flush=True); continue
    res, _ = r
    line = ' '.join(f"{c}:{'SAT' if x[0] else 'unsat'}({x[1]}s)" for c, x in res.items())
    print(f'  #{idx} n={L.n} H={L.height} {line}', flush=True)
    for c, x in res.items():
        T[c, 'SAT' if x[0] else 'unsat'] += 1
        if x[0]: models.append(dict(col=c, idx=idx, **x[2]))
print('TOTAL', dict(T), flush=True)
if models:
    tag = '_'.join([COLS[1] if len(COLS) > 1 else COLS[0], str(k)] + rest[:5] + (['nodf'] if NODF else []) + BR + ([f'p{part[0]}'] if part else []))
    json.dump(models, open(f'rg5_{tag}.json', 'w'))
