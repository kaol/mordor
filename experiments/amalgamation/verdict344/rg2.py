"""§34.3z³⁴⁴ (verdict on brief run 37): independent encoding of ResGood(k) and CertAtomK(k).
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
Every model is replayed by brute force (Kleene iteration for a and b, stage sets by definition).
  python3 rg2.py k COLS CORPUS... [nodf] [part i n]"""
import sys, itertools, json, collections, time
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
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
        elif col in ('CK', 'CKb'):
            for q in range(n):
                if h[q] != k: continue
                desc(q)
                low = lambda i: v('low', q, i)
                for i in range(H + 1): iff_or(low(i), [v('E', q, i, z) for z in range(n) if h[z] <= k + 1])
                for i in range(H + 1):
                    for z in range(n):
                        if h[z] > k + 1: continue
                        for r in range(n):
                            if not le[r][q] or (col == 'CKb' and r != 0): continue
                            cl = [-s, -R(k, q), -R(k - 1, r), -v('E', q, i, z), -P(r, z, q)] + [P(r, z, w) for w in L.covers_up[q]]
                            if i > 0: cl.append(low(i - 1))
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
            if col in ('RG', 'RGo'): assert not any(good(g) for g in Rs[k] if g != top and h[g] >= k)
            if col in ('CK', 'CKb'):
                for q in Rs[k]:
                    if h[q] != k: continue
                    d = dsc(q); i = next((i for i, z in enumerate(d) if h[z] <= k + 1), None)
                    if i is None: continue
                    assert not any(F[r][d[i]] == q for r in Rs[k - 1] if le[r][q] and (col == 'CK' or r == 0))
            res[col] += (dict(sets=L.S, F=F, k=k),)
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
    tag = '_'.join([str(k)] + rest[:5] + (['nodf'] if NODF else []) + BR + ([f'p{part[0]}'] if part else []))
    json.dump(models, open(f'rg2_{tag}.json', 'w'))
