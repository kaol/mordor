"""§34.3z³⁴⁶ (verdict on brief run 38): second encoding of PhiCert, CKox, CellFix (+ mutants).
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
Every SAT model is replayed by brute force (direct345/ivl.stagesOf: Kleene a, b; stages by definition).
  python3 pc2.py k COLS CORPUS... [nodf] [part i n]"""
import sys, collections, json, time
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
from amalg_sat import Enc
from tight_probe import lattices
from ivl import stagesOf
argv = sys.argv[1:]; k = int(argv[0]); COLS = argv[1].split(','); rest = argv[2:]
NODF = 'nodf' in rest; rest = [a for a in rest if a != 'nodf']; part = None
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
        assert top not in R[K] and all(h[z] <= K for z in R[K]) and any(h[z] > k for z in R[k]), 'world'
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
        T[c, 'SAT'] += 1; line.append(f'{c}:SAT')
        models.append(dict(col=c, idx=idx, sets=L.S, F=F, k=k))
    print(f'  #{idx} n={n} H={L.height} ' + ' '.join(line) + f' {time.time() - t0:.0f}s', flush=True)
    E.S.delete()
print('TOTAL', dict(T), flush=True)
if models:
    json.dump(models, open('pc2_' + '_'.join([str(k)] + rest[:5] + (['nodf'] if NODF else []) + ([f'p{part[0]}'] if part else [])) + '.json', 'w'))
