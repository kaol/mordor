"""§34.3z³⁴⁷: exact test of PreDiagStage, no world (any monotone F on L).
  PD   SAT = some r with F(r, r) ≤ r and r ∉ R_{h(r)}                        refutes PreDiagStage
  PDm  mutant: SAT = some r with F(r, r) ≤ r and r ∉ R_{h(r) − 1} (h r ≥ 1)
  PDu  SAT = some r ⋖ q with r ≤ z, F(r, z) ≤ r, h(z) = h(r) + 2, q < z, z on row q's descent, r ∉ R_{h(r)}
       (the late-cell shape of LateCover, without world)                     refutes LateCell
Models replayed by brute force (direct345/ivl.stagesOf).
  python3 pd.py COLS CORPUS... [part i n]"""
import sys, time, collections
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation'); sys.path.insert(0, '../direct345')
from amalg_sat import Enc
from tight_probe import lattices
from ivl import stagesOf
argv = sys.argv[1:]; COLS = argv[0].split(','); rest = argv[1:]; part = None
if 'part' in rest:
    j = rest.index('part'); part = (int(rest[j + 1]), int(rest[j + 2])); rest = rest[:j] + rest[j + 3:]
print('cols', COLS, 'corpus', rest, 'part', part, flush=True)
T = collections.Counter()
for idx, L in enumerate(lattices(rest)):
    if part and idx % part[1] != part[0]: continue
    n = L.n; le = L.le; h = L.rank; top = L.top; NO = L.height + 1; t0 = time.time()
    K = L.height; E = Enc(L, K); f = lambda a, b, u: E.v('f', a, b, u); r = lambda i, z: E.v('r', i, z); add = E.S.add_clause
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
    sel = {c: E.v('SEL', c) for c in COLS}
    for c in COLS:
        xs = []
        if c in ('PD', 'PDm'):
            for x in range(n):
                st = h[x] - (c == 'PDm')
                if st < 0 or x == top: continue
                v = E.v('X', c, x); xs.append(v)
                add([-v, -r(st, x)]); add([-v] + [f(x, x, u) for u in range(n) if le[u][x]])
        elif c == 'PDu':
            for q in range(n):
                for z in L.covers_up[q]:
                    for x in L.covers_dn[q]:
                        v = E.v('X', c, q, z, x); xs.append(v)
                        add([-v, -r(h[x], x)]); add([-v] + [f(x, z, u) for u in range(n) if le[u][x]])
                        add([-v] + [D(q, i, z) for i in range(NO + 1)])
        add([-sel[c]] + xs)
    line = []
    for c in COLS:
        ok = E.S.solve(assumptions=[sel[c]] + [-sel[d] for d in COLS if d != c])
        if not ok: T[c, 'unsat'] += 1; line.append(f'{c}:unsat'); continue
        F = E.decode(); Av, Bv, R = stagesOf(range(n), le, top, 0, F, K, L.height)
        def desc(p):
            out = [top]
            for _ in range(NO + 1): out.append(F[p][out[-1]])
            return out
        if c == 'PD': assert any(le[F[x][x]][x] and x not in R[h[x]] for x in range(n) if x != top)
        if c == 'PDm': assert any(le[F[x][x]][x] and x not in R[h[x] - 1] for x in range(n) if x != top and h[x] >= 1)
        if c == 'PDu': assert any(le[F[x][z]][x] and x not in R[h[x]] and z in desc(q) for q in range(n) for z in L.covers_up[q] for x in L.covers_dn[q])
        T[c, 'SAT'] += 1; line.append(f'{c}:SAT')
    print(f'  #{idx} n={n} H={L.height} ' + ' '.join(line) + f' {time.time() - t0:.0f}s', flush=True)
    E.S.delete()
print('TOTAL', dict(T), flush=True)
