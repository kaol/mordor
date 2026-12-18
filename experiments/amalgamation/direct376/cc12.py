"""§34.3z³⁷⁶: cc12.py = cc11.py + column CYQ: a row q ON A CYCLE whose line λ_q is neither flat over ⊥ nor full.
Cycle certificate: Qs(q) selects q; every x ∈ S has an edge to some y ∈ S with Qs(y) or rank(y) < rank(x) (unary
ranks G(x, j) = rank(x) >= j), and Qs(q) forces rank(q) = max; following strictly decreasing ranks from q must end in
an edge into q, so q lies on a cycle inside S (and every cycle through q gives such ranks). SAT refutes FlatOrFull for
cycle rows. (CYN only put q in a successor-closed S, which need not put it on a cycle.)
§34.3z³⁷⁶: cc11.py = cc10.py + column CYR: a cycle S with no bridge r above any row q ∈ S (q ≤ r).
SAT refutes RowBridge.
§34.3z³⁷⁶: cc10.py = cc9.py + column CYN: a cycle S and some q ∈ S whose line λ_q is neither flat over ⊥ nor full
(F(⊥,λ) ≠ ⊥ and F(λ,⊤) ≠ ⊤). SAT refutes FlatOrFull (every cycle line is flat over ⊥ or full).
§34.3z³⁷⁶ (direct round, BridgeExtraction at k = 2): cc9.py = cc8.py + columns on the cycle set S (nonempty,
successor-closed set of height-k rows q < λ_q):
  CYL  no line λ_q (q ∈ S) is a bridge (F(⊥,λ) = ⊥ and F(λ,⊤) = ⊤)      SAT refutes LineBridge
  CYF  no line λ_q is full (F(λ,⊤) = ⊤)                                  SAT refutes LineFull
  CYZ  no line λ_q is flat over ⊥ (F(⊥,λ) = ⊥)                           SAT refutes LineFlat
  CYA  no bridge r (any height) lies below a line λ_q                     SAT refutes BridgeBelowLine
§34.3z³⁷⁵ (verdict on brief run 48): cc8.py = cc6.py + world flag BRm: no bridge of height >= m (no r with
h r >= m, F(⊥,r) = ⊥ and F(r,⊤) = ⊤). Used with TOj (⊤ ∉ R_j), TKj, HUj, BJ0 as the second encoding of the brief's
TopBandK(2) / StageC1⁺(2) / Bridge(2) runs (brief375/probes/ej375.py is the first). Column CY: SAT = the height-k rows
(q < λ_q, any stage) carry a cycle under the world flags.
§34.3z³⁶⁸: cc6.py = verdict367/cc5.py + world flag AB0 (a(⊥) ≠ ⊥: some y ≠ ⊥ with y ≤ F(⊥,y)).
§34.3z³⁶⁷: cc5.py = cc4.py + columns CYd (a cycle whose rows all lie above one atom, i.e. meet ≠ ⊥: SAT refutes
MaxDepth), CYb (a cycle S with no height-k bridge r ≤ λ_q for q ∈ S: SAT refutes CycleBridge) and CYm (mutant of CYb:
only height-(k+1) bridges forbidden). Bridge: F(⊥,r) = ⊥ and F(r,⊤) = ⊤.
§34.3z³⁶⁶: cc4.py = cc3.py + world flags THj / TLj (no r in R_j with h r >= k / h r <= k-1 and F(r,⊤) = ⊤);
BJ0: no r of height k with F(⊥,r) = ⊥ and F(r,⊤) = ⊤ (a height-k bridge; no stage).
§34.3z³⁶⁴: cc3.py = cc2.py + world flag TKj (HT on the STAGE R_j) and selector `only i,j,...`.
Stages encoded independently of ex5/ex7: pre(x,y) = OR_{w<=x} f(x,y,w) (one-hot); N(y,u) <= exists x<=u pre(x,y)
(b y <= u); Q(x,u) <= exists y>=u, u... post(x,y)=U(x,y,y) (u <= a x); R_{i+1} forced by R_i, a(R_i), b^-1(R_i)
(one-directional implications: a real model satisfies them exactly, so UNSAT is sound; SAT is replayed with exact
stages).
§34.3z³⁵⁶ (direct round): cc2.py, a SECOND, self-contained encoding of CycCover (independent of direct355/ex4.py).
Encoding: F one-hot f(x, y, w) with a down-set shadow U(x, y, v) <=> v <= F(x, y); monotonicity on covers of x and of y
via U. Descent of row x from top: one-hot d(x, i, v), d(x, i+1) = F(x, d(x, i)). First landing LAND(x, z): z = d(x, i),
h z <= k+1, and d(x, i-1) has height > k+1. Rows: height-k q with a first landing z > q. Edge c -> e: both rows,
e <= lambda_c, lambda_e != lambda_c. World (flags): HTj = for every x with h x <= j and y with h y >= k+2,
F(x, y) not <= x; 'none' = no world.
Columns (SAT = a model in which ...):
  CC   the rows carry a cycle (nonempty S, every point with a successor in S) AND for every s of height k-1 the edge
       relation on the rows above s is ACYCLIC, certified by a strict order B(s, a, b) (irreflexive, transitive,
       containing every edge above s)                                     SAT refutes CycCover
  CY   mutant: the rows carry a cycle (acyclicity certificate dropped)
  CCt  CC with the cycle required inside a single simple cycle through positions? no: CC + every point of S also has
       a predecessor in S (as in TightCycle.noClosedCycleK)
Every SAT model is replayed by brute force (monotonicity, descents, landings, edges, cycles, acyclicity above every s).
usage: python3 cc2.py k COLS WORLD CORPUS... [part i n]"""
import sys, json, time, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from pysat.solvers import Cadical153
from tight_probe import lattices
argv = sys.argv[1:]; k = int(argv[0]); COLS = argv[1].split(','); WORLD = argv[2]; rest = argv[3:]
part = None
if 'part' in rest:
    j = rest.index('part'); part = (int(rest[j + 1]), int(rest[j + 2])); rest = rest[:j] + rest[j + 3:]
ONLY = None
if 'only' in rest:
    j = rest.index('only'); ONLY = set(int(t) for t in rest[j + 1].split(',')); rest = rest[:j] + rest[j + 2:]
print('k', k, 'cols', COLS, 'world', WORLD, 'corpus', rest, 'part', part, '| SAT of CC refutes CycCover; CY = a cycle exists', flush=True)

def solve(L, col):
    n = L.n; le = L.le; h = L.rank; top = L.top; H = L.height
    ids = {}; S = Cadical153(); add = S.add_clause
    def v(*key):
        if key not in ids: ids[key] = len(ids) + 1
        return ids[key]
    def iff_or(o, ls): add([-o] + ls); [add([o, -l]) for l in ls]
    def iff_and(o, ls): add([o] + [-l for l in ls]); [add([-o, l]) for l in ls]
    f = lambda x, y, w: v('f', x, y, w); U = lambda x, y, w: v('U', x, y, w)
    for x in range(n):
        for y in range(n):
            add([f(x, y, w) for w in range(n)])
            for w in range(n):
                for w2 in range(w + 1, n): add([-f(x, y, w), -f(x, y, w2)])
            for u in range(n): iff_or(U(x, y, u), [f(x, y, w) for w in range(n) if le[u][w]])
    up = L.covers_up
    for x in range(n):
        for y in range(n):
            for u in range(n):
                for x2 in up[x]: add([-U(x, y, u), U(x2, y, u)])
                for y2 in up[y]: add([-U(x, y, u), U(x, y2, u)])
    WF = WORLD.split('+')
    if any(w[:2] in ('TK', 'TO', 'TH', 'TL') for w in WF):
        j = max(int(w[2:]) for w in WF if w[:2] in ('TK', 'TO', 'TH', 'TL'))
        pre = lambda x, y: v('pre', x, y)
        for x in range(n):
            for y in range(n): iff_or(pre(x, y), [f(x, y, w) for w in range(n) if le[w][x]])
        N = lambda y, u: v('N', y, u); Q = lambda x, u: v('Q', x, u)
        for y in range(n):
            for u in range(n):
                for x in range(n):
                    if le[x][u]: add([-pre(x, y), N(y, u)])
        for x in range(n):
            for u in range(n):
                for y in range(n):
                    if le[u][y]: add([-U(x, y, y), Q(x, u)])
        R = lambda i, w: v('R', i, w)
        add([R(0, 0)])
        for i in range(j):
            for w in range(n):
                add([-R(i, w), R(i + 1, w)])
                for w2 in L.covers_dn[w]: add([-R(i + 1, w), R(i + 1, w2)])
                for x in range(n): add([-R(i, x), -Q(x, w), R(i + 1, w)])
                for y in range(n):
                    if le[w][y]:
                        for u in range(n): add([-R(i, u), -N(y, u), R(i + 1, w)])
        for w0 in WF:
            jj = int(w0[2:])
            if w0[:2] == 'TO': add([-R(jj, top)])
            if w0[:2] in ('TH', 'TL'):
                for r in range(n):
                    if (h[r] >= k) == (w0[:2] == 'TH'): add([-R(jj, r), -f(r, top, top)])
            if w0[:2] == 'TK':
                for x in range(n):
                    for y in range(n):
                        if h[y] >= k + 2: add([-R(jj, x), -pre(x, y)])
    for w0 in WF:
        if w0[:2] == 'AB': add([U(0, y, y) for y in range(1, n)])
        if w0[:2] == 'BR':
            for r in range(n):
                if h[r] >= int(w0[2:]): add([-f(0, r, 0), -f(r, top, top)])
        if w0[:2] == 'BJ':
            for r in range(n):
                if h[r] == k: add([-f(0, r, 0), -f(r, top, top)])
        if w0[:2] == 'HU':
            jj = int(w0[2:])
            for x in range(n):
                if h[x] > jj: continue
                for y in range(n):
                    if h[y] >= k + 2 and le[x][y]:
                        for w in range(n):
                            if le[w][x]: add([-f(x, y, w)])
    if WF[0][:2] in ('TK', 'TO', 'HU', 'TH', 'TL', 'BJ', 'AB', 'BR'): pass
    elif WORLD.startswith('HT'):
        j = int(WORLD[2:])
        for x in range(n):
            if h[x] > j: continue
            for y in range(n):
                if h[y] >= k + 2:
                    for w in range(n):
                        if le[w][x]: add([-f(x, y, w)])
    else: assert WORLD == 'none'
    NI = H + 2; d = lambda x, i, u: v('d', x, i, u)
    rowsk = [q for q in range(n) if h[q] == k]
    lows = [z for z in range(n) if h[z] <= k + 1]
    def LAND(x, z): return v('LAND', x, z)
    for x in rowsk:
        add([d(x, 0, top)]); [add([-d(x, 0, u)]) for u in range(n) if u != top]
        for i in range(NI):
            for u in range(n):
                for w in range(n): add([-d(x, i, u), -f(x, u, w), d(x, i + 1, w)])
            for u in range(n):
                for w in range(u + 1, n): add([-d(x, i + 1, u), -d(x, i + 1, w)])
        for z in lows:
            ts = []
            for i in range(1, NI + 1):
                t = v('LT', x, z, i); ts.append(t)
                iff_and(t, [d(x, i, z)] + [-d(x, i - 1, u) for u in lows])
            iff_or(LAND(x, z), ts)
    X = {}
    for q in rowsk:
        X[q] = v('X', q); iff_or(X[q], [LAND(q, z) for z in lows if le[q][z] and z != q])
    def E(c, e):
        key = ('E', c, e)
        if key in ids: return ids[key]
        o = v(*key); ts = []
        for z in lows:
            if le[e][z]:
                t = v('Ez', c, e, z); iff_and(t, [LAND(c, z), -LAND(e, z)]); ts.append(t)
        oz = v('Eo', c, e); iff_or(oz, ts); iff_and(o, [X[c], X[e], oz]); return o
    Sm = lambda q: v('S', q)
    add([Sm(q) for q in rowsk])
    for q in rowsk:
        add([-Sm(q)] + [v('So', q, e) for e in rowsk if e != q])
        for e in rowsk:
            if e != q: iff_and(v('So', q, e), [Sm(e), E(q, e)])
        if col == 'CCt':
            add([-Sm(q)] + [v('Si', q, p) for p in rowsk if p != q])
            for p in rowsk:
                if p != q: iff_and(v('Si', q, p), [Sm(p), E(p, q)])
    if col == 'CYd':
        atoms = [a0 for a0 in range(n) if h[a0] == 1]
        add([v('At', a0) for a0 in atoms])
        for a0 in atoms:
            for q in rowsk:
                if not le[a0][q]: add([-v('At', a0), -Sm(q)])
    if col in ('CYb', 'CYm'):
        hb = k if col == 'CYb' else k + 1
        for q in rowsk:
            for z in lows:
                if not le[q][z] or z == q: continue
                for r in range(n):
                    if h[r] == hb and le[r][z]: add([-Sm(q), -LAND(q, z), -f(0, r, 0), -f(r, top, top)])
    if col == 'CYQ':
        Rr = len(rowsk); Qs = lambda q: v('Qs', q); G = lambda x, j: v('G', x, j)
        add([Qs(q) for q in rowsk])
        for x in rowsk:
            for j in range(1, Rr): add([-G(x, j + 1), G(x, j)])
        for q in rowsk:
            add([-Qs(q), Sm(q)]); add([-Qs(q), G(q, Rr)])
            for z in lows:
                if not le[q][z] or z == q: continue
                add([-Qs(q), -LAND(q, z), -f(0, z, 0)]); add([-Qs(q), -LAND(q, z), -f(z, top, top)])
        for x in rowsk:
            ts = []
            for y in rowsk:
                if y == x: continue
                lt = v('Lt', x, y); gs = []
                for j in range(1, Rr + 1):
                    g = v('Ltj', x, y, j); iff_and(g, [G(x, j), -G(y, j)]); gs.append(g)
                iff_or(lt, gs)
                ok = v('QorLt', x, y); iff_or(ok, [Qs(y), lt])
                t = v('Tq', x, y); iff_and(t, [Sm(y), E(x, y), ok]); ts.append(t)
            add([-Sm(x)] + ts)
    if col == 'CYR':
        for q in rowsk:
            for r in range(n):
                if le[q][r]: add([-Sm(q), -f(0, r, 0), -f(r, top, top)])
    if col == 'CYN':
        sel = []
        for q in rowsk:
            for z in lows:
                if not le[q][z] or z == q: continue
                t = v('Nsel', q, z); sel.append(t)
                add([-t, Sm(q)]); add([-t, LAND(q, z)]); add([-t, -f(0, z, 0)]); add([-t, -f(z, top, top)])
        add(sel)
    if col in ('CYL', 'CYF', 'CYZ', 'CYA'):
        for q in rowsk:
            for z in lows:
                if not le[q][z] or z == q: continue
                if col == 'CYL': add([-Sm(q), -LAND(q, z), -f(0, z, 0), -f(z, top, top)])
                if col == 'CYF': add([-Sm(q), -LAND(q, z), -f(z, top, top)])
                if col == 'CYZ': add([-Sm(q), -LAND(q, z), -f(0, z, 0)])
                if col == 'CYA':
                    for r in range(n):
                        if le[r][z]: add([-Sm(q), -LAND(q, z), -f(0, r, 0), -f(r, top, top)])
    if col in ('CC', 'CCt'):
        for s0 in range(n):
            if h[s0] != k - 1: continue
            A = [q for q in rowsk if le[s0][q]]
            B = lambda a, b: v('B', s0, a, b)
            for a in A:
                add([-B(a, a)])
                for b in A:
                    if a != b: add([-E(a, b), B(a, b)])
                    for c in A: add([-B(a, b), -B(b, c), B(a, c)])
    if not S.solve(): return None
    m = set(l for l in S.get_model() if l > 0)
    F = [[next(w for w in range(n) if ids[('f', x, y, w)] in m) for y in range(n)] for x in range(n)]
    return F

def replay(L, F, col):
    n = L.n; le = L.le; h = L.rank; top = L.top
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n): assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'monotone'
    WF = WORLD.split('+')
    if any(w[:2] in ('TK', 'TO', 'TH', 'TL') for w in WF):
        j = max(int(w[2:]) for w in WF if w[:2] in ('TK', 'TO', 'TH', 'TL'))
        def a(x):
            u = top
            while F[x][u] != u: u = F[x][u]
            return u
        def b(y):
            u = 0
            while F[u][y] != u: u = F[u][y]
            return u
        A = [a(x) for x in range(n)]; Bb = [b(y) for y in range(n)]
        Rs = [{0}]
        for _ in range(j):
            D = Rs[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if Bb[y] in D}
            Rs.append({w for w in range(n) if any(le[w][g] for g in gen)})
        for w0 in WF:
            jj = int(w0[2:])
            if w0[:2] == 'TK': assert all(not le[F[x][y]][x] for x in Rs[jj] for y in range(n) if h[y] >= k + 2), 'TK'
            if w0[:2] == 'TO': assert top not in Rs[jj], 'TO'
            if w0[:2] in ('TH', 'TL'): assert not any(F[r][top] == top for r in Rs[jj] if (h[r] >= k) == (w0[:2] == 'TH')), w0
    for w0 in WF:
        if w0[:2] == 'AB': assert any(le[y][F[0][y]] for y in range(1, n)), 'AB'
        if w0[:2] == 'BR': assert not any(h[r] >= int(w0[2:]) and F[0][r] == 0 and F[r][top] == top for r in range(n)), 'BR'
        if w0[:2] == 'BJ': assert not any(h[r] == k and F[0][r] == 0 and F[r][top] == top for r in range(n)), 'BJ'
        if w0[:2] == 'HU':
            assert all(not le[F[x][y]][x] for x in range(n) if h[x] <= int(w0[2:]) for y in range(n) if h[y] >= k + 2 and le[x][y]), 'HU'
    if WORLD.startswith('HT'):
        j = int(WORLD[2:])
        assert all(not le[F[x][y]][x] for x in range(n) if h[x] <= j for y in range(n) if h[y] >= k + 2), 'HT'
    def lam(x):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[x][u]
        return None
    Xs = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in Xs if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in Xs}
    def core(V):
        V = set(V)
        while True:
            T = {c for c in V if any(e in V for e in E[c])}
            if T == V: return V
            V = T
    assert core(Xs), 'cycle'
    if col == 'CYd': assert any(core([q for q in Xs if le[a0][q]]) for a0 in range(n) if h[a0] == 1), 'cycle above an atom'
    if col in ('CYb', 'CYm'):
        hb = k if col == 'CYb' else k + 1
        br = [r for r in range(n) if h[r] == hb and F[0][r] == 0 and F[r][top] == top]
        assert core([q for q in Xs if not any(le[r][lam(q)] for r in br)]), 'cycle with no bridge below its landings'
    isbr = lambda r: F[0][r] == 0 and F[r][top] == top
    okq = {'CYL': lambda q: not isbr(lam(q)), 'CYF': lambda q: F[lam(q)][top] != top, 'CYZ': lambda q: F[0][lam(q)] != 0,
           'CYA': lambda q: not any(le[r][lam(q)] and isbr(r) for r in range(n)),
           'CYR': lambda q: not any(le[q][r] and isbr(r) for r in range(n))}
    if col == 'CYQ':
        def onc(q):
            seen = set(); st = [q]
            while st:
                c = st.pop()
                for e in E[c]:
                    if e == q: return True
                    if e not in seen: seen.add(e); st.append(e)
            return False
        assert any(onc(q) and F[0][lam(q)] != 0 and F[lam(q)][top] != top for q in Xs), 'CYQ'
    if col == 'CYN':
        C = core(Xs); assert any(F[0][lam(q)] != 0 and F[lam(q)][top] != top for q in C), 'CYN'
    if col in okq: assert core([q for q in Xs if okq[col](q)]), col
    if col in ('CC', 'CCt'):
        for s0 in range(n):
            if h[s0] == k - 1: assert not core([q for q in Xs if le[s0][q]]), ('acyclic above', s0)
    return Xs, E

T = collections.Counter(); models = []
for idx, L in enumerate(lattices(rest)):
    if part and idx % part[1] != part[0]: continue
    if ONLY is not None and idx not in ONLY: continue
    if L.height <= k + 1: continue
    line = []; t0 = time.time()
    for col in COLS:
        F = solve(L, col)
        if F is None: T[col, 'unsat'] += 1; line.append(f'{col}:unsat'); continue
        Xs, E = replay(L, F, col); T[col, 'SAT'] += 1; line.append(f'{col}:SAT(rows={Xs})')
        models.append(dict(col=col, idx=idx, sets=L.S, F=F, k=k))
    print(f'  #{idx} n={L.n} H={L.height} ' + ' '.join(line) + f' {time.time() - t0:.0f}s', flush=True)
print('TOTAL', dict(T), flush=True)
if models: json.dump(models, open('cc12_' + '_'.join(COLS) + f'_{k}_{WORLD}_' + '_'.join(rest[:5]) + (f'_p{part[0]}' if part else '') + '.json', 'w'))
