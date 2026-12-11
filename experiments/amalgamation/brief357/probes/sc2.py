"""Brief run 42 sc2.py = sc.py + column MCc: SAT = a CHORDLESS simple cycle with HT at its meet (no world);
mutants MC (chords allowed; refuted, cex/b42_meetcycle_k2_h8_w8.json) and MCm.
Brief run 42 (sc.py = cc2.py + SIMPLE-CYCLE columns). Encoding of cc2 unchanged (one-hot F, down-set shadow U,
descents d, first landing LAND, rows = height-k q with a first landing z > q, edge c -> e iff e <= lam_c and
lam_e != lam_c; WORLD HTj = no x with h x <= j has F(x,y) <= x at h y >= k+2; 'none' = no world).
NEW: a simple cycle is encoded by positions p = 0..M-1 (M = min(#rows, 10)): P(p,q) one row per used position, used
positions a prefix of length >= 3, each row at most once, consecutive used positions joined by an edge, last used
position -> position 0 by an edge. In(q) = q sits on the cycle. meet = the lattice meet of the cycle's rows
(lb(t) = t <= every row on the cycle; meet(t) = lb(t) and no upper cover of t is lb).
Columns (SAT = a model in which ...):
  SCC   a simple cycle with NO common lower element of height k-1          SAT refutes SimpleCycleCover
  SCCm  mutant (refuted relative, NCCn of ex4): a closed set S (every member has a successor in S) with no common
        lower element of height k-1
  MC    a simple cycle with HT at its meet (F(meet, y) not <= meet for every y of height >= k+2)   SAT refutes MeetCycle
        (run with WORLD = none: the ONLY HT assumed is at the meet)
  MCm   mutant (closed-set relative): a closed set S with HT at the meet of S
  MCp   mutant: closed S with successor AND predecessor in S (TightCycle.noClosedCycleK's form with the height of s
        dropped), HT at the meet of S
  MC4   MC with cycle length >= 4 (the triangle case is Lean: noTriangleK_core)
Every SAT model is replayed by brute force: monotonicity, world, landings, edges, the cycle read off the model is
checked to be a simple directed cycle, and the column's property is recomputed from the lattice.
usage: python3 sc.py k COLS WORLD CORPUS... [part i n]"""
_OLD = """§34.3z³⁵⁶ (direct round): cc2.py, a SECOND, self-contained encoding of CycCover (independent of direct355/ex4.py).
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
print('k', k, 'cols', COLS, 'world', WORLD, 'corpus', rest, 'part', part, '| SAT of MCc refutes ChordlessMeetCycle; SAT of MC = chorded cycle with HT at meet (refuted relative); MCm = closed-set mutant', flush=True)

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
    if WORLD.startswith('HT'):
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
        if col in ('CCt', 'MCp'):
            add([-Sm(q)] + [v('Si', q, p) for p in rowsk if p != q])
            for p in rowsk:
                if p != q: iff_and(v('Si', q, p), [Sm(p), E(p, q)])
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
    lows = [t for t in range(n) if h[t] == k - 1]
    HTv = lambda t: v('HTv', t)
    for t in range(n):
        for y in range(n):
            if h[y] >= k + 2:
                for w in range(n):
                    if le[w][t]: add([-HTv(t), -f(t, y, w)])
    def meet_ht(mem):
        # mem(q): literal 'row q belongs to the set'; HT at the meet of the set
        lb = lambda t: v('lb', col, t)
        for t in range(n):
            outs = [mem(q) for q in rowsk if not le[t][q]]
            iff_and(lb(t), [-o for o in outs])
            mt = v('mt', col, t); iff_and(mt, [lb(t)] + [-lb(t2) for t2 in L.covers_up[t]])
            add([-mt, HTv(t)])
    if col in ('SCC', 'MC', 'MC4', 'MCc'):
        M = min(len(rowsk), 10)
        Pp = lambda p, q: v('Pp', p, q); Us = lambda p: v('Us', p); In = lambda q: v('In', q)
        for p in range(M):
            add([-Us(p)] + [Pp(p, q) for q in rowsk])
            for q in rowsk:
                add([-Pp(p, q), Us(p)])
                for q2 in rowsk:
                    if q2 > q: add([-Pp(p, q), -Pp(p, q2)])
            if p + 1 < M: add([-Us(p + 1), Us(p)])
        for p in range(3 if col != 'MC4' else 4): add([Us(p)])
        for q in rowsk:
            iff_or(In(q), [Pp(p, q) for p in range(M)])
            for p in range(M):
                for p2 in range(p + 1, M): add([-Pp(p, q), -Pp(p2, q)])
        for p in range(M):
            for q in rowsk:
                for r in rowsk:
                    if r == q: continue
                    if p + 1 < M: add([-Pp(p, q), -Pp(p + 1, r), E(q, r)])
                    add([-Pp(p, q), -Pp(0, r)] + ([Us(p + 1)] if p + 1 < M else []) + [E(q, r)])
        if col == 'MCc':
            for p in range(M):
                for q in rowsk:
                    for r in rowsk:
                        if r == q: continue
                        if p + 1 < M: add([-Pp(p, q), -In(r), -E(q, r), -Us(p + 1), Pp(p + 1, r)])
                        add([-Pp(p, q), -In(r), -E(q, r)] + ([Us(p + 1)] if p + 1 < M else []) + [Pp(0, r)])
        if col == 'SCC':
            for t in lows: add([In(q) for q in rowsk if not le[t][q]])
        else: meet_ht(In)
    if col == 'SCCm':
        for t in lows: add([Sm(q) for q in rowsk if not le[t][q]])
    if col in ('MCm', 'MCp'): meet_ht(Sm)
    if not S.solve(): return None
    m = set(l for l in S.get_model() if l > 0)
    F = [[next(w for w in range(n) if ids[('f', x, y, w)] in m) for y in range(n)] for x in range(n)]
    cyc = None
    if col in ('SCC', 'MC', 'MC4', 'MCc'):
        cyc = []
        for p in range(M):
            qs = [q for q in rowsk if ids.get(('Pp', p, q)) in m]
            if qs: cyc.append(qs[0])
    Sset = [q for q in rowsk if ids[('S', q)] in m]
    return F, cyc, Sset

def replay(L, F, col, cyc=None, Sset=None):
    n = L.n; le = L.le; h = L.rank; top = L.top
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n): assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'monotone'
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
    lows = [t for t in range(n) if h[t] == k - 1]
    HTok = lambda t: not any(h[y] >= k + 2 and le[F[t][y]][t] for y in range(n))
    def meetof(V):
        lbs = [t for t in range(n) if all(le[t][q] for q in V)]
        return next(t for t in lbs if all(le[t2][t] for t2 in lbs))
    def simple_cycles(V, maxlen=10):
        out = []
        def dfs(st, path):
            for e in E[path[-1]]:
                if e not in V: continue
                if e == st and len(path) >= 3: out.append(list(path))
                elif e > st and e not in path and len(path) < maxlen: dfs(st, path + [e])
        for s0 in sorted(V): dfs(s0, [s0])
        return out
    if col in ('SCC', 'MC', 'MC4', 'MCc'):
        assert cyc and len(set(cyc)) == len(cyc) >= (4 if col == 'MC4' else 3), 'simple'
        assert all(cyc[(i + 1) % len(cyc)] in E[cyc[i]] for i in range(len(cyc))), 'cycle edges'
        if col == 'MCc': assert all(cyc[j] not in E[cyc[i]] for i in range(len(cyc)) for j in range(len(cyc)) if j != (i + 1) % len(cyc)), 'chordless'
        if col == 'SCC': assert not any(all(le[t][q] for q in cyc) for t in lows), 'no common cover'
        else: assert HTok(meetof(cyc)), 'HT at meet'
    if col in ('SCCm', 'MCm', 'MCp'):
        assert Sset and all(any(e in Sset for e in E[c]) for c in Sset), 'closed S'
        if col == 'MCp': assert all(any(c in E[p] for p in Sset) for c in Sset), 'pred in S'
        if col == 'SCCm': assert not any(all(le[t][q] for q in Sset) for t in lows), 'S no common cover'
        else: assert HTok(meetof(Sset)), 'HT at meet of S'
    if col in ('CC', 'CCt'):
        for s0 in range(n):
            if h[s0] == k - 1: assert not core([q for q in Xs if le[s0][q]]), ('acyclic above', s0)
    return Xs, E

T = collections.Counter(); models = []
for idx, L in enumerate(lattices(rest)):
    if part and idx % part[1] != part[0]: continue
    if L.height <= k + 1: continue
    line = []; t0 = time.time()
    for col in COLS:
        r = solve(L, col)
        if r is None: T[col, 'unsat'] += 1; line.append(f'{col}:unsat'); continue
        F, cyc, Sset = r
        Xs, E = replay(L, F, col, cyc, Sset); T[col, 'SAT'] += 1; line.append(f'{col}:SAT(rows={Xs} cyc={cyc})')
        models.append(dict(col=col, idx=idx, sets=L.S, F=F, k=k, cyc=cyc, S=Sset))
    print(f'  #{idx} n={L.n} H={L.height} w={max(sum(1 for z in range(L.n) if L.rank[z] == lv) for lv in range(L.height + 1))} ' + ' '.join(line) + f' {time.time() - t0:.0f}s', flush=True)
print('TOTAL', dict(T), flush=True)
if models: json.dump(models, open('sc2_' + '_'.join(COLS) + f'_{k}_{WORLD}_' + '_'.join(__import__('os').path.basename(a) for a in rest[:5]) + (f'_p{part[0]}' if part else '') + '.json', 'w'))
