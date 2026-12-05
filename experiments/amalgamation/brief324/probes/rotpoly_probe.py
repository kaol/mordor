r"""Brief run 30: rotpoly_probe.py -- the ROTATING POLYGON normal form of WalkAcyclic, in minimal worlds.
Written from the statement (not derived from walk_probe.py).  One SAT instance per lattice; columns are assumption
sets; every SAT model is replayed definitionally by `replay` (plain Python on the full table F).

Lattice: a corpus lattice.  F: row bot and the rows of the polygon/path atoms are one-hot variables F(x, y) (all y),
monotone in both arguments; every other row is the constant top.  WLOG for ROT/ROTm/PATH3/CPOLY: their statements and
guards involve only phi and the vertex rows, and top rows keep monotonicity.  POLY/POLYm (landings of arbitrary rows)
need flag allrows (all rows of height <= 2 variable; slow at H 10-11).
Descent of row x: top, F(x, top), ...; lambda(x) = first element of height <= 2 (exact, via iterate literals).
Polygon (from census.py, lattice structure only): atoms c_0..c_{k-1} (k >= 4), lines m_i = c_i v c_{i+1} of height 2,
consecutive lines distinct, chordless (c_j not on m_i for j not in {i, i+1}); both orientations are used.
SAT always means: the column's statement has a model (for a candidate column, the candidate FAILS).

Columns (all quantify over the lattice's chordless polygons, lengths 4..KMAX; 'some polygon P with ...'):
  ROT   candidate NoRotPoly fails: some polygon with lambda(c_i) = m_i for EVERY i (a rotating polygon; = a minimal
        directed cycle of walk_probe's walk digraph when m_i in Z, see brief.md §3)
  ROTm  calibrated mutant (nearest relative: one line fewer): lambda(c_i) = m_i for i < k-1; the closing line m_{k-1}
        is free (an open rotating path of k-1 lines whose ends are collinear)
  POLY  candidate NoPolygon fails: every line m_i of some polygon is the landing of some low row (a polygon of landings,
        rows arbitrary; noTriangle forbids k = 3)
  POLYm calibrated mutant of POLY: lines m_0..m_{k-2} are landings of low rows, the closing line m_{k-1} is free
  CPOLY candidate NoClosedCycle fails (Lean `noClosedCycle`, polygon form): every line m_i of some polygon is CLOSED
        for phi (A <= phi(A) v m_i implies A <= m_i, for every A); only row bot is involved.  Landings are closed, so
        CPOLY unsat implies POLY unsat.
  CPOLYm calibrated mutant of CPOLY: lines m_0..m_{k-2} closed, the closing line free
  PATH3 room: an open chordless line path c_0..c_3 with lambda(c_i) = c_i v c_{i+1} for i = 0,1,2 (3 rotating lines)
World guards (append with + to a column name, e.g. ROT+ZT+A0):
  ZT  phi(B) != bot for every B of height >= 3          A0  a(bot) = bot (no y != bot with y <= phi(y))
  ZM  the rotating lines lie in Z (phi(m_i) = bot)       TB  Tb at the rotating vertices: F(c_i, B) not <= c_i, B high
  python3 rotpoly_probe.py KMAX COL[+G...],... corpus... [maxn N] [part I P]   (part: lattices with index % P == I)"""
import sys, itertools, json, collections, os, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from pysat.solvers import Cadical153
from planted_lat import lattices

def polygons(L, KMAX):
    n, le, h = L.n, L.le, L.rank
    atoms = [a for a in range(n) if h[a] == 1]
    line = {}
    for a, b in itertools.combinations(atoms, 2):
        j = L.join[a][b]
        if h[j] == 2: line[a, b] = line[b, a] = j
    adj = {a: [b for b in atoms if (a, b) in line] for a in atoms}
    polys, paths = set(), set()   # every rotation and orientation of each polygon; paths with both orientations
    def ok_ext(path, nxt):
        m = line[path[-1], nxt]
        if len(path) >= 2 and le[nxt][line[path[-2], path[-1]]]: return False
        if any(le[c][m] for c in path[:-1]): return False
        if any(le[nxt][line[path[i], path[i + 1]]] for i in range(len(path) - 2)): return False
        return True
    def dfs(path):
        k = len(path)
        if k == 4: paths.add(tuple(path))
        if k >= 4 and (path[-1], path[0]) in line:
            m = line[path[-1], path[0]]
            if not le[path[1]][m] and not le[path[0]][line[path[-2], path[-1]]] and not any(le[c][m] for c in path[1:-1]):
                polys.add(tuple(path))                       # every rotation and both orientations are kept
        if k >= KMAX: return
        for b in adj[path[-1]]:
            if b not in path and ok_ext(path, b): dfs(path + [b])
    for a in atoms: dfs([a])
    return sorted(polys), sorted(paths), line

def replay(L, F, col, guards, KMAX):
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]
    def lam(x):
        s, y = [top], top
        while h[y] > 2:
            y = F[x][y]
            if y in s: return None
            s.append(y)
        return y
    ok = all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n) for y2 in range(n) if le[y][y2])
    if 'ZT' in guards: ok &= all(phi[y] != bot for y in range(n) if h[y] > 2)
    if 'A0' in guards: ok &= not any(y != bot and le[y][phi[y]] for y in range(n))
    if not ok: return False, 'world fails'
    polys, paths, line = polygons(L, KMAX)
    lams = {lam(x) for x in range(n)}
    def vert_ok(cs, i):
        c, m = cs[i], line[cs[i], cs[(i + 1) % len(cs)]]
        return (lam(c) == m and ('ZM' not in guards or phi[m] == bot)
                and ('TB' not in guards or all(not le[F[c][y]][c] for y in range(n) if h[y] > 2)))
    if col == 'ROT':
        hits = [P for P in polys if all(vert_ok(P, i) for i in range(len(P)))]
    elif col == 'ROTm':
        hits = [P for P in polys if all(vert_ok(P, i) for i in range(len(P) - 1))]
    elif col == 'POLY':
        hits = [P for P in polys if all(line[P[i], P[(i + 1) % len(P)]] in lams for i in range(len(P)))]
    elif col in ('CPOLY', 'CPOLYm'):
        closed = lambda Lm: all(le[A][Lm] or not le[A][L.join[phi[A]][Lm]] for A in range(n))
        kk = (lambda P: len(P)) if col == 'CPOLY' else (lambda P: len(P) - 1)
        hits = [P for P in polys if all(closed(line[P[i], P[(i + 1) % len(P)]]) for i in range(kk(P)))]
    elif col == 'POLYm':
        hits = [P for P in polys if all(line[P[i], P[i + 1]] in lams for i in range(len(P) - 1))]
    elif col == 'PATH3':
        hits = [P for P in paths if all(lam(P[i]) == line[P[i], P[i + 1]] and ('ZM' not in guards or phi[line[P[i], P[i + 1]]] == bot)
                                        and ('TB' not in guards or all(not le[F[P[i]][y]][P[i]] for y in range(n) if h[y] > 2)) for i in range(3))]
    return bool(hits), dict(hits=hits[:4], lams={P[i]: lam(P[i]) for P in hits[:1] for i in range(len(P))})

def main():
    KMAX = int(sys.argv[1]); COLS = sys.argv[2].split(','); args = sys.argv[3:]; maxn = None; part = None
    ALLROWS = 'allrows' in args; args = [a for a in args if a != 'allrows']
    if 'maxn' in args: i = args.index('maxn'); maxn = int(args[i + 1]); args = args[:i] + args[i + 2:]
    if 'part' in args: i = args.index('part'); part = (int(args[i + 1]), int(args[i + 2])); args = args[:i] + args[i + 3:]
    for c in COLS:
        dl = [l for l in __doc__.split('\n') if l.strip().startswith(c.split('+')[0] + ' ')]
        print(f'  column {c}: ' + (dl[0].strip()[:120] if dl else '?') + ' | guards ' + str(c.split('+')[1:]), flush=True)
    print(f'rotpoly_probe KMAX {KMAX} {COLS} corpus {args} maxn {maxn} | per lattice | SAT = the column has a model', flush=True)
    tot = {c: collections.Counter() for c in COLS}; dump = collections.defaultdict(list)
    LATS = [L for L in lattices(args) if not (L.rank[L.top] < 3 or (maxn and L.n > maxn))]
    print(f'{len(LATS)} lattices after filters; part {part}', flush=True)
    for li_, L in enumerate(LATS):
        if part and li_ % part[1] != part[0]: continue
        t0 = time.time()
        n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
        low = [x for x in range(n) if h[x] <= 2]; hi = [y for y in range(n) if h[y] > 2]; NJ = h[top]
        polys, paths, line = polygons(L, KMAX)
        width = max(sum(1 for j in range(n) if h[j] == r) for r in range(L.height + 1))
        VR = set(low) if ALLROWS else ({bot} | {c for P in polys for c in P} | {c for P in paths for c in P})
        S = Cadical153(); V = {}
        def v(*k):
            if k not in V: V[k] = len(V) + 1
            return V[k]
        add = S.add_clause; T = v('T'); add([T])
        def f(x, y, u):
            if x not in VR: return T if u == top else -T
            return v('f', x, y, u)
        for x in sorted(VR):
            for y in range(n):
                ls = [f(x, y, u) for u in range(n)]; add(ls)
                for p, q in itertools.combinations(ls, 2): add([-p, -q])
                for y2 in L.covers_up[y]:
                    for u in range(n): add([-f(x, y, u)] + [f(x, y2, w) for w in range(n) if le[u][w]])
                for x2 in L.covers_up[x]:
                    for u in range(n): add([-f(x, y, u)] + [f(x2, y, w) for w in range(n) if le[u][w]])
        g = {k: v('g', k) for k in ('ZT', 'A0', 'ZM', 'TB')}
        for y in hi: add([-g['ZT'], -f(bot, y, bot)])
        for y in range(n):
            if y != bot:
                for u in range(n):
                    if le[y][u]: add([-g['A0'], -f(bot, y, u)])
        built = set()
        def it(x, j, w): return v('it', x, j, w)
        def build(x):
            if x in built: return
            built.add(x)
            for w in range(n): add([it(x, 0, w)] if w == top else [-it(x, 0, w)])
            for j in range(NJ):
                for w in range(n):
                    for u in range(n): add([-it(x, j, w), -f(x, w, u), it(x, j + 1, u)])
                for w, w2 in itertools.combinations(range(n), 2): add([-it(x, j + 1, w), -it(x, j + 1, w2)])
        def highat(x, j):
            k = ('hiat', x, j)
            if k not in V:
                build(x); w = v(*k); hs = [it(x, j, q) for q in hi]; add([-w] + hs); [add([w, -q]) for q in hs]
            return V[k]
        def lam(x, p):                                       # lambda(x) = p, exact
            k = ('lam', x, p)
            if k not in V:
                build(x); w = v(*k); ts = []
                for j in range(1, NJ + 1):
                    t = v('lt', x, j, p); ts.append(t); add([-t, it(x, j, p)]); add([-t, highat(x, j - 1)])
                    add([t, -it(x, j, p), -highat(x, j - 1)]); add([-t, w])
                add([-w] + ts)
            return V[k]
        def anyland(p):                                      # some low row lands at p
            k = ('anyl', p)
            if k not in V:
                w = v(*k); add([-w] + [lam(x, p) for x in low])
            return V[k]
        def rotv(c, m):                                      # vertex c rotates onto m, with the guarded extras
            k = ('rotv', c, m)
            if k not in V:
                w = v(*k); add([-w, lam(c, m)]); add([-w, -g['ZM'], f(bot, m, bot)])
                for y in hi:
                    for u in range(n):
                        if le[u][c]: add([-w, -g['TB'], -f(c, y, u)])
            return V[k]
        def closedv(Lm):                                     # Lm is closed for phi (exact)
            k = ('closed', Lm)
            if k not in V:
                w = v(*k)
                for A in range(n):
                    if le[A][Lm]: continue
                    for u in range(n):
                        if le[A][L.join[u][Lm]]: add([-w, -f(bot, A, u)])
            return V[k]
        sels = collections.defaultdict(list)
        need = {c.split('+')[0] for c in COLS}
        def canon_rot(P):                                    # rotation class (orientation kept)
            r = min(range(len(P)), key=lambda i: P[i]); return P[r:] + P[:r]
        def canon(P): return min(canon_rot(P), canon_rot(tuple(reversed(P))))
        for P in polys:
            k_ = len(P); ms = [line[P[i], P[(i + 1) % k_]] for i in range(k_)]
            if 'ROT' in need and canon_rot(P) == P:          # one selector per oriented polygon
                s = v('sROT', P); sels['ROT'].append(s); [add([-s, rotv(P[i], ms[i])]) for i in range(k_)]
            if 'ROTm' in need:                               # every oriented polygon and choice of free closing line
                s = v('sROTm', P); sels['ROTm'].append(s); [add([-s, rotv(P[i], ms[i])]) for i in range(k_ - 1)]
            if 'POLY' in need and canon(P) == P:
                s = v('sPOLY', P); sels['POLY'].append(s); [add([-s, anyland(ms[i])]) for i in range(k_)]
            if 'POLYm' in need:                              # free line m_{k-1}; orientation duplicates are harmless
                s = v('sPOLYm', P); sels['POLYm'].append(s); [add([-s, anyland(ms[i])]) for i in range(k_ - 1)]
            if 'CPOLY' in need and canon(P) == P:
                s = v('sCPOLY', P); sels['CPOLY'].append(s); [add([-s, closedv(ms[i])]) for i in range(k_)]
            if 'CPOLYm' in need:
                s = v('sCPOLYm', P); sels['CPOLYm'].append(s); [add([-s, closedv(ms[i])]) for i in range(k_ - 1)]
        if 'PATH3' in need:
            for P in paths:
                s = v('sPATH3', P); sels['PATH3'].append(s); [add([-s, rotv(P[i], line[P[i], P[i + 1]])]) for i in range(3)]
        for c_ in need: add([-v('gcol', c_)] + sels[c_])
        row = []
        for cname in COLS:
            base, *gs = cname.split('+')
            t1 = time.time(); r = S.solve(assumptions=[v('gcol', base)] + [g[x] for x in gs]); dt = time.time() - t1
            if r:
                M = set(l for l in S.get_model() if l > 0)
                F = [[(next(u for u in range(n) if V[('f', x, y, u)] in M) if x in VR else top) for y in range(n)] for x in range(n)]
                ok, info = replay(L, F, base, gs, KMAX); assert ok, ('SAT/replay mismatch', cname, info)
                tot[cname]['SAT'] += 1; dump[cname].append(dict(sets=L.S, F=F, info=str(info)))
                row.append(f'{cname}:SAT({dt:.0f}s {info["hits"][:1]})')
            else:
                tot[cname]['UNSAT'] += 1; row.append(f'{cname}:unsat({dt:.0f}s)')
        S.delete()
        print(f'  #{li_} n={n} H={L.height} width={width} polys={collections.Counter(len(P) for P in polys)} enc+solve {time.time() - t0:.0f}s ' + ' '.join(row), flush=True)
    print('TOTAL', COLS, args, {c: dict(tot[c]) for c in COLS}, flush=True)
    for c, ms in dump.items(): json.dump(ms, open(f'rot_{c}_{"_".join(args)}{"_maxn" + str(maxn) if maxn else ""}{"_part%d_%d" % part if part else ""}.json', 'w'))

if __name__ == '__main__':
    main()
