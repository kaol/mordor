r"""Brief run 25 (outside briefer): one SAT encoding of the world W per lattice, columns solved under assumptions.
Encoding of W copied from experiments/amalgamation/hint_probe.py (worker, §308) and extended; every SAT model is
replayed from the definitions by an independent checker (replay_*), and dumped.

World W (as hint_probe.py): rows of height <= 2 are variables (one-hot, monotone in both arguments), higher rows are the
constant top; a(bot) = bot; ZT; n1; h(top) >= 3; colour = atom c of Z with c = phi(w) for some w; colours unbounded in Z;
some pair-join (element of Z of height 2 above two colours); colour rows land, with Tb (no high y with F(c,y) <= c) and
ColourGain (a colour d <= lambda(c), d != c); pair-join rows land; NoFix.  D_p at m means lambda(m) not <= m.

Columns (per lattice: exists F in the column's world; SAT = the column's world has a model):
  V0   W + hint fails                                   (vacuity of every nohint column)
  PS   W + D_p at every pair-join                       (PairSelf; SAT = PairSelf fails)
  JD   W + D_p at every pair-join m <= J, J = join of all colour-row landings   (SAT = JoinDp fails)
  JDh  W + hint fails + JoinDp                          (SAT = JoinDp-for-hint fails)
  UC   W + hint fails + D_p at every pair-join corner desc_j(c) meet desc_k(c') (j <= i(c), k <= i(c')) of the
       staircase of every hint-failing colour pair (c, c')       (SAT = UnionCornerDp fails)
  M1   W + hint fails + D_p at colour-row landings in Z (DpL)               (mutant; refuted relative, §308 20/30 H6)
  M2   W + D_p at colour-row landings in Z and at pair-joins above a colour-row atom landing (PairSelfLoc, world)
                                                         (mutant; refuted relative, §308 9/15 H8)
  PV   W+ (vacuity): W + every row of Z lands + Tb at every row of Z other than bot and the pair-joins
       + ColourGain at every landing row of Z other than the pair-joins          (SAT = W+ has a model)
  PH   W+ + hint fails                                  (SAT = hint fails in W+)
  PL   W+ + hint fails + DpL                            (SAT = DpL does not give hint in W+)
  PUp  W+ + hint fails + DpUp                           (SAT = DpUp does not give hint in W+)
  PU   W+ + DpL + DpUp (world)                          (SAT = PairSelfLoc fails in W+)
  PJ   W+ + JoinDp (world)                              (SAT = JoinDp fails in W+)
  PC   W+ + hint fails + UnionCornerDp                  (SAT = UnionCornerDp fails in W+)
  BL   W + hint fails + BreakLand: for every break corner A of every hint-failing staircase (oriented pair (x, y):
       a corner in Z carrying colours w <= lambda(y), w' not <= lambda(y)), if p = lambda(A) is a height-2 element of Z
       then lambda(p) not <= p                           (SAT = BreakLand fails)
  BA   W + hint fails + D_p at every break corner A     (mutant: BreakCornerSelf in D_p form, refuted relative)
  PBL  W+ + hint fails + BreakLand                      (SAT = BreakLand fails in W+)
  python3 brief_probe.py corpus... [cols C1,C2,...] [maxn N]"""
import sys, itertools, json, collections, time
sys.path.insert(0, '../separation'); sys.path.insert(0, '.')
from pysat.solvers import Cadical153
from planted_lat import lattices
from rstages import a_of
args = sys.argv[1:]
MAXN = None
if 'maxn' in args: k = args.index('maxn'); MAXN = int(args[k + 1]); args = args[:k] + args[k + 2:]
ALLC = ['V0', 'PS', 'JD', 'JDh', 'UC', 'M1', 'M2', 'PV', 'PH', 'PL', 'PUp', 'PU', 'PJ', 'PC', 'BL', 'BA', 'PBL']
COLS = ALLC
if 'cols' in args: k = args.index('cols'); COLS = args[k + 1].split(','); args = args[:k] + args[k + 2:]
assert all(c in ALLC for c in COLS), COLS
MEAN = {'V0': 'W and hint fails', 'PS': 'W + D_p at every pair-join has a model (PairSelf fails)',
        'JD': 'W + D_p at every pair-join below J has a model (JoinDp fails)',
        'JDh': 'W + hint fails + JoinDp (JoinDp-for-hint fails)',
        'UC': 'W + hint fails + D_p at every PJ corner of every hint-failing staircase (UnionCornerDp fails)',
        'M1': 'W + hint fails + DpL (mutant DpL survives)', 'M2': 'W + DpL + DpUp (mutant PairSelfLoc fails)',
        'PV': 'W+ has a model (vacuity)', 'PH': 'W+ and hint fails',
        'PL': 'W+ + hint fails + DpL', 'PUp': 'W+ + hint fails + DpUp', 'PU': 'W+ + DpL + DpUp (PairSelfLoc+ fails)',
        'PJ': 'W+ + JoinDp (JoinDp+ fails)', 'PC': 'W+ + hint fails + UnionCornerDp (UnionCornerDp+ fails)',
        'BL': 'W + hint fails + BreakLand (BreakLand fails)', 'BA': 'W + hint fails + D_p at every break corner (mutant survives)',
        'PBL': 'W+ + hint fails + BreakLand (BreakLand fails in W+)'}
print(f'brief_probe | per lattice and column: exists F | corpus {args} maxn {MAXN}', flush=True)
for c in COLS: print(f'  column {c}: SAT = {MEAN[c]}', flush=True)
tot = {c: collections.Counter() for c in COLS}; dump = collections.defaultdict(list); anat = collections.Counter()
T0 = time.time()

def replay(L, F, col):
    """Independent check from the definitions.  Returns (ok, info)."""
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    hi = [y for y in range(n) if h[y] > 2]; atoms = [x for x in range(n) if h[x] == 1]
    for x in range(n):                                    # monotone in both arguments
        for y in range(n):
            for x2 in range(n):
                if le[x][x2] and not le[F[x][y]][F[x2][y]]: return False, 'mono x'
            for y2 in range(n):
                if le[y][y2] and not le[F[x][y]][F[x][y2]]: return False, 'mono y'
    phi = F[bot]; Zs = [y for y in range(n) if phi[y] == bot]
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lidx(x): return next((i for i, z in enumerate(desc(x)) if h[z] <= 2), None)
    def lamf(x):
        i = lidx(x); return None if i is None else desc(x)[i]
    cols = [c for c in atoms if c in Zs and any(phi[w] == c for w in range(n))]
    PJ = [z for z in Zs if h[z] == 2 and sum(le[c][z] for c in cols) >= 2]
    ok = a_of(L, F, bot) == bot and all(h[z] <= 2 for z in Zs) and any(h[z] == 2 for z in Zs) and len(PJ) > 0 and h[top] >= 3
    ok = ok and not any(all(le[c][z] for c in cols) for z in Zs)
    ok = ok and all(lamf(c) is not None and all(not le[F[c][y]][c] for y in hi) and any(le[d][lamf(c)] and d != c for d in cols) for c in cols)
    ok = ok and all(lamf(m) is not None for m in PJ)
    ok = ok and not any(h[q] == 1 and lamf(q) is not None and lamf(q) not in Zs and phi[lamf(q)] == q for q in Zs)
    if not ok: return False, 'W'
    dpv = lambda m: lamf(m) is not None and le[lamf(m)][m]
    K = {c: {d for d in cols if le[d][lamf(c)]} for c in cols}
    bad = [(a, b) for a, b in itertools.combinations(cols, 2) if not (K[a] & K[b])]
    J = bot
    for c in cols: J = L.join[J][lamf(c)]
    def corners(a, b):
        da = desc(a)[:lidx(a) + 1]; db = desc(b)[:lidx(b) + 1]
        return {L.meet[x][y] for x in da for y in db}
    colLandZ2 = {lamf(c) for c in cols if lamf(c) in Zs and h[lamf(c)] == 2}
    atomLand = {lamf(c) for c in cols if h[lamf(c)] == 1}
    nonPJZ = [x for x in Zs if x not in PJ]
    checks = {
        'V0': lambda: bool(bad),
        'PS': lambda: not any(dpv(m) for m in PJ),
        'JD': lambda: not any(dpv(m) for m in PJ if le[m][J]),
        'JDh': lambda: bool(bad) and not any(dpv(m) for m in PJ if le[m][J]),
        'UC': lambda: bool(bad) and not any(dpv(m) for (a, b) in bad for m in corners(a, b) if m in PJ),
        'M1': lambda: bool(bad) and not any(dpv(m) for m in colLandZ2),
        'M2': lambda: not any(dpv(m) for m in colLandZ2) and not any(dpv(m) for m in PJ if any(le[t][m] for t in atomLand)),
        'PV': lambda: all(lamf(x) is not None for x in Zs) and all(not le[F[x][y]][x] for x in nonPJZ if x != bot for y in hi)
                      and all(any(le[d][lamf(x)] and not le[d][x] for d in cols) for x in nonPJZ),
    }
    checks['PH'] = lambda: checks['PV']() and bool(bad)
    checks['PL'] = lambda: checks['PV']() and checks['M1']()
    checks['PUp'] = lambda: checks['PV']() and bool(bad) and not any(dpv(m) for m in PJ if any(le[t][m] for t in atomLand))
    checks['PU'] = lambda: checks['PV']() and checks['M2']()
    checks['PJ'] = lambda: checks['PV']() and checks['JD']()
    checks['PC'] = lambda: checks['PV']() and checks['UC']()
    def breaks():
        B_ = set()
        for a, b in bad:
            for x, y in ((a, b), (b, a)):
                for z in corners(x, y):
                    if z in Zs:
                        cz = [c for c in cols if le[c][z]]
                        if any(le[w][lamf(y)] for w in cz) and any(not le[w][lamf(y)] for w in cz): B_.add(z)
        return B_
    def blok():
        for A in breaks():
            p = lamf(A)
            if p is not None and p in Zs and h[p] == 2 and dpv(p): return False
        return True
    checks['BL'] = lambda: bool(bad) and blok()
    checks['BA'] = lambda: bool(bad) and not any(dpv(A) for A in breaks())
    checks['PBL'] = lambda: checks['PV']() and checks['BL']()
    if not checks[col](): return False, 'column ' + col
    V = [m for m in Zs if h[m] == 2 and dpv(m)]
    tags = []
    for m in V:
        t = []
        if m in PJ: t.append('PJ')
        if lamf(m) == m: t.append('self')
        if le[m][J]: t.append('<=J')
        if m in colLandZ2: t.append('colLand')
        if any(m in corners(a, b) for a, b in bad): t.append('corner')
        tags.append((m, tuple(t)))
    info = dict(cols=cols, PJ=PJ, lam={c: lamf(c) for c in cols}, bad=bad, J=J, hJ=h[J], viol=tags,
                nonlandZ=[x for x in Zs if lamf(x) is None])
    return True, info

for L in lattices(args):
    if MAXN is not None and L.n > MAXN: continue
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    if h[top] < 3: continue
    t0 = time.time()
    NO = h[top] + 1; low = [x for x in range(n) if h[x] <= 2]; atoms = [x for x in range(n) if h[x] == 1]
    hi = [y for y in range(n) if h[y] > 2]; two = [x for x in low if h[x] == 2]
    S = Cadical153(); V = {}
    def v(*k):
        if k not in V: V[k] = len(V) + 1
        return V[k]
    add = S.add_clause; f = lambda x, y, u: v('f', x, y, u); Z = lambda y: f(bot, y, bot)
    G = {c: v('g', c) for c in ALLC}                                       # column guards
    # ---------------- W (copied from hint_probe.py) ----------------
    for x in low:
        for y in range(n):
            ls = [f(x, y, u) for u in range(n)]; add(ls)
            for p, q in itertools.combinations(ls, 2): add([-p, -q])
            for y2 in L.covers_up[y]:
                for u in range(n): add([-f(x, y, u)] + [f(x, y2, w) for w in range(n) if le[u][w]])
        for x2 in L.covers_up[x]:
            if h[x2] > 2: continue
            for y in range(n):
                for u in range(n): add([-f(x, y, u)] + [f(x2, y, w) for w in range(n) if le[u][w]])
    for y in range(n):
        if y != bot:
            for u in range(n):
                if le[y][u]: add([-f(bot, y, u)])
        if h[y] > 2: add([-Z(y)])
    add([Z(y) for y in two])
    col = {}
    for c in atoms:
        col[c] = v('col', c); ls = [f(bot, w, c) for w in range(n)]
        add([-col[c], Z(c)]); add([-col[c]] + ls)
        for l in ls: add([-Z(c), -l, col[c]])
    for z in low: add([-Z(z)] + [col[c] for c in atoms if not le[c][z]])          # unbounded
    pj = {}
    for x in two:
        pj[x] = v('pj', x); prs = [(c, c2) for c, c2 in itertools.combinations(atoms, 2) if le[c][x] and le[c2][x]]
        ws = []
        for (c, c2) in prs:
            w_ = v('pjw', x, c, c2); ws.append(w_); add([-w_, col[c]]); add([-w_, col[c2]]); add([-Z(x), -col[c], -col[c2], pj[x]])
        add([-pj[x], Z(x)]); add([-pj[x]] + ws)
    add([pj[x] for x in two])                                                    # some pair-join
    it = lambda x, j, z: v('it', x, j, z); lam = {}
    for x in low:
        for z in range(n): add([it(x, 0, z)] if z == top else [-it(x, 0, z)])
        for j in range(NO):
            for z in range(n):
                for u in range(n): add([-it(x, j, z), -f(x, z, u), it(x, j + 1, u)])
            for z, z2 in itertools.combinations(range(n), 2): add([-it(x, j + 1, z), -it(x, j + 1, z2)])
        for p in low:
            ts = []
            for j in range(1, NO + 1):
                t = v('t', x, j, p); ts.append(t); add([-t, it(x, j, p)]); add([-t] + [it(x, j - 1, z) for z in hi])
                for z in hi: add([t, -it(x, j, p), -it(x, j - 1, z)])
            lam[x, p] = v('lam', x, p)
            for t in ts: add([-t, lam[x, p]])
            add([-lam[x, p]] + ts)
    lands = lambda x: [lam[x, p] for p in low]
    for c in atoms:                                                              # colour rows: land, Tb, ColourGain
        add([-col[c]] + lands(c))
        for y in hi:
            for u in range(n):
                if le[u][c]: add([-col[c], -f(c, y, u)])
        for p in low: add([-col[c], -lam[c, p]] + [col[d] for d in atoms if le[d][p] and not le[d][c]])
    for x in two: add([-pj[x]] + lands(x))                                       # pair-join rows land
    for q in atoms:                                                              # NoFix
        for p in low: add([-Z(q), -lam[q, p], Z(p), -f(bot, p, q)])
    dpn = lambda x: [-lam[x, p] for p in low if le[p][x]]                       # literals "not lambda(x) = p", p <= x
    rb = {}                                                                       # rb(c, d) <-> d <= lambda(c)
    def RB(c, d):
        if (c, d) not in rb:
            r = v('rb', c, d); ls = [lam[c, p] for p in low if le[d][p]]; add([-r] + ls)
            for l in ls: add([-l, r])
            rb[c, d] = r
        return rb[c, d]
    # ---------------- hint fails (guarded by each nohint column) ----------------
    nh = []
    for c, c2 in itertools.combinations(atoms, 2):
        t = v('nh', c, c2); nh.append(t); add([-t, col[c]]); add([-t, col[c2]])
        for d in atoms: add([-t, -col[d], -RB(c, d), -RB(c2, d)])
    for g in ('V0', 'JDh', 'UC', 'M1', 'PH', 'PL', 'PUp', 'PC', 'BL', 'BA', 'PBL'): add([-G[g]] + nh)
    # ---------------- D_p families ----------------
    for x in two:                                                                # PS: every pair-join
        for l in dpn(x): add([-G['PS'], -pj[x], l])
    for x in two:                                                                # DpL (M1, M2)
        for c in atoms:
            for l in dpn(x):
                for g in ('M1', 'M2', 'PL', 'PU'): add([-G[g], -col[c], -lam[c, x], -Z(x), l])
    al = {}                                                                       # al(t) <-> some colour row lands at t
    for t_ in atoms:
        al[t_] = v('al', t_); ws = []
        for c in atoms:
            w_ = v('alw', t_, c); ws.append(w_); add([-w_, col[c]]); add([-w_, lam[c, t_]]); add([-col[c], -lam[c, t_], al[t_]])
        add([-al[t_]] + ws)
    for x in two:                                                                # DpUp (M2)
        for t_ in atoms:
            if le[t_][x]:
                for l in dpn(x):
                    for g in ('M2', 'PUp', 'PU'): add([-G[g], -pj[x], -al[t_], l])
    # JoinDp: ub(e) -> e is an upper bound of every colour-row landing; belowJ(z) forced when z <= J
    ub = {e: v('ub', e) for e in range(n)}
    for e in range(n):
        for c in atoms:
            for p in low:
                if not le[p][e]: add([-ub[e], -col[c], -lam[c, p]])
    for x in two:
        bj = v('bJ', x); add([bj] + [ub[e] for e in range(n) if not le[x][e]])
        for l in dpn(x):
            for g in ('JD', 'JDh', 'PJ'): add([-G[g], -bj, -pj[x], l])
    # UnionCornerDp: pre(x,j) forced when desc_0..desc_{j-1} are high; inD(x,z) forced when z = desc_j with pre(x,j);
    # cor(c,c',z) forced when z = meet of staircase elements; bad(c,c') forced when no colour lies below both landings
    if any(c_ in COLS for c_ in ('UC', 'PC', 'BL', 'BA', 'PBL')):
        pre = lambda x, j: v('pre', x, j); inD = lambda x, z: v('inD', x, z)
        for x in atoms:
            add([pre(x, 0)])
            for j in range(NO + 1):
                for z in range(n):
                    add([-pre(x, j), -it(x, j, z), inD(x, z)])
                    if j < NO and h[z] > 2: add([-pre(x, j), -it(x, j, z), pre(x, j + 1)])
        for c, c2 in itertools.combinations(atoms, 2):
            bad = v('bad', c, c2); both = []
            for d in atoms:
                b_ = v('both', c, c2, d); both.append(b_); add([-b_, col[d]]); add([-b_, RB(c, d)]); add([-b_, RB(c2, d)])
            add([bad, -col[c], -col[c2]] + both)
            for x in range(n):
                for y in range(n):
                    z = L.meet[x][y]
                    if h[z] == 2: add([-inD(c, x), -inD(c2, y), v('cor', c, c2, z)])
            for z in two:
                for l in dpn(z):
                    for g in ('UC', 'PC'): add([-G[g], -bad, -v('cor', c, c2, z), -pj[z], l])
            # breaks: brk(z) forced when z is a corner in Z of this bad pair carrying w <= lambda(y), w' not <= lambda(y)
            for z in two:
                for (xx, yy) in ((c, c2), (c2, c)):
                    for w in atoms:
                        for w2 in atoms:
                            if w != w2 and le[w][z] and le[w2][z]:
                                add([v('brk', z), -bad, -v('cor', c, c2, z), -Z(z), -col[w], -col[w2], -RB(yy, w), RB(yy, w2)])
        for z in two:
            for p in two:
                for q in low:
                    if le[q][p]:
                        for g in ('BL', 'PBL'): add([-G[g], -v('brk', z), -lam[z, p], -Z(p), -lam[p, q]])
            for l in dpn(z): add([-G['BA'], -v('brk', z), l])
    # W+: every row of Z lands; Tb at non-PJ rows of Z other than bot; ColourGain at non-PJ landing rows of Z
    for g in ('PV', 'PH', 'PL', 'PUp', 'PU', 'PJ', 'PC', 'PBL'):
        if g not in COLS: continue
        for x in low:
            add([-G[g], -Z(x)] + lands(x))
            if x != bot:
                for y in hi:
                    for u in range(n):
                        if le[u][x]: add([-G[g], -Z(x), -f(x, y, u)] + ([pj[x]] if x in pj else []))
            for p in low:
                add([-G[g], -Z(x), -lam[x, p]] + ([pj[x]] if x in pj else []) + [col[d] for d in atoms if le[d][p] and not le[d][x]])
    res = []
    for c in COLS:
        tc = time.time()
        if S.solve(assumptions=[G[c]]):
            M_ = set(l for l in S.get_model() if l > 0)
            F = [[(next(u for u in range(n) if V[('f', x, y, u)] in M_) if x in low else top) for y in range(n)] for x in range(n)]
            ok, info = replay(L, F, c)
            assert ok, ('SAT/replay mismatch', c, info)
            tot[c]['SAT'] += 1; res.append(f'{c}:SAT')
            anat[(c, tuple(sorted(t for _, t in info['viol'])))] += 1
            dump[c].append(dict(sets=L.S, F=F, colours=info['cols'], lam={str(k_): v_ for k_, v_ in info['lam'].items()},
                                viol=info['viol'], bad=info['bad'], J=info['J'], nonlandZ=info['nonlandZ']))
            res[-1] += f"[viol {info['viol']} |cols| {len(info['cols'])} hJ {info['hJ']}]"
        else:
            tot[c]['UNSAT'] += 1; res.append(f'{c}:unsat')
        res[-1] += f'({time.time() - tc:.0f}s)'
    S.delete()
    for c in dump: json.dump(dump[c], open(f'bp_{c}_{"_".join(args)}.json', 'w'))   # incremental dump
    print(f'  lattice n={n} h={L.height} ({time.time() - t0:.0f}s): ' + ' '.join(res), flush=True)
print('TOTALS corpus', args, f'({time.time() - T0:.0f}s)')
for c in COLS: print(f'  {c:4s} SAT {tot[c]["SAT"]:3d} / {tot[c]["SAT"] + tot[c]["UNSAT"]:3d}   ({MEAN[c]})')
for k_, c_ in sorted(anat.items(), key=lambda kv: (kv[0][0], -kv[1])): print('  anatomy (column, D_p-violator tags):', k_, c_)
tag = '_'.join(args)
for c in dump: json.dump(dump[c], open(f'bp_{c}_{tag}.json', 'w'))
