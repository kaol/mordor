r"""§34.3z³⁰⁸ (worker): hint and AtomLand in the world W, an encoding written from the statements (one SAT call per
lattice; the configuration is chosen by selector variables, every SAT model replayed).
World W: rows x of height <= 2 are variables (one-hot, monotone in both arguments); higher rows are the constant top.
  a(bot) = bot; ZT; n1; h(top) >= 3; colour = atom c of Z with c = phi(w) for some w; colours unbounded in Z (no
  element of Z above every colour); pair-join = element of Z of height 2 above two colours, and some pair-join exists;
  colour rows land, with Tb (no high y with F(c, y) <= c) and ColourGain (some colour d <= lambda(c), d not <= c);
  pair-join rows land; NoFix (no atom q of Z whose row lands at p outside Z with phi(p) = q).
Modes (per lattice: exists F and a configuration; SAT = the configuration exists in W):
  nohint    two colour rows whose landings share no colour                         (SAT = hint fails)
  atomland  two colour rows landing at distinct atoms t, t'                       (SAT = AtomLand fails)
  world     no configuration                                                      (SAT = the world has a model)
Flags (extra hypotheses; each is "D_p" = lambda(m) not <= m at some height-2 rows m of Z):
  Dp      at every pair-join (PairSelf's world)
  DpZ2    at every height-2 element of Z whose row lands (rows of height-2 elements of Z need not land otherwise)
  Dj      atomland only: at t v t' when it is a height-2 element of Z
  DpUp    at every pair-join above some colour-row landing atom
  ZlandAll  every row of Z lands
  DpT     at every transversal pair-join m: every colour row's landing lies above some colour below m
  DpL     at every height-2 element of Z that is the landing of a colour row (exit landings outside Z are free)
  python3 hint_probe.py MODE corpus... [flags] [maxn N]"""
import sys, itertools, json, collections
sys.path.insert(0, '../separation'); sys.path.insert(0, '.')
from pysat.solvers import Cadical153
from planted_lat import lattices
from rstages import a_of
MODE = sys.argv[1]; FLAGS = ('Dp', 'DpZ2', 'Dj', 'DpUp', 'ZlandAll', 'DpL', 'DpT')
FL = {a for a in sys.argv[2:] if a in FLAGS}; args = [a for a in sys.argv[2:] if a not in FL]
MAXN = None
if 'maxn' in args: k = args.index('maxn'); MAXN = int(args[k + 1]); args = args[:k] + args[k + 2:]
MEAN = {'nohint': 'W and two colour rows whose landings share no colour (hint fails)',
        'atomland': 'W and two colour rows landing at distinct atoms (AtomLand fails)',
        'world': 'W (with the extra hypotheses) has a model (vacuity run)'}[MODE]
print(f'hint_probe {MODE} | per lattice: exists F | SAT = {MEAN} | extra {sorted(FL)} | corpus {args} maxn {MAXN}', flush=True)
tot = {'SAT': 0, 'UNSAT': 0}; dump = []; anat = collections.Counter()
for L in lattices(args):
    if MAXN is not None and L.n > MAXN: continue
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    if h[top] < 3: continue
    NO = h[top] + 1; low = [x for x in range(n) if h[x] <= 2]; atoms = [x for x in range(n) if h[x] == 1]
    hi = [y for y in range(n) if h[y] > 2]; two = [x for x in low if h[x] == 2]
    S = Cadical153(); V = {}; USED = set()
    def v(*k):
        if k not in V: V[k] = len(V) + 1
        return V[k]
    add = S.add_clause; f = lambda x, y, u: v('f', x, y, u); Z = lambda y: f(bot, y, bot)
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
    if 'ZlandAll' in FL:
        USED.add('ZlandAll')
        for x in low: add([-Z(x)] + lands(x))
    dpn = lambda x: [[-lam[x, p]] for p in low if le[p][x]]                    # clauses "lambda(x) not <= x" (as units)
    for x in two:
        for cl in dpn(x):
            if 'Dp' in FL: add([-pj[x]] + cl); USED.add('Dp')
            if 'DpZ2' in FL: add([-Z(x)] + cl); USED.add('DpZ2')
    rb = {}                                                                       # rb(c, d) <-> d <= lambda(c)
    def RB(c, d):
        if (c, d) not in rb:
            r = v('rb', c, d); ls = [lam[c, p] for p in low if le[d][p]]; add([-r] + ls)
            for l in ls: add([-l, r])
            rb[c, d] = r
        return rb[c, d]
    if 'DpL' in FL:
        USED.add('DpL')
        for x in two:
            for c in atoms:
                for cl in dpn(x): add([-col[c], -lam[c, x], -Z(x)] + cl)
    if 'DpT' in FL:
        USED.add('DpT')
        for x in two:
            ms = []
            for c in atoms:
                w_ = v('miss', x, c); ms.append(w_); add([-w_, col[c]])
                for d in atoms:
                    if le[d][x]: add([-w_, -col[d], -RB(c, d)])
            for cl in dpn(x): add([-pj[x]] + ms + cl)
    sel = []
    if MODE == 'nohint':
        for c, c2 in itertools.combinations(atoms, 2):
            t = v('nh', c, c2); sel.append(t); add([-t, col[c]]); add([-t, col[c2]])
            for d in atoms: add([-t, -col[d], -RB(c, d), -RB(c2, d)])
    if True:
        al = {}
        for t_ in atoms:                                                          # al(t) <-> some colour row lands at t
            al[t_] = v('al', t_); ws = []
            for c in atoms:
                w_ = v('alw', t_, c); ws.append(w_); add([-w_, col[c]]); add([-w_, lam[c, t_]]); add([-col[c], -lam[c, t_], al[t_]])
            add([-al[t_]] + ws)
        for t_, t2 in (itertools.combinations(atoms, 2) if MODE == 'atomland' else []):
            s_ = v('aa', t_, t2); sel.append(s_); add([-s_, al[t_]]); add([-s_, al[t2]])
            j = L.join[t_][t2]
            if 'Dj' in FL: USED.add('Dj')
            if 'Dj' in FL and h[j] == 2:
                for cl in dpn(j): add([-s_, -Z(j)] + cl)
    if 'DpUp' in FL:
            USED.add('DpUp')
            for x in two:
                for t_ in atoms:
                    if le[t_][x]:
                        for cl in dpn(x): add([-pj[x], -al[t_]] + cl)
    assert USED == FL or (not two and USED <= FL), ('flags not applied', FL - USED)
    if MODE != 'world': add(sel)
    if S.solve():
        M_ = set(l for l in S.get_model() if l > 0)
        F = [[(next(u for u in range(n) if V[('f', x, y, u)] in M_) if x in low else top) for y in range(n)] for x in range(n)]
        phi = F[bot]; Zs = [y for y in range(n) if phi[y] == bot]
        def desc(x):
            z = top; s = []
            while z not in s: s.append(z); z = F[x][z]
            return s
        def lamf(x): return next((z for z in desc(x) if h[z] <= 2), None)
        cols = [c for c in atoms if c in Zs and any(phi[w] == c for w in range(n))]
        PJ = [z for z in Zs if h[z] == 2 and sum(le[c][z] for c in cols) >= 2]
        ok = a_of(L, F, bot) == bot and all(h[z] <= 2 for z in Zs) and any(h[z] == 2 for z in Zs) and len(PJ) > 0
        ok = ok and not any(all(le[c][z] for c in cols) for z in Zs)
        ok = ok and all(lamf(c) is not None and all(not le[F[c][y]][c] for y in hi) and any(le[d][lamf(c)] and not le[d][c] for d in cols) for c in cols)
        ok = ok and all(lamf(m) is not None for m in PJ)
        ok = ok and not any(h[q] == 1 and lamf(q) is not None and lamf(q) not in Zs and phi[lamf(q)] == q for q in Zs)
        if 'ZlandAll' in FL: ok = ok and all(lamf(z) is not None for z in Zs)
        DPV = [m for m in Zs if h[m] == 2 and lamf(m) is not None and le[lamf(m)][m]]     # D_p violators
        if 'Dp' in FL: ok = ok and not any(m in PJ for m in DPV)
        if 'DpZ2' in FL: ok = ok and not DPV
        if 'DpL' in FL: ok = ok and not any(lamf(c) in DPV for c in cols)
        ALL = {lamf(c) for c in cols if h[lamf(c)] == 1}
        if 'DpT' in FL: ok = ok and not any(m in PJ and all(any(le[d][m] and le[d][lamf(c)] for d in cols) for c in cols) for m in DPV)
        if 'DpUp' in FL: ok = ok and not any(m in PJ and any(le[t_][m] for t_ in ALL) for m in DPV)
        K = {c: {d for d in cols if le[d][lamf(c)]} for c in cols}
        if MODE == 'nohint': ok = ok and any(not (K[a] & K[b]) for a, b in itertools.combinations(cols, 2))
        AL = sorted({lamf(c) for c in cols if h[lamf(c)] == 1})
        if MODE == 'atomland': ok = ok and len(AL) >= 2
        assert ok, 'SAT/replay mismatch'
        lams = {c: lamf(c) for c in cols}
        rel = []
        for m in DPV:
            tags = []
            if m in PJ: tags.append('PJ')
            if any(lams[c] == m for c in cols): tags.append('colLand')
            if any(le[t_][m] for t_ in AL): tags.append('aboveAtomLand')
            if sum(le[t_][m] for t_ in AL) >= 2: tags.append('joinAtomLands')
            if lamf(m) == m: tags.append('self')
            rel.append((m, tuple(tags)))
        anat[(len(cols), len(AL), tuple(sorted(t for _, t in rel)))] += 1
        tot['SAT'] += 1; dump.append(dict(sets=L.S, F=F, colours=cols, lam={str(c): lams[c] for c in cols}, dpv=DPV))
        print(f'  lattice n={n} h={L.height}: SAT colours {cols} lam {lams} atomLandings {AL} Dp-violators {rel}', flush=True)
    else:
        tot['UNSAT'] += 1; print(f'  lattice n={n} h={L.height}: UNSAT', flush=True)
    S.delete()
print(MODE, args, sorted(FL), tot)
for k_, c_ in sorted(anat.items(), key=lambda kv: -kv[1]): print('  anatomy (|cols|, |atomLandings|, Dp-violator tags):', k_, c_)
if dump: json.dump(dump, open(f'hint_{MODE}_{"_".join(args)}_{"_".join(sorted(FL))}.json', 'w'))
