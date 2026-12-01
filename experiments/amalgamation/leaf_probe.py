r"""§34.3z³⁰⁷ (worker): PLS-Tb and its atom leaf, an encoding written from the statements (not from cgall_probe's selector
clauses): the configuration (c0, m) or (c0, t1) is fixed by an outer loop, one SAT call per configuration.
World PLS-Tb: rows x of height <= 2 are variables (one-hot, monotone in both arguments); higher rows are the constant top.
  a(bot) = bot (no y != bot with y <= phi(y)); ZT; n1; h(top) >= 3;
  colour = atom c of Z with c = phi(w) for some w; C'(m) = atoms c <= m with c = phi(X) for some X of height >= 3;
  pair-join = element of Z of height 2 above two colours;
  colour rows land, with Tb (no high column y with F(c, y) <= c); pair-join rows land.
  No NoFix, no ColourGain, no unboundedness.
Statement PLS-Tb: c0 colour, m = lambda(c0) a pair-join with c0 <= m, c0 <= lambda(c) for every c in C'(m) \ {c0}
  ==> lambda(m) <= m.
Modes (per lattice: exists F and a configuration; SAT = the named configuration exists):
  pls   loop over (c0, m): hypothesis of PLS-Tb and lambda(m) not <= m          (SAT = PLS-Tb fails)
  leaf  loop over (c0, t1), m = c0 v t1 of height 2: pls configuration and moreover t1 in C'(m), lambda(t1) = c0
        (SAT = PLS-Tb fails at its atom leaf)
  sel   loop over (c0, t1): leaf configuration, NOT the PLS universality: t1 in C'(m), lambda(t1) = c0, lambda(c0) = m,
        lambda(m) not <= m (the selected-leaf world; models give the anatomy of the universality failure)
  tleaf loop over (c0, tau), m = c0 v tau of height 2: lambda(c0) = m, lambda(m) not <= m, tau in C'(m), tau <= s where
        s = u_{j+1}(m) is the first element of row m's descent not above m (tau is then the crossAtom atom), and
        lambda(tau) = c0; universality over C'(m) \ {c0, tau}       (SAT = PLS-Tb fails at the crossAtom atom leaf)
  trap  loop over (c0, t1, y), y of height <= 2 with t1 <= y (c0 <= y optional: flag yc0): rows of a(bot) = bot, ZT,
        Tb at t1 only, lambda(t1) = c0, and some step K of row y with u_K(y) high, c0 <= u_K(y), c0 not <= u_{K+1}(y),
        t1 <= u_{K+1}(y)                                           (SAT = the atom trap fails; no other hypothesis)
  tgeq  as tleaf with lambda(t1) = c0 weakened to c0 <= lambda(t1)        (SAT = PLS-tau fails: universality at the
        crossAtom atom alone does not give lambda(m) <= m)
Flags: noU (drop universality over C'(m) \ {c0}: the mutant), noTb0 / noTb1 / noTbO (drop Tb at row c0 / row t1 / the
  other colour rows), noLandO (other colour rows need not land; universality then still requires their landing),
  noPJ (pair-join rows other than m need not land).
  Configuration-shrinking flags (tleaf only): noLam0 (drop lambda(c0) = m), noCp (drop t1 in C'(m)), noCol0 (drop c0
  colour), noLandM (drop: row m lands with lambda(m) not <= m; the leaving step is kept), noN1 (drop n1), noZm (drop m in Z;
  then m need not be a pair-join), notm (tgeq: lambda(t1) != m), TbT (Tb at row t1 imposed unconditionally, not only when t1 is a colour).
  python3 leaf_probe.py MODE corpus... [flags] [maxn N]"""
import sys, itertools, json
sys.path.insert(0, '../separation'); sys.path.insert(0, '.')
from pysat.solvers import Cadical153
from planted_lat import lattices
from rstages import a_of
MODE = sys.argv[1]; FLAGS = ('noU', 'noTb0', 'noTb1', 'noTbO', 'noLandO', 'noPJ', 'noLam0', 'noCp', 'noCol0', 'noLandM', 'noN1', 'noZm', 'yc0', 'TbT', 'notm')
FL = {a for a in sys.argv[2:] if a in FLAGS}; args = [a for a in sys.argv[2:] if a not in FL]
MAXN = None
if 'maxn' in args: k = args.index('maxn'); MAXN = int(args[k + 1]); args = args[:k] + args[k + 2:]
MEAN = {'pls': 'c0 colour, lambda(c0) = m pair-join >= c0, c0 <= lambda(c) for c in C\'(m)-{c0}, lambda(m) not <= m (PLS-Tb fails)',
        'leaf': 'PLS-Tb fails with t1 in C\'(m), m = c0 v t1, lambda(t1) = c0 (atom leaf)',
        'tleaf': 'PLS-Tb hypothesis, lambda(m) not <= m, the crossAtom atom tau (atom of m below the first descent element of row m not above m) has lambda(tau) = c0',
        'trap': 'atom trap: t1 atom with Tb, lambda(t1) = c0, row y >= t1 leaves up-c0 at a high element while keeping t1',
        'tgeq': 'PLS-Tb hypothesis minus universality, lambda(m) not <= m, the crossAtom atom tau has c0 <= lambda(tau)',
        'sel': 'c0 colour, lambda(c0) = m = c0 v t1 pair-join, t1 in C\'(m), lambda(t1) = c0, lambda(m) not <= m (no universality)'}[MODE]
print(f'leaf_probe {MODE} | per lattice: exists F and a configuration | SAT = {MEAN} | flags {sorted(FL)} | corpus {args} maxn {MAXN}', flush=True)
tot = {'SAT': 0, 'UNSAT': 0}; dump = []
for L in lattices(args):
    if MAXN is not None and L.n > MAXN: continue
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    if h[top] < 3: continue
    NO = h[top] + 1; low = [x for x in range(n) if h[x] <= 2]; atoms = [x for x in range(n) if h[x] == 1]
    hi = [y for y in range(n) if h[y] > 2]
    if MODE == 'pls': confs = [(c0, m) for m in low if h[m] == 2 for c0 in atoms if le[c0][m] and sum(le[a][m] for a in atoms) >= 2]
    elif MODE == 'trap': confs = [(c0, t1, y) for c0, t1 in itertools.permutations(atoms, 2) for y in low if le[t1][y] and h[y] == 2 and ('yc0' not in FL or le[c0][y])]
    else: confs = [(c0, t1) for c0, t1 in itertools.permutations(atoms, 2) if h[L.join[c0][t1]] == 2]
    found = None
    for conf in confs:
        S = Cadical153(); V = {}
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
                    if le[y][u]: add([-f(bot, y, u)])          # a(bot) = bot
            if h[y] > 2: add([-Z(y)])                          # ZT
        if 'noN1' not in FL: add([Z(y) for y in range(n) if h[y] == 2])             # n1
        col = {}; cp = {}
        for c in atoms:
            col[c] = v('col', c); ls = [f(bot, w, c) for w in range(n)]
            add([-col[c], Z(c)]); add([-col[c]] + ls)
            for l in ls: add([-Z(c), -l, col[c]])
            cp[c] = v('cp', c); ls = [f(bot, X, c) for X in hi]
            add([-cp[c]] + ls)
            for l in ls: add([-l, cp[c]])
        it = lambda x, j, z: v('it', x, j, z); lam = {}
        for x in low:                                          # descent from top and its first low element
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
        geq = lambda x, d: [lam[x, p] for p in low if le[d][p]]  # row x lands at some p >= d
        if MODE == 'trap':
            c0, t1, y = conf
            for yy in hi:
                for u in range(n):
                    if le[u][t1]: add([-f(t1, yy, u)])          # Tb at t1 (unconditionally)
            add([lam[t1, c0]]); sj = []
            for j in range(NO):
                for z in hi:
                    if not le[c0][z]: continue
                    for s_ in range(n):
                        if le[c0][s_] or not le[t1][s_]: continue
                        t = v('lv', j, z, s_); sj.append(t); add([-t, it(y, j, z)]); add([-t, it(y, j + 1, s_)])
            add(sj)
            if S.solve():
                M_ = set(l for l in S.get_model() if l > 0)
                F = [[(next(u for u in range(n) if V[('f', x, y_, u)] in M_) if x in low else top) for y_ in range(n)] for x in range(n)]
                def desc(x):
                    z = top; s0 = []
                    while z not in s0: s0.append(z); z = F[x][z]
                    return s0
                d1 = desc(t1); dy = desc(y); lt = next(z for z in d1 if h[z] <= 2)
                ok = a_of(L, F, bot) == bot and all(h[z] <= 2 for z in range(n) if F[bot][z] == bot) and lt == c0
                ok = ok and all(not le[F[t1][yy]][t1] for yy in hi)
                ok = ok and any(h[dy[k]] > 2 and le[c0][dy[k]] and not le[c0][dy[k + 1]] and le[t1][dy[k + 1]] for k in range(len(dy) - 1))
                assert ok, 'SAT/replay mismatch (trap)'
                found = (conf, F, dict(c0=c0, t1=t1, y=y, Cp=[], lam={}, lam_m=None, univ_fail=[])); S.delete(); break
            S.delete(); continue
        if MODE == 'pls': c0, m = conf; t1 = None
        else: c0, t1 = conf; m = L.join[c0][t1]
        others = [c for c in atoms if c != c0 and c != t1]
        for c in atoms:                                        # colour rows land, with Tb
            if c in others and 'noLandO' in FL: pass
            else: add([-col[c]] + lands(c))
            if (c == c0 and 'noTb0' in FL) or (c == t1 and 'noTb1' in FL) or (c in others and 'noTbO' in FL): continue
            for y in hi:
                for u in range(n):
                    if le[u][c]: add([-col[c], -f(c, y, u)])
        for x in low:                                          # pair-join rows land
            if h[x] != 2 or (x != m and 'noPJ' in FL): continue
            prs = [(c, c2) for c, c2 in itertools.combinations(atoms, 2) if le[c][x] and le[c2][x]]
            for (c, c2) in prs: add([-Z(x), -col[c], -col[c2]] + lands(x))
        if 'noCol0' not in FL: add([col[c0]])                  # configuration
        if 'noZm' not in FL:
            add([Z(m)]); add([v('pjm', c) for c in atoms if c != c0 and le[c][m]])
            for c in atoms:
                if c != c0 and le[c][m]: add([-v('pjm', c), col[c]])  # m is a pair-join
        if 'noLam0' not in FL: add([lam[c0, m]])
        if 'noLandM' not in FL:
            add(lands(m))
            for p in low:
                if le[p][m]: add([-lam[m, p]])                 # lambda(m) not <= m
        if MODE in ('leaf', 'sel', 'tleaf', 'tgeq'):
            if 'noCp' not in FL: add([cp[t1]])
            if MODE == 'tgeq': add(geq(t1, c0))
            if 'notm' in FL: add([-lam[t1, m]])
            else: add([lam[t1, c0]])
            if 'TbT' in FL:
                for yy in hi:
                    for u in range(n):
                        if le[u][t1]: add([-f(t1, yy, u)])
        if MODE in ('tleaf', 'tgeq'):                          # t1 (= tau) lies below the leaving successor of row m
            sj = []
            for j in range(NO):
                for z in range(n):
                    if not le[m][z]: continue
                    for s_ in range(n):
                        if le[m][s_] or not le[t1][s_]: continue
                        t = v('lv', j, z, s_); sj.append(t); add([-t, it(m, j, z)]); add([-t, it(m, j + 1, s_)])
            add(sj)
        if MODE != 'sel' and 'noU' not in FL:                  # universality over C'(m) \ {c0}
            for c in atoms:
                if c != c0 and c != t1 and le[c][m]: add([-cp[c]] + geq(c, c0))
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
            Cp = [c for c in atoms if le[c][m] and any(phi[X] == c for X in hi)]
            PJ = [z for z in Zs if h[z] == 2 and sum(le[c][z] for c in cols) >= 2]
            ok = a_of(L, F, bot) == bot and all(h[z] <= 2 for z in Zs) and ('noN1' in FL or any(h[z] == 2 for z in Zs))
            ok = ok and all(lamf(c) is not None for c in cols if not ('noLandO' in FL and c in others))
            ok = ok and all(lamf(z) is not None for z in PJ if not ('noPJ' in FL and z != m) and not ('noZm' in FL and z == m))
            ok = ok and all(not le[F[c][y]][c] for c in cols for y in hi
                            if not ((c == c0 and 'noTb0' in FL) or (c == t1 and 'noTb1' in FL) or (c in others and 'noTbO' in FL)))
            ok = ok and ('noCol0' in FL or c0 in cols) and ('noZm' in FL or m in PJ) and ('noLam0' in FL or lamf(c0) == m) and le[c0][m]
            ok = ok and ('noLandM' in FL or (lamf(m) is not None and not le[lamf(m)][m]))
            if MODE in ('leaf', 'sel', 'tleaf', 'tgeq'): ok = ok and ('noCp' in FL or t1 in Cp) and (le[c0][lamf(t1)] if MODE == 'tgeq' else lamf(t1) == c0) and ('notm' not in FL or lamf(t1) != m) and ('TbT' not in FL or all(not le[F[t1][yy]][t1] for yy in hi))
            if MODE in ('tleaf', 'tgeq'):
                dm = desc(m); j_ = max(k for k in range(len(dm)) if le[m][dm[k]]); ok = ok and le[t1][dm[j_ + 1]]
            if MODE != 'sel' and 'noU' not in FL: ok = ok and all(lamf(c) is not None and le[c0][lamf(c)] for c in Cp if c != c0 and c != t1)
            assert ok, 'SAT/replay mismatch'
            an = dict(c0=c0, m=m, t1=t1, Cp=Cp, lam={c: lamf(c) for c in Cp}, lam_m=lamf(m), lam_c0=lamf(c0),
                      univ_fail=[c for c in Cp if c != c0 and not (lamf(c) is not None and le[c0][lamf(c)])])
            found = (conf, F, an); S.delete(); break
        S.delete()
    if found:
        tot['SAT'] += 1; dump.append(dict(sets=L.S, F=found[1], conf=list(found[0]), anatomy={k: (v_ if not isinstance(v_, dict) else {str(a): b for a, b in v_.items()}) for k, v_ in found[2].items()}))
        a_ = found[2]; print(f'  lattice n={n} h={L.height}: SAT conf {found[0]} |C\'(m)|={len(a_["Cp"])} univ_fail={a_["univ_fail"]} lam={a_["lam"]} lam(m)={a_["lam_m"]}', flush=True)
    else:
        tot['UNSAT'] += 1; print(f'  lattice n={n} h={L.height}: UNSAT ({len(confs)} confs)', flush=True)
print(MODE, args, sorted(FL), tot)
if dump: json.dump(dump, open(f'leaf_{MODE}_{"_".join(args)}_{"_".join(sorted(FL))}.json', 'w'))
