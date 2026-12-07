r"""brief run 31: kfl_probe.py = uhb_probe.py (dd30027) + the columns documented in make_kfl_probe.py; only the
new columns are accepted.  Original docstring follows.
§34.3z³¹³ (worker): second, independent encoding of UHB (§310), one-hot (uc_probe.py uses down-set ideals).
Written from the statement.  One SAT call per lattice; every SAT model replayed by `replay` (plain Python, full table F).

World W: rows of height <= 2 are one-hot variables, monotone in both arguments; rows of height >= 3 are the constant top
  (WLOG).  a(bot) = bot (no y != bot with y <= phi(y)); ZT; n1 (some height-2 element of Z); h(top) >= 3; colour =
  atom of Z that is a phi-value; colours unbounded in Z; pair-join (PJ) = height-2 element of Z above two colours, some
  PJ exists; colour rows land, with Tb (F(c, y) not <= c at high y) and ColourGain (a colour d != c below lambda(c));
  PJ rows land; NoFix (no atom q of Z landing at p outside Z with phi(p) = q).
Bad pair: colours c != c' with no colour below both landings.  Frontier of (c, c'): with u_j, v_k the descents, the
  landings lambda(c), lambda(c') and every height-<=2 meet u_j ^ v_k with u_j, v_k high (j < i(c), k < i(c')) whose
  index parents u_{j-1} ^ v_k and u_j ^ v_{k-1} are high (j, k >= 1).
Columns (SAT = the column has a model):
  V0   W and some bad pair (hint fails)
  UHB  V0 + D_p (row m lands, lambda(m) not <= m) at every PJ on the frontier of every bad pair   (SAT = UHB fails)
  UHH  mutant: D_p only at the interior frontier corners (landings dropped)
  UHL  mutant: D_p only at the landings of bad colours
  SCL  SelfClose: D_p at the landings of bad self-colours and the interior frontier of bad pairs containing one
  KJs / KJn  D_p at the joins of K-edge bad pairs whose edge source c (c' <= lambda(c)) is / is not a self-colour (§325)
  KP   per-pair KClose: a selected K-edge bad pair with D_p at its own join only (§325)
  K123 / KX  D_p at the joins of K-edge bad pairs whose edge source lands in Z (types i-iii) / outside Z (iv)
  KS   D_p at the joins of K-edge bad pairs and at every star landing (brief run 28; selfStar); KJ, SL halves
  DD   D_p at every bad-pair join of height 2 in Z and at every PLS-configured landing (brief run 27); DJ, DPL halves
  drop flags noNF noTb noCG noUnb (NoFix / Tb at colour rows / ColourGain at colour rows / unboundedness)
  flags noStar (no star configuration), noKedge (no bad pair is a K-edge) — §319; noSelf (no colour c <= lambda(c)) — §320; noSelfStar (no star at a self-colour landing) — §321
  flag wplus: the world W+ (every Z row lands; Tb, ColourGain at non-PJ rows of Z)
  flag selfBad: some colour of a bad pair lies below its own landing
  flag noSelfBad: no colour of a bad pair lies below its own landing (§314 case split)
  python3 uhb_probe.py COLS corpus... [maxn N] [noSelfBad]"""
import sys, itertools, json, collections, os, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'separation'))
from pysat.solvers import Cadical153
from planted_lat import lattices
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check31 import check31

DROP = set()                                             # world-weakening flags (noNF noTb noCG noUnb), set by main
def replay(L, F, noSelfBad=False, selfBad=False, wplus=False, noStar=False, noKedge=False, noSelf=False, noSelfStar=False):
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Z = {y for y in range(n) if phi[y] == bot}
    def desc(x):
        s = [top]
        while F[x][s[-1]] not in s: s.append(F[x][s[-1]])
        return s
    def li(x): return next((j for j, y in enumerate(desc(x)) if h[y] <= 2), None)
    def lam(x): j = li(x); return None if j is None else desc(x)[j]
    atoms = [a for a in range(n) if h[a] == 1]; hi = [y for y in range(n) if h[y] > 2]
    cols = [a for a in atoms if a in Z and any(phi[w] == a for w in range(n))]
    PJ = {m for m in Z if h[m] == 2 and sum(le[c][m] for c in cols) >= 2}
    ok = all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n) for y2 in range(n) if le[y][y2])
    ok &= not any(y != bot and le[y][phi[y]] for y in range(n)) and all(h[y] <= 2 for y in Z) and any(h[y] == 2 for y in Z) and h[top] >= 3
    ok &= ('noUnb' in DROP or not any(all(le[c][z] for c in cols) for z in Z)) and bool(PJ)
    ok &= all(lam(c) is not None and ('noTb' in DROP or all(not le[F[c][y]][c] for y in hi)) and ('noCG' in DROP or any(le[d][lam(c)] and d != c for d in cols)) for c in cols)
    ok &= all(lam(m) is not None for m in PJ)
    ok &= 'noNF' in DROP or not any(h[q] == 1 and lam(q) is not None and lam(q) not in Z and phi[lam(q)] == q for q in Z)
    if wplus:
        cg = lambda x: lam(x) is not None and any(le[e][lam(x)] and not le[e][x] for e in cols)
        ok &= all(lam(x) is not None for x in Z) and all(all(not le[F[x][y]][x] for y in hi) for x in Z if x != bot and x not in PJ)
        ok &= all(cg(x) for x in Z if x not in PJ)
    if not ok: return dict(W=False)
    K = {c: {d for d in cols if le[d][lam(c)]} for c in cols}
    bad = [(c, d) for c, d in itertools.combinations(cols, 2) if not (K[c] & K[d])]
    if noSelfBad and any(le[x][lam(x)] for P in bad for x in P): return dict(W=False)
    if selfBad and not any(le[x][lam(x)] for P in bad for x in P): return dict(W=False)
    inner, ends = set(), set(); innerS, endS = set(), set()
    for c, d in bad:
        u, w = desc(c), desc(d); I, J = li(c), li(d); ends |= {lam(c), lam(d)}; sp = le[c][lam(c)] or le[d][lam(d)]
        endS |= {lam(x) for x in (c, d) if le[x][lam(x)]}
        for j in range(1, I):
            for k in range(1, J):
                z = L.meet[u[j]][w[k]]
                if h[z] <= 2 and h[L.meet[u[j - 1]][w[k]]] > 2 and h[L.meet[u[j]][w[k - 1]]] > 2:
                    inner.add(z)
                    if sp: innerS.add(z)
    dp = lambda m: lam(m) is not None and not le[lam(m)][m]
    DJok = all(dp(L.join[c][d]) for c, d in bad if h[L.join[c][d]] == 2 and L.join[c][d] in Z)
    DPok = all(dp(lam(c0)) for c0 in cols if lam(c0) in Z and h[lam(c0)] == 2 and le[c0][lam(c0)]
               and all(le[c0][lam(t)] for t in cols if t != c0 and le[t][lam(c0)] and any(phi[X] == t for X in hi)))
    KJok = all(dp(L.join[c][d]) for c, d in bad if h[L.join[c][d]] == 2 and L.join[c][d] in Z and (le[d][lam(c)] or le[c][lam(d)]))
    hcs = {t for t in atoms if any(phi[X] == t for X in hi)}
    def star(m):
        S_ = [q for q in atoms if le[q][m] and lam(q) == m]
        return bool(S_) and all(any(le[q][lam(t)] for q in S_) for t in hcs if le[t][m] and t not in S_)
    stars = [m for m in Z if h[m] == 2 and star(m)]
    kedge = [(c, d) for c, d in bad if le[d][lam(c)] or le[c][lam(d)]]
    if (noStar and stars) or (noKedge and kedge) or (noSelf and any(le[c][lam(c)] for c in cols)): return dict(W=False)
    if noSelfStar and any(m in stars for m in {lam(c) for c in cols if le[c][lam(c)]}): return dict(W=False)
    SLok = all(dp(m) for m in stars)
    viol = [m for m in PJ if not dp(m)]
    return dict(W=True, V0=bool(bad), UHB=bool(bad) and all(dp(m) for m in PJ if m in inner | ends),
                UHH=bool(bad) and all(dp(m) for m in PJ if m in inner), UHL=bool(bad) and all(dp(m) for m in PJ if m in ends),
                KJs=bool(bad) and all(dp(L.join[c][d]) for c, d in bad for a_, b_ in ((c, d), (d, c)) if h[L.join[c][d]] == 2 and L.join[c][d] in Z and le[b_][lam(a_)] and le[a_][lam(a_)]),
                KJn=bool(bad) and all(dp(L.join[c][d]) for c, d in bad for a_, b_ in ((c, d), (d, c)) if h[L.join[c][d]] == 2 and L.join[c][d] in Z and le[b_][lam(a_)] and not le[a_][lam(a_)]),
                KP=bool(bad) and any(h[L.join[c][d]] != 2 or L.join[c][d] not in Z or dp(L.join[c][d]) for c, d in bad if le[d][lam(c)] or le[c][lam(d)]),
                K123=bool(bad) and all(dp(L.join[c][d]) for c, d in bad if h[L.join[c][d]] == 2 and L.join[c][d] in Z and ((le[d][lam(c)] and lam(c) in Z) or (le[c][lam(d)] and lam(d) in Z))),
                KX=bool(bad) and all(dp(L.join[c][d]) for c, d in bad if h[L.join[c][d]] == 2 and L.join[c][d] in Z and ((le[d][lam(c)] and lam(c) not in Z) or (le[c][lam(d)] and lam(d) not in Z))),
                KS=bool(bad) and KJok and SLok, KJ=bool(bad) and KJok, SL=bool(bad) and SLok, stars=stars,
                DD=bool(bad) and DJok and DPok, DJ=bool(bad) and DJok, DPL=bool(bad) and DPok,
                SCL=bool(bad) and all(dp(m) for m in PJ if m in innerS | endS),
                viol=viol, bad=bad, lam={c: lam(c) for c in cols})

def main():
    COLS = sys.argv[1].split(','); args = sys.argv[2:]; maxn = None
    for d_ in ('noNF', 'noTb', 'noCG', 'noUnb'):
        if d_ in args: DROP.add(d_); args = [a for a in args if a != d_]
    FLG = ('noSelfBad', 'selfBad', 'wplus', 'noStar', 'noKedge', 'noSelf', 'noSelfStar'); NSB, SB, WP, NST, NKE, NSF, NSS = (a in args for a in FLG); args = [a for a in args if a not in FLG]
    if 'maxn' in args: i = args.index('maxn'); maxn = int(args[i + 1]); args = args[:i] + args[i + 2:]
    assert args[0] != 'planted' or len(args) == 6, ('unknown arguments', args)
    assert all(c in ('V0K', 'KFL', 'KFLc', 'FLA', 'KFH', 'V0P', 'KUP', 'UP', 'SKC', 'SKU', 'KP', 'KJ', 'V2S', 'V2C', 'TCF', 'TCJ', 'SKUL') for c in COLS), COLS
    assert 'noNF' in DROP and 'noCG' in DROP, 'run kfl_probe with noNF noCG (worlds are switched on per column)'
    print(f'uhb_probe {COLS} corpus {args} maxn {maxn} | per lattice: exists F | SAT = the column has a model', flush=True)
    tot = {c: collections.Counter() for c in COLS}; dump = collections.defaultdict(list)
    ONLY = os.environ.get('ONLY')                         # brief run 31: ONLY=lo-hi processes lattice indices lo..hi-1 (split corpora)
    for li_, L in enumerate(lattices(args)):
        if ONLY and not (int(ONLY.split('-')[0]) <= li_ < int(ONLY.split('-')[1])): continue
        n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
        if h[top] < 3 or (maxn and n > maxn): continue
        t0 = time.time()
        low = [x for x in range(n) if h[x] <= 2]; hi = [y for y in range(n) if h[y] > 2]; atoms = [x for x in range(n) if h[x] == 1]
        two = [x for x in range(n) if h[x] == 2]; NJ = h[top]
        S = Cadical153(); V = {}
        def v(*k):
            if k not in V: V[k] = len(V) + 1
            return V[k]
        add = S.add_clause; T = v('T'); add([T])
        def f(x, y, u):
            if h[x] > 2: return T if u == top else -T
            return v('f', x, y, u)
        for x in low:
            for y in range(n):
                ls = [f(x, y, u) for u in range(n)]; add(ls)
                for p, q in itertools.combinations(ls, 2): add([-p, -q])
                for y2 in L.covers_up[y]:
                    for u in range(n): add([-f(x, y, u)] + [f(x, y2, w) for w in range(n) if le[u][w]])
                for x2 in L.covers_up[x]:
                    for u in range(n): add([-f(x, y, u)] + [f(x2, y, w) for w in range(n) if le[u][w]])
        Z = lambda y: f(bot, y, bot)
        for y in range(n):
            if y != bot:
                for u in range(n):
                    if le[y][u]: add([-f(bot, y, u)])
            if h[y] > 2: add([-Z(y)])
        add([Z(y) for y in two])
        col = {}
        for a in atoms:
            col[a] = v('col', a); ws = [f(bot, w, a) for w in range(n)]
            add([-col[a], Z(a)]); add([-col[a]] + ws); [add([col[a], -Z(a), -w]) for w in ws]
        for z in (low if 'noUnb' not in DROP else []): add([-Z(z)] + [col[c] for c in atoms if not le[c][z]])
        pj = {}
        for m in two:
            pj[m] = v('pj', m); ws = []
            for c, c2 in itertools.combinations([a for a in atoms if le[a][m]], 2):
                w = v('pjw', m, c, c2); ws.append(w); add([-w, col[c]]); add([-w, col[c2]]); add([pj[m], -Z(m), -col[c], -col[c2]])
            add([-pj[m], Z(m)]); add([-pj[m]] + ws)
        add(list(pj.values()) or [-T])
        def it(x, j, w): return v('it', x, j, w)
        built = set()
        def build(x):
            if x in built: return
            built.add(x)
            for w in range(n): add([it(x, 0, w)] if w == top else [-it(x, 0, w)])
            for j in range(NJ):
                for w in range(n):
                    for u in range(n): add([-it(x, j, w), -f(x, w, u), it(x, j + 1, u)])
                for w, w2 in itertools.combinations(range(n), 2): add([-it(x, j + 1, w), -it(x, j + 1, w2)])
        def highat(x, j):                                    # d_j(x) is high
            k = ('hiat', x, j)
            if k not in V:
                build(x); w = v(*k); hs = [it(x, j, q) for q in hi]; add([-w] + hs); [add([w, -q]) for q in hs]
            return V[k]
        def lam(x, p):                                       # lambda(x) = p
            k = ('lam', x, p)
            if k not in V:
                build(x); w = v(*k); ts = []
                for j in range(1, NJ + 1):
                    t = v('lt', x, j, p); ts.append(t); add([-t, it(x, j, p)]); add([-t, highat(x, j - 1)])
                    add([t, -it(x, j, p), -highat(x, j - 1)]); add([-t, w])
                add([-w] + ts)
            return V[k]
        def lands(x): return [lam(x, p) for p in low]
        def RB(x, d):                                        # colour d below lambda(x)
            k = ('RB', x, d)
            if k not in V:
                w = v(*k); ls = [lam(x, p) for p in low if le[d][p]]; add([-w, col[d]]); add([-w] + ls)
                for l in ls: add([w, -col[d], -l])
            return V[k]
        for c in atoms:
            add([-col[c]] + lands(c))
            for y in hi:
                for u in range(n):
                    if le[u][c] and 'noTb' not in DROP: add([-col[c], -f(c, y, u)])
            if 'noCG' not in DROP: add([-col[c]] + [RB(c, d) for d in atoms if d != c])
        for m in two: add([-pj[m]] + lands(m))
        for q in atoms:
            for p in (low if 'noNF' not in DROP else []): add([-Z(q), -lam(q, p), Z(p), -f(bot, p, q)])
        # bad pairs: selector (hint fails) and forced flag
        sel = []; bad = {}
        for c, c2 in itertools.combinations(atoms, 2):
            s = v('sel', c, c2); sel.append(s); add([-s, col[c]]); add([-s, col[c2]])
            for d in atoms: add([-s, -RB(c, d), -RB(c2, d)])
            b = v('bad', c, c2); bad[c, c2] = b
            add([b, -col[c], -col[c2]] + [v('both', c, c2, d) for d in atoms])
            for d in atoms: add([-v('both', c, c2, d), RB(c, d)]); add([-v('both', c, c2, d), RB(c2, d)])
        if NSB:                                              # no colour of a bad pair lies below its own landing
            for c in atoms:
                ib = v('inBad', c)
                for c2 in atoms:
                    if c2 != c: add([ib, -bad[min(c, c2), max(c, c2)]])
                add([-ib, -v('selfw', c)])
                ls = [lam(c, p) for p in low if le[c][p]]; sw = v('selfw', c); add([-sw] + ls); [add([sw, -l]) for l in ls]
        def selfw(c):                                        # row c lands at some p >= c (exact)
            k_ = ('selfw', c)
            if k_ not in V:
                w = v(*k_); ls = [lam(c, p) for p in low if le[c][p]]; add([-w] + ls); [add([w, -l]) for l in ls]
            return V[k_]
        if NSF:                                              # noSelf: no colour lies below its own landing
            for c in atoms: add([-col[c], -selfw(c)])
        if SB:                                               # some actually-bad pair has a self-colour member
            sbs = []
            for c, c2 in itertools.combinations(atoms, 2):
                for x in (c, c2):
                    w = v('sbsel', c, c2, x); sbs.append(w); add([-w, col[c]]); add([-w, col[c2]]); add([-w, selfw(x)])
                    for d in atoms: add([-w, -RB(c, d), -RB(c2, d)])
            add(sbs)
        if WP:                                               # W+: every Z row lands; Tb and ColourGain at the non-PJ rows of Z
            for x in low:
                add([-Z(x)] + lands(x))
                if x != bot:
                    for y in hi:
                        for u in range(n):
                            if le[u][x]: add([-Z(x)] + ([pj[x]] if x in pj else []) + [-f(x, y, u)])
                add([-Z(x)] + ([pj[x]] if x in pj else []) + [RB(x, d) for d in atoms if not le[d][x]])
        G = {k: v('g', k) for k in ('H', 'B', 'I', 'E', 'S', 'J', 'P', 'Kj', 'St', 'Kz', 'Kx', 'Kp', 'Ks', 'Kn')}
        for c, c2 in itertools.combinations(atoms, 2):        # KJs / KJn (§325): K-edge joins by self / non-self edge source
            z = L.join[c][c2]
            if h[z] != 2: continue
            for a_, b_ in ((c, c2), (c2, c)):
                for gk, slit in (('Ks', [-selfw(a_)]), ('Kn', [selfw(a_)])):
                    cond = [-G[gk], -bad[c, c2], -Z(z), -RB(a_, b_)] + slit
                    add(cond + lands(z))
                    for p2 in low:
                        if le[p2][z]: add(cond + [-lam(z, p2)])
        kps = []                                             # KP (§325): a selected actually-bad K-edge pair, D_p at its own join
        for c, c2 in itertools.combinations(atoms, 2):
            z = L.join[c][c2]
            for a_, b_ in ((c, c2), (c2, c)):
                w = v('kps', c, c2, a_); kps.append(w)
                add([-w, col[c]]); add([-w, col[c2]]); add([-w, RB(a_, b_)])
                for d in atoms: add([-w, -RB(c, d), -RB(c2, d)])
                if h[z] == 2:
                    add([-w, -Z(z)] + lands(z))
                    for p2 in low:
                        if le[p2][z]: add([-w, -Z(z), -lam(z, p2)])
        add([-G['Kp']] + kps)
        for c, c2 in itertools.combinations(atoms, 2):        # K-edge joins by type of the edge's source landing
            z = L.join[c][c2]
            if h[z] != 2: continue
            for a_, b_ in ((c, c2), (c2, c)):                # edge a_ -> b_ : b_ <= lambda(a_) = p
                for p in low:
                    if not le[b_][p]: continue
                    for gk, zlit in (('Kz', [-Z(p)]), ('Kx', [Z(p)])):   # Kz: lambda(a_) in Z (types i-iii); Kx: outside Z (iv)
                        cond = [-G[gk], -bad[c, c2], -Z(z), -lam(a_, p)] + zlit
                        add(cond + lands(z))
                        for p2 in low:
                            if le[p2][z]: add(cond + [-lam(z, p2)])
        for c, c2 in itertools.combinations(atoms, 2):        # KS (K): joins of K-edge bad pairs (h 2, in Z)
            z = L.join[c][c2]
            if h[z] == 2:
                for a_, b_ in ((c, c2), (c2, c)):            # K-edge b_ <= lambda(a_)
                    add([-G['Kj'], -bad[c, c2], -Z(z), -RB(a_, b_)] + lands(z))
                    for p in low:
                        if le[p][z]: add([-G['Kj'], -bad[c, c2], -Z(z), -RB(a_, b_), -lam(z, p)])
        for m in two:                                        # KS (S): star landings, forced flag with sound witnesses
            am = [q for q in atoms if le[q][m]]
            sw = []
            for t in am:
                w = v('stw', m, t); sw.append(w)
                add([-w] + [f(bot, X, t) for X in hi]); add([-w, -lam(t, m)])
                for q in am:                                 # no q with lambda(q) = m below lambda(t)
                    for p in low:
                        if le[q][p]: add([-w, -lam(q, m), -lam(t, p)])
            for q0 in am: add([v('stF', m), -Z(m), -lam(q0, m)] + sw)
            add([-G['St'], -v('stF', m)] + lands(m))
            for p in low:
                if le[p][m]: add([-G['St'], -v('stF', m), -lam(m, p)])
            if NST: add([-v('stF', m)])                       # noStar: every star flag false, so a witness is required
            if NSS:                                          # noSelfStar: no star at the landing of a self-colour
                for c in atoms:
                    if le[c][m]: add([-v('stF', m), -col[c], -lam(c, m)])
        if NKE:                                              # noKedge: no actually-bad pair is a K-edge
            for c, c2 in itertools.combinations(atoms, 2): add([-bad[c, c2], -RB(c, c2)]); add([-bad[c, c2], -RB(c2, c)])
        for c, c2 in itertools.combinations(atoms, 2):        # DD (J): bad-pair joins of height 2 in Z
            z = L.join[c][c2]
            if h[z] == 2:
                add([-G['J'], -bad[c, c2], -Z(z)] + lands(z))
                for p in low:
                    if le[p][z]: add([-G['J'], -bad[c, c2], -Z(z), -lam(z, p)])
        for c0 in atoms:                                     # DD (P): PLS-configured landings (forced flag, sound witnesses)
            for m in two:
                if not le[c0][m]: continue
                wit = []
                for t in atoms:
                    if t != c0 and le[t][m]:
                        w = v('plsw', c0, m, t); wit.append(w); add([-w] + [f(bot, X, t) for X in hi])
                        for p in low:
                            if le[c0][p]: add([-w, -lam(t, p)])                  # c0 not below lambda(t)
                fl = v('plsF', c0, m); add([fl, -col[c0], -lam(c0, m), -Z(m)] + wit)
                add([-G['P'], -fl] + lands(m))
                for p in low:
                    if le[p][m]: add([-G['P'], -fl, -lam(m, p)])
        add([-G['H']] + sel)
        # frontier flags: inner(z) forced at high-high meets with high index parents; end(z) forced at bad landings
        h3 = [y for y in range(n) if h[y] == 3]
        def up(x, j, u):                                     # u <= d_j(x), read off the one-hot iterate (exact)
            k = ('up', x, j, u)
            if k not in V:
                build(x); w = v(*k); ab = [it(x, j, a) for a in range(n) if le[u][a]]; add([-w] + ab); [add([w, -q]) for q in ab]
            return V[k]
        def mm(c, c2, j, k, u):                              # u <= u_j ^ v_k (exact)
            kk = ('mm', c, c2, j, k, u)
            if kk not in V:
                w = v(*kk); add([-w, up(c, j, u)]); add([-w, up(c2, k, u)]); add([w, -up(c, j, u), -up(c2, k, u)])
            return V[kk]
        def hmeet(c, c2, j, k):                              # u_j ^ v_k is high (exact): some height-3 element below it
            kk = ('hm', c, c2, j, k)
            if kk not in V:
                w = v(*kk); ms = [mm(c, c2, j, k, y) for y in h3]; add([-w] + ms); [add([w, -q]) for q in ms]
            return V[kk]
        for (c, c2), b in bad.items():
            build(c); build(c2)
            for j in range(1, NJ):
                for k in range(1, NJ):
                    for z in two:                            # z = u_j ^ v_k, u_j, v_k high, both index parents high
                        for x in (c, c2):
                            add([v('innerS', z), -b, -selfw(x), -highat(c, j), -highat(c2, k), -mm(c, c2, j, k, z)] +
                                [mm(c, c2, j, k, z2) for z2 in L.covers_up[z]] + [-hmeet(c, c2, j - 1, k), -hmeet(c, c2, j, k - 1)])
                        add([v('inner', z), -b, -highat(c, j), -highat(c2, k), -mm(c, c2, j, k, z)] +
                            [mm(c, c2, j, k, z2) for z2 in L.covers_up[z]] + [-hmeet(c, c2, j - 1, k), -hmeet(c, c2, j, k - 1)])
            for z in two:
                for x in (c, c2):
                    add([v('end', z), -b, -lam(x, z)])
                    if le[x][z]: add([v('endS', z), -b, -lam(x, z)])
        def dp(m, cond):
            add(cond + lands(m))
            for p in low:
                if le[p][m]: add(cond + [-lam(m, p)])
        for z in two:
            dp(z, [-G['B'], -v('inner', z), -pj[z]]); dp(z, [-G['B'], -v('end', z), -pj[z]])
            dp(z, [-G['I'], -v('inner', z), -pj[z]]); dp(z, [-G['E'], -v('end', z), -pj[z]])
            dp(z, [-G['S'], -v('innerS', z), -pj[z]]); dp(z, [-G['S'], -v('endS', z), -pj[z]])

        # ---------------- brief run 31 (kfl_probe) ----------------
        X = {k: v('x31', k) for k in ('cg', 'nf', 'w0', 'wp', 'nst')}
        for c in atoms: add([-X['cg'], -col[c]] + [RB(c, d) for d in atoms if d != c])
        for q in atoms:
            for p in low: add([-X['nf'], -Z(q), -lam(q, p), Z(p), -f(bot, p, q)])
        for x in low:
            if x == bot: continue
            add([-X['w0'], -Z(x)] + lands(x))
            for y in hi:
                for u in range(n):
                    if le[u][x]: add([-X['w0'], -Z(x), -f(x, y, u)])
        for x in low:
            add([-X['wp'], -Z(x)] + lands(x))
            if x != bot:
                for y in hi:
                    for u in range(n):
                        if le[u][x]: add([-X['wp'], -Z(x)] + ([pj[x]] if x in pj else []) + [-f(x, y, u)])
            add([-X['wp'], -Z(x)] + ([pj[x]] if x in pj else []) + [RB(x, d) for d in atoms if not le[d][x]])
        for m in two: add([-X['nst'], -v('stF', m)])
        fx = {}
        for q in atoms:                                      # fx[q] forced TRUE whenever q is mu-fixed
            fx[q] = v('fx31', q)
            for p in low: add([fx[q], -Z(q), -lam(q, p), Z(p), -f(bot, p, q)])
        SELS = {k: [] for k in ('V0K', 'KFL', 'FLA', 'KFH', 'KUP', 'UP')}
        for c, c2 in itertools.combinations(atoms, 2):
            build(c); build(c2)
            nl = v('nl31', c, c2)                            # no frontier link of (c, c2) is mu-fixed
            for j in (range(NJ) if set(COLS) & {'KFL', 'KFLc', 'FLA'} else []):   # clauses only when a column uses them
                for k in range(NJ):
                    lk = [-hmeet(c, c2, j, k), hmeet(c, c2, j + 1, k), hmeet(c, c2, j, k + 1)]
                    for Y in hi:
                        ym = [-mm(c, c2, j, k, Y)] + [mm(c, c2, j, k, Y2) for Y2 in L.covers_up[Y]]
                        for q in atoms: add([-nl] + lk + ym + [-f(bot, Y, q), -fx[q]])
            dpf = v('dpf31', c, c2)                          # D_p at every PJ of the frontier of (c, c2)
            for j in range(1, NJ):
                for k in range(1, NJ):
                    for z in two:
                        cond = [-dpf, -highat(c, j), -highat(c2, k), -mm(c, c2, j, k, z)] + [mm(c, c2, j, k, z2) for z2 in L.covers_up[z]] + \
                               [-hmeet(c, c2, j - 1, k), -hmeet(c, c2, j, k - 1), -pj[z]]
                        dp(z, cond)
            for z in two:
                for x in (c, c2): dp(z, [-dpf, -lam(x, z), -pj[z]])
            if 'SKUL' in COLS:                               # SKUL: also D_p at lambda(z) (a PJ) for every frontier PJ z
                dpl = v('dpl31', c, c2)
                for j in range(1, NJ):
                    for k in range(1, NJ):
                        for z in two:
                            cond = [-dpl, -highat(c, j), -highat(c2, k), -mm(c, c2, j, k, z)] + [mm(c, c2, j, k, z2) for z2 in L.covers_up[z]] + \
                                   [-hmeet(c, c2, j - 1, k), -hmeet(c, c2, j, k - 1), -pj[z]]
                            dp(z, cond)
                            for p in two:
                                if p != z: dp(p, cond + [-lam(z, p), -pj[p]])
                for z in two:
                    for x in (c, c2):
                        dp(z, [-dpl, -lam(x, z), -pj[z]])
                        for p in two:
                            if p != z: dp(p, [-dpl, -lam(x, z), -pj[z], -lam(z, p), -pj[p]])
            kedge = v('ke31', c, c2); add([-kedge, RB(c, c2), RB(c2, c)])
            nfe = v('nfe31', c, c2)                          # no mu-fixed atom below lambda(c) or lambda(c2)
            for x in ((c, c2) if 'KFH' in COLS else ()):
                for p in low:
                    for q in atoms:
                        if le[q][p]: add([-nfe, -lam(x, p), -fx[q]])
            for key, extra in (('V0K', [kedge]), ('KFL', [kedge, nl]), ('FLA', [nl]), ('KFH', [kedge, nfe]), ('KUP', [kedge, dpf]), ('UP', [dpf])):
                t = v('t31', key, c, c2); SELS[key].append(t)
                add([-t, col[c]]); add([-t, col[c2]])
                for d in atoms: add([-t, -RB(c, d), -RB(c2, d)])
                for e in extra: add([-t, e])
        # SinkKClose / SinkKUHB (brief run 31, lead): a nonempty forward-closed colour set S (closed under K)
        X.update({k: v('x31', k) for k in ('sne', 'skc', 'sku', 'skul')})
        sS = {c: v('s31', c) for c in atoms}
        for c in atoms:
            add([-sS[c], col[c]])
            for d in atoms:
                if d != c: add([-sS[c], -RB(c, d), sS[d]])
        add([-X['sne']] + [sS[c] for c in atoms])
        for c, c2 in itertools.combinations(atoms, 2):
            z = L.join[c][c2]
            for a_, b_ in ((c, c2), (c2, c)):
                if h[z] == 2: dp(z, [-X['skc'], -sS[c], -sS[c2], -bad[c, c2], -Z(z), -RB(a_, b_)])
                add([-X['sku'], -sS[c], -sS[c2], -bad[c, c2], -RB(a_, b_), v('dpf31', c, c2)])
                if 'SKUL' in COLS: add([-X['skul'], -sS[c], -sS[c2], -bad[c, c2], -RB(a_, b_), v('dpl31', c, c2)])
        X['two'] = v('x31', 'two'); tS = {c: v('t31s', c) for c in atoms}   # room: a second closed set, disjoint from S
        for c in atoms:
            add([-tS[c], col[c]]); add([-X['two'], -tS[c], -sS[c]])
            for d in atoms:
                if d != c: add([-tS[c], -RB(c, d), tS[d]])
        add([-X['two']] + [tS[c] for c in atoms])
        # TwoCycle (brief run 31, programme B): a 2-cycle of atom landings (colours c != d, lambda(c) = d, lambda(d) = c) in W0
        tc = {k: [] for k in ('V2C', 'TCF', 'TCJ')}
        for c, c2 in (itertools.combinations(atoms, 2) if set(COLS) & {'V2C', 'TCF', 'TCJ'} else []):
            base_ = [col[c], col[c2], lam(c, c2), lam(c2, c)]
            for key in tc:
                t = v('tc31', key, c, c2); tc[key].append(t)
                for b_ in base_: add([-t, b_])
            tF, tJ = v('tc31', 'TCF', c, c2), v('tc31', 'TCJ', c, c2)
            def nocert(z, cond):                             # row z (if in Z) is not a Cert1 row: no exit with exit colour <= z
                for p in low:
                    for q in atoms:
                        if le[q][z]: add(cond + [-Z(z), -lam(z, p), Z(p), -f(bot, p, q)])
            for j in range(1, NJ):                           # interior frontier corners (as in UHB), any low height
                for k in range(1, NJ):
                    for z in low:
                        if z == bot: continue
                        nocert(z, [-tF, -highat(c, j), -highat(c2, k), -mm(c, c2, j, k, z)] + [mm(c, c2, j, k, z2) for z2 in L.covers_up[z]] +
                               [-hmeet(c, c2, j - 1, k), -hmeet(c, c2, j, k - 1)])
            z = L.join[c][c2]
            if h[z] == 2: nocert(z, [-tJ])                   # mutant TCJ: a high join is never a Cert1 row (no clause)
        S31 = {k: v('S31', k) for k in SELS}
        for key, ts in tc.items(): S31[key] = v('S31', key); add([-S31[key]] + ts)
        for k_, ts in SELS.items(): add([-S31[k_]] + ts)
        GX = dict(V0K=[X['w0'], S31['V0K']], KFL=[X['w0'], S31['KFL']], KFLc=[X['w0'], X['cg'], S31['KFL']],
                  FLA=[X['w0'], S31['FLA']], KFH=[X['w0'], S31['KFH']],
                  V0P=[X['wp'], X['nf'], X['nst'], X['cg'], S31['V0K']], KUP=[X['wp'], X['nf'], X['nst'], X['cg'], S31['KUP']],
                  UP=[X['wp'], X['nf'], X['nst'], X['cg'], S31['UP']],
                  SKC=[X['wp'], X['nf'], X['nst'], X['cg'], X['sne'], X['skc']], SKU=[X['wp'], X['nf'], X['nst'], X['cg'], X['sne'], X['sku']],
                  V2S=[X['wp'], X['nf'], X['nst'], X['cg'], X['sne'], X['two']],
                  SKUL=[X['wp'], X['nf'], X['nst'], X['cg'], X['sne'], X['skul']],
                  V2C=[X['w0'], S31['V2C']] if 'V2C' in S31 else [], TCF=[X['w0'], S31['TCF']] if 'TCF' in S31 else [],
                  TCJ=[X['w0'], S31['TCJ']] if 'TCJ' in S31 else [],
                  KP=[G['H'], G['Kp'], X['wp'], X['nf'], X['nst'], X['cg']], KJ=[G['H'], G['Kj'], X['wp'], X['nf'], X['nst'], X['cg']])
        GU = dict(V0=['H'], UHB=['H', 'B'], UHH=['H', 'I'], UHL=['H', 'E'], SCL=['H', 'S'], DD=['H', 'J', 'P'], DJ=['H', 'J'], DPL=['H', 'P'], KS=['H', 'Kj', 'St'], KJ=['H', 'Kj'], SL=['H', 'St'], K123=['H', 'Kz'], KX=['H', 'Kx'], KP=['H', 'Kp'], KJs=['H', 'Ks'], KJn=['H', 'Kn'])
        row = []
        for cname in COLS:
            t1 = time.time(); r = S.solve(assumptions=GX[cname]); dt = time.time() - t1
            if r:
                M = set(l for l in S.get_model() if l > 0)
                F = [[(next(u for u in range(n) if V[('f', x, y, u)] in M) if h[x] <= 2 else top) for y in range(n)] for x in range(n)]
                rp = check31(L, F, cname); assert rp['ok'], ('SAT/replay mismatch', cname, rp)
                tot[cname]['SAT'] += 1; dump[cname].append(dict(sets=L.S, F=F, wit=rp['wit']))
                row.append(f'{cname}:SAT({dt:.0f}s wit {rp["wit"]})')
            else:
                tot[cname]['UNSAT'] += 1; row.append(f'{cname}:unsat({dt:.0f}s)')
        S.delete()
        print(f'  #{li_} n={n} H={L.height} enc {time.time() - t0:.0f}s ' + ' '.join(row), flush=True)
    print('TOTAL', COLS, args, {c: dict(tot[c]) for c in COLS}, flush=True)
    fl = sorted(DROP) + [n_ for n_, on in zip(FLG, (NSB, SB, WP, NST, NKE, NSF, NSS)) if on] + ([f'maxn{maxn}'] if maxn else [])
    for c, ms in dump.items(): json.dump(ms, open(f'kfl_{c}{"_" + os.environ["ONLY"] if os.environ.get("ONLY") else ""}_{"_".join(args)}{"_" + "_".join(fl) if fl else ""}.json', 'w'))

if __name__ == '__main__':
    main()
