r"""§34.3z³⁰⁹ (worker): second, independent encoding of brief run 25's probes (brief309/brief.md §6).
Written from the statements in the brief, not from brief309/probes/brief_probe.py or hint_probe.py.

ENCODING (order / down-set; hint_probe.py and brief_probe.py use one-hot values):
  rows x of height <= 2: b(x,y,u) <-> u <= F(x,y); {u : b(x,y,u)} is a principal ideal (contains bot, down-closed along
    covers, closed under binary joins).  Monotone: b(x,y,u) -> b(x,y',u) for y' covering y, -> b(x',y,u) for x' covering x.
  rows of height >= 3 are the constant top (WLOG: no hypothesis mentions them; top keeps monotonicity).
  descents: D(x,j,u) <-> u <= d_j(x), d_0 = top, d_{j+1} = F(x,d_j), j <= h(top); e(x,j,z) <-> d_j = z is read off D
    (z in D, no upper cover of z in D); D(x,j+1,u) <-> b(x,z,u) under e(x,j,z).
  low(x,j) <-> no height-3 element below d_j; lands(x) <-> low(x,h(top)); LD(x,u) <-> x lands and u <= lambda(x).
WORLD W (brief §1): a(bot) = bot (no y != bot with y <= phi(y)); ZT; n1; h(top) >= 3; colour = atom of Z that is a
  phi-value; colours unbounded in Z; some pair-join (height-2 element of Z above two colours); colour rows land, Tb
  (F(c,y) not <= c at every high y), ColourGain (a colour d != c below lambda(c)); pair-join rows land; NoFix (no atom q of
  Z landing at p outside Z with phi(p) = q).
  W+ adds: every row of Z lands; Tb at every row of Z other than bot and the pair-joins; ColourGain at every non-PJ row of Z.
D_p at m: m lands and lambda(m) not <= m.  bad pair: colours c != c' with no colour below both landings (hint fails there).
COLUMNS (per lattice: exists F; SAT = the column's hypotheses have a model):
  V0  W, hint fails                                           (vacuity of UC's world)
  M1  W, hint fails, D_p at every height-2 element of Z that is a colour-row landing and whose row lands (DpL, §308 form)
  M2  W, DpL, D_p at every pair-join above a colour-row atom landing (PairSelfLoc; refuted at H 8 in §308)
  UC  W, hint fails, D_p at every pair-join that is a staircase corner d_j(c) meet d_k(c'), j <= i(c), k <= i(c'),
      of SOME bad pair (c, c')                                (SAT = UC fails)
  PS  W, D_p at every pair-join                               (SAT = PairSelf fails)
  JD  W, D_p at every pair-join below the join of all colour-row landings   (SAT = JoinDp fails)
  PH  W+, hint fails                                          (SAT = hint fails in W+)
  PC  W+, hint fails, UC                                      (SAT = UC fails in W+)
  UP  per-pair UHB: D_p at the frontier pair-joins of the selected bad pair only (SAT = per-pair UHB fails)
  UHH UH without the landings; UHL UH with the landings only; UHB = boundary low corners (both meet parents high) + landings; UHO boundary only
  drop flags (world weakening; checker follows): noNF noCG noTb noUnb noAbot; TbBad / CGBad = Tb / ColourGain only at colours in a bad pair; TbBadK = Tb at those and at colours below their landings;
  TbFr = Tb only at colours below a frontier corner (low corner with high meet parents, incl. the landings) of a bad pair; TbFrB adds the bad colours;
  cyc2 = some 2-cycle lambda(c) = c', lambda(c') = c of colour rows at atoms (made a selected pair, so UP applies to it);
  cyc3 = some 3-cycle c1 -> c2 -> c3 -> c1 of colour rows at atoms, with (c1, c2) selected
  UH  W, hint fails, D_p at every pair-join that is d_j(c) meet d_k(c') with j < i(c), k < i(c') (both high) for a bad
      pair, or is the landing of a colour in a bad pair      (SAT = UH fails; UH is a sub-family of UC, §309 anatomy)
BRIEF RUN 26 COLUMNS (colour digraph K: c -> e iff colour e <= lambda(c); a SINK is a strongly connected component of K
  with no edge leaving it; the encoding selects a root r and S = forward closure of r, every member reaching r):
  SB  W, a sink S containing a bad pair                       (hypothesis models of SK)
  SK  SB + D_p at every frontier pair-join of every bad pair INSIDE S   (SAT = SinkClose fails for that sink)
  SK1 W, a sink S and ONE selected bad pair P inside S, D_p at P's frontier pair-joins only (mutant: per-pair closure
      inside a sink; nearest refuted relative of SK, s311_cyc3_perpair_h8 is a model)  (SAT = per-pair-in-sink fails)
  C3  SB + every colour of S lands at an atom + |S| >= 3      (the pure-atom cycle branch, cycle length >= 3)
  M3  SK1 + every colour of S lands at an atom + |S| >= 3     (mutant on the C3 branch)
  NB  SK1's selection, D_p at the frontier pair-joins of every bad pair inside N(P) = P's colours + K(c) + K(c')
      (SAT = NStep fails: the one-step K-neighbourhood of a bad pair inside a sink is clean)
  N3  NB + every colour of S lands at an atom + |S| >= 3      (NStep on the C3 branch; mutant M3)
  SUm W, hint fails, a sink S with NO bad pair inside          (hypothesis models of SU)
  SU  SUm + a colour e in S below every landing of S (Helly) + D_p at lambda(e) when lambda(e) is a pair-join
      (SAT = the W-form of certAtom_of_closedHint fails; expected UNSAT everywhere: a theorem check, not a conjecture)
Every definition variable that a hypothesis consumes is two-sided or forced true by its condition; every SAT model is
replayed by `check` below (plain Python on the full table F, from the definitions) and a mismatch aborts.
  python3 uc_probe.py COLS corpus... [part I P] [tag T] [maxn N] [Nge K]    COLS e.g. V0,M1,UC,PS
  python3 uc_probe.py replay FILE.json COL                  replay stored models (key 'sets', 'F') for column COL"""
import sys, itertools, json, time, collections, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'separation'))
from pysat.solvers import Cadical153
from planted_lat import lattices
import tight_probe as tp
ss = tp.ss

# ---------------------------------------------------------------- replay (definitions, no SAT)
def check(L, F, drop=frozenset()):
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Z = [y for y in range(n) if phi[y] == bot]; Zs = set(Z)
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lidx(x): return next((j for j, z in enumerate(desc(x)) if h[z] <= 2), None)
    def lam(x):
        j = lidx(x); return None if j is None else desc(x)[j]
    atoms = [x for x in range(n) if h[x] == 1]; hi = [y for y in range(n) if h[y] > 2]
    mono = all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n) for y2 in range(n) if le[y][y2])
    abot = not any(y != bot and le[y][phi[y]] for y in range(n))       # a(bot) = gfp phi = bot
    cols = [c for c in atoms if c in Zs and any(phi[w] == c for w in range(n))]
    PJ = [m for m in Z if h[m] == 2 and sum(le[c][m] for c in cols) >= 2]
    def tb(x): return all(not le[F[x][y]][x] for y in hi)
    def cg(x): return lam(x) is not None and any(le[d][lam(x)] and not le[d][x] for d in cols)
    def dp(m): return lam(m) is not None and not le[lam(m)][m]
    _land = all(lam(c) is not None for c in cols)
    cyc2 = [(c, d) for c, d in itertools.combinations(cols, 2) if _land and lam(c) == d and lam(d) == c]
    cyc3 = [tuple(sorted((a, lam(a)))) for a in cols if _land and h[lam(a)] == 1 and lam(a) in cols and h[lam(lam(a))] == 1
            and lam(lam(a)) in cols and lam(lam(lam(a))) == a and len({a, lam(a), lam(lam(a))}) == 3]
    _K = {c: {d for d in cols if le[d][lam(c)]} for c in cols} if _land else {}
    badc = {x for c, c2 in itertools.combinations(cols, 2) if _land and not (_K[c] & _K[c2]) for x in (c, c2)}
    frall = set()
    if _land:
        for c, c2 in itertools.combinations(cols, 2):
            if _K[c] & _K[c2]: continue
            u = desc(c)[:lidx(c) + 1]; v_ = desc(c2)[:lidx(c2) + 1]
            for j in range(len(u)):
                for k in range(len(v_)):
                    z = L.meet[u[j]][v_[k]]
                    if h[z] <= 2 and (j == 0 or h[L.meet[u[j - 1]][v_[k]]] > 2) and (k == 0 or h[L.meet[u[j]][v_[k - 1]]] > 2): frall.add(z)
    belowfr = {t for t in cols if any(le[t][z] for z in frall)}
    if 'TbFr' in drop: tbset = belowfr | (badc if 'TbFrB' in drop else set())
    elif 'TbBadK' in drop: tbset = badc | {d for x in badc for d in _K[x]}
    elif 'TbBad' in drop: tbset = badc
    else: tbset = set(cols)
    cgset = badc if 'CGBad' in drop else set(cols)
    W = ((cyc2 or 'cyc2' not in drop) and (cyc3 or 'cyc3' not in drop) and mono and (abot or 'noAbot' in drop) and h[top] >= 3 and all(h[z] <= 2 for z in Z) and any(h[z] == 2 for z in Z)
         and ('noUnb' in drop or not any(all(le[c][z] for c in cols) for z in Z)) and len(PJ) > 0
         and all(lam(c) is not None and ('noTb' in drop or c not in tbset or tb(c)) and ('noCG' in drop or c not in cgset or cg(c)) for c in cols)
         and all(lam(m) is not None for m in PJ)
         and ('noNF' in drop or not any(h[q] == 1 and lam(q) is not None and lam(q) not in Zs and phi[lam(q)] == q for q in Z)))
    Wp = W and all(lam(x) is not None for x in Z) and all(tb(x) for x in Z if x != bot and x not in PJ) \
        and all(cg(x) for x in Z if x not in PJ)
    if not all(lam(c) is not None for c in cols):
        return {c: False for c in COLS_ALL}, dict(note='a colour row does not land')
    K = {c: {d for d in cols if le[d][lam(c)]} for c in cols}
    bad = [(c, c2) for c, c2 in itertools.combinations(cols, 2) if not (K[c] & K[c2])]
    corners = set()
    for c, c2 in bad:
        u = desc(c)[:lidx(c) + 1]; v = desc(c2)[:lidx(c2) + 1]
        corners |= {L.meet[a][b] for a in u for b in v}
    hcorners = set(); hh = set(); bl = set(); bnd = set(); perfr = []; perfrd = {}
    for c, c2 in bad:
        u = desc(c)[:lidx(c)]; v_ = desc(c2)[:lidx(c2)]
        hh |= {L.meet[a][b] for a in u for b in v_}; bl |= {lam(c), lam(c2)}
        fr_ = {lam(c), lam(c2)}
        for j in range(1, len(u)):
            for k in range(1, len(v_)):
                if h[L.meet[u[j - 1]][v_[k]]] > 2 and h[L.meet[u[j]][v_[k - 1]]] > 2: bnd.add(L.meet[u[j]][v_[k]]); fr_.add(L.meet[u[j]][v_[k]])
        perfr.append(fr_); perfrd[c, c2] = fr_
    hcorners = hh | bl
    colland = {lam(c) for c in cols}
    atomland = {t for t in colland if h[t] == 1}
    J = bot
    for t in colland: J = L.join[J][t]
    DpL = all(lam(m) is None or dp(m) for m in colland if m in Zs and h[m] == 2)   # §308 form: free if row m does not land
    DpUp = all(dp(m) for m in PJ if any(le[t][m] for t in atomland))
    st = dict(W=W, Wp=Wp, hintfail=bool(bad), DpL=DpL, DpUp=DpUp, PS=all(dp(m) for m in PJ),
              UC=all(dp(m) for m in PJ if m in corners), UH=all(dp(m) for m in PJ if m in hcorners), UHH=all(dp(m) for m in PJ if m in hh), UHL=all(dp(m) for m in PJ if m in bl),
              UHB=all(dp(m) for m in PJ if m in bnd | bl), UP=any(all(dp(m) for m in PJ if m in frp) for P, frp in perfrd.items() if ('cyc2' not in drop or P in cyc2) and ('cyc3' not in drop or P in cyc3)), UHO=all(dp(m) for m in PJ if m in bnd), JD=all(dp(m) for m in PJ if le[m][J]))
    col = dict(V0=W and st['hintfail'], M1=W and st['hintfail'] and DpL, M2=W and DpL and DpUp,
               UC=W and st['hintfail'] and st['UC'], PS=W and st['PS'], JD=W and st['JD'],
               PH=Wp and st['hintfail'], PC=Wp and st['hintfail'] and st['UC'], UH=W and st['hintfail'] and st['UH'],
               **{k: W and st['hintfail'] and st[k] for k in ('UHH', 'UHL', 'UHB', 'UHO', 'UP')})
    reach = {}
    for c in cols:
        seen = set(); stk = [c]
        while stk:
            x = stk.pop()
            for e_ in K[x]:
                if e_ != x and e_ not in seen: seen.add(e_); stk.append(e_)
        reach[c] = seen
    sinks = []
    for c in cols:
        Sc = frozenset({c} | reach[c])
        if all(x == c or c in reach[x] for x in Sc) and Sc not in sinks: sinks.append(Sc)
    sinkBad = {S_: [P for P in bad if set(P) <= S_] for S_ in sinks}
    clean = lambda P: all(dp(m) for m in PJ if m in perfrd[P])
    C3s = [S_ for S_ in sinks if len(S_) >= 3 and all(h[lam(c)] == 1 for c in S_) and sinkBad[S_]]
    nob = [S_ for S_ in sinks if not sinkBad[S_]]
    hf = W and st['hintfail']
    col.update(SB=hf and any(sinkBad[S_] for S_ in sinks),
               SK=hf and any(sinkBad[S_] and all(clean(P) for P in sinkBad[S_]) for S_ in sinks),
               SK1=hf and any(clean(P) for S_ in sinks for P in sinkBad[S_]),
               C3=hf and bool(C3s), M3=hf and any(clean(P) for S_ in C3s for P in sinkBad[S_]),
               NB=hf and any(all(clean(Q) for Q in bad if set(Q) <= ({P[0], P[1]} | K[P[0]] | K[P[1]])) for S_ in sinks for P in sinkBad[S_]),
               N3=hf and any(all(clean(Q) for Q in bad if set(Q) <= ({P[0], P[1]} | K[P[0]] | K[P[1]])) for S_ in C3s for P in sinkBad[S_]),
               SUm=hf and bool(nob),
               SU=hf and any(any(lam(e_) not in PJ or dp(lam(e_)) for e_ in S_ if all(e_ in K[c] for c in S_)) for S_ in nob))
    viol = [m for m in Z if h[m] == 2 and lam(m) is not None and le[lam(m)][m]]
    tb_ = desc(bot); nz = [t for t in tb_ if t != bot]; d = nz[-1] if nz else None
    info = dict(st=st, cols=cols, PJ=PJ, violIn=dict(hh=[m in hh for m in viol], bl=[m in bl for m in viol], bnd=[m in bnd for m in viol]), lam={c: lam(c) for c in cols}, bad=bad, viol=viol, J=J,
                violOnCorner=[m in corners for m in viol], N=tb_.index(d) if d is not None else None,
                hd=h[d] if d is not None else None,
                Cm=max((sum(le[c][m] for c in cols) for m in PJ), default=0),
                sinks=[sorted(S_) for S_ in sinks], sinkBad={tuple(sorted(S_)): sinkBad[S_] for S_ in sinks}, K={c: sorted(K[c]) for c in cols})
    return col, info

COLS_ALL = ('V0', 'M1', 'M2', 'UC', 'PS', 'JD', 'PH', 'PC', 'UH', 'UHH', 'UHL', 'UHB', 'UHO', 'UP', 'SB', 'SK', 'SK1', 'C3', 'M3', 'SUm', 'SU', 'NB', 'N3')
GUARDS = dict(UP={'H', 'Y'}, UHH={'H', 'R'}, UHL={'H', 'S'}, UHB={'H', 'B'}, UHO={'H', 'O'}, UH={'H', 'Q'}, V0={'H'}, M1={'H', 'L'}, M2={'L', 'U'}, UC={'H', 'C'}, PS={'P'}, JD={'J'}, PH={'H', 'X'}, PC={'H', 'C', 'X'},
              SB={'H', 'k', 'b'}, SK={'H', 'k', 'b', 's'}, SK1={'H', 'k', 'm'}, C3={'H', 'k', 'b', 't'}, M3={'H', 'k', 'm', 't'},
              SUm={'H', 'k', 'n'}, SU={'H', 'k', 'n', 'e'}, NB={'H', 'k', 'm', 'w'}, N3={'H', 'k', 'm', 'w', 't'})

def encode(L, need, nge=None, drop=frozenset()):
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    S = Cadical153(); V = {}
    def v(*k):
        if k not in V: V[k] = len(V) + 1
        return V[k]
    add = S.add_clause
    low = [x for x in range(n) if h[x] <= 2]; hi = [y for y in range(n) if h[y] > 2]; h3 = [y for y in range(n) if h[y] == 3]
    atoms = [x for x in range(n) if h[x] == 1]; two = [x for x in range(n) if h[x] == 2]
    g = {k: v('guard', k) for k in 'HLUCPJXQRSBOYkbsmtnew'}
    T = v('true'); add([T])
    def b(x, y, u):
        if h[x] > 2: return T
        if u == bot: return T
        return v('b', x, y, u)
    for x in low:                                               # principal ideals, monotone
        for y in range(n):
            for u in range(n):
                if u == bot: continue
                for u2 in L.covers_dn[u]:
                    if u2 != bot: add([-b(x, y, u), b(x, y, u2)])
                for y2 in L.covers_up[y]: add([-b(x, y, u), b(x, y2, u)])
                for x2 in L.covers_up[x]:
                    if h[x2] <= 2: add([-b(x, y, u), b(x2, y, u)])
            for u, u2 in itertools.combinations(range(1, n), 2):
                if not le[u][u2] and not le[u2][u]: add([-b(x, y, u), -b(x, y, u2), b(x, y, L.join[u][u2])])
    def eqv(x, y, p):                                           # F(x,y) = p
        k = ('eq', x, y, p)
        if k not in V:
            e = v(*k); ups = [b(x, y, p2) for p2 in L.covers_up[p]]
            add([-e, b(x, y, p)]); [add([-e, -w]) for w in ups]; add([e, -b(x, y, p)] + ups)
        return V[k]
    def Z(y): return v('Z', y)
    for y in range(n):                                          # Z(y) <-> no atom below phi(y)
        add([v('Z', y)] + [b(bot, y, a) for a in atoms])
        for a in atoms: add([-v('Z', y), -b(bot, y, a)])
        if y != bot and 'noAbot' not in drop: add([-b(bot, y, y)])   # a(bot) = bot
        if h[y] > 2: add([-Z(y)])                               # ZT
    add([Z(y) for y in two])                                    # n1
    col = {}
    for c in atoms:                                             # colours
        col[c] = v('col', c); ws = [eqv(bot, w, c) for w in range(n)]
        add([-col[c], Z(c)]); add([-col[c]] + ws); [add([col[c], -Z(c), -w]) for w in ws]
    for z in (low if 'noUnb' not in drop else []): add([-Z(z)] + [col[c] for c in atoms if not le[c][z]])      # unbounded
    pj = {}
    for m in two:
        pj[m] = v('pj', m); ws = []
        for c, c2 in itertools.combinations([a for a in atoms if le[a][m]], 2):
            w = v('pjw', m, c, c2); ws.append(w); add([-w, col[c]]); add([-w, col[c2]]); add([pj[m], -Z(m), -col[c], -col[c2]])
        add([-pj[m], Z(m)]); add([-pj[m]] + ws)
    add(list(pj.values()) or [-T])                              # some pair-join
    NJ = h[top]
    def D(x, j, u):
        if j == 0 or u == bot: return T
        return v('D', x, j, u)
    def e(x, j, z):
        k = ('e', x, j, z)
        if k not in V:
            w = v(*k); ups = [D(x, j, z2) for z2 in L.covers_up[z]]
            add([-w, D(x, j, z)]); [add([-w, -q]) for q in ups]; add([w, -D(x, j, z)] + ups)
        return V[k]
    for x in low:
        for j in range(NJ):
            for u in range(1, n):
                for u2 in L.covers_dn[u]:
                    if u2 != bot: add([-D(x, j + 1, u), D(x, j + 1, u2)])
            for z in range(n):
                ez = e(x, j, z)
                for u in range(1, n): add([-ez, -b(x, z, u), D(x, j + 1, u)]); add([-ez, b(x, z, u), -D(x, j + 1, u)])
    def lowv(x, j):
        k = ('low', x, j)
        if k not in V:
            w = v(*k); ds = [D(x, j, u) for u in h3]; [add([-w, -q]) for q in ds]; add([w] + ds)
        return V[k]
    def lands(x): return lowv(x, NJ)
    def first(x, j):
        k = ('first', x, j)
        if k not in V:
            w = v(*k)
            if j == 0: add([-w])
            else: add([-w, lowv(x, j)]); add([-w, -lowv(x, j - 1)]); add([w, -lowv(x, j), lowv(x, j - 1)])
        return V[k]
    def LD(x, u):                                               # x lands and u <= lambda(x)
        k = ('LD', x, u)
        if k not in V:
            w = v(*k); add([-w, lands(x)])
            for j in range(1, NJ + 1):
                f = first(x, j); add([-f, -D(x, j, u), w]); add([-f, D(x, j, u), -w])
        return V[k]
    def lam(x, p):                                              # lambda(x) = p
        k = ('lam', x, p)
        if k not in V:
            w = v(*k); ups = [LD(x, p2) for p2 in L.covers_up[p]]
            add([-w, LD(x, p)]); [add([-w, -q]) for q in ups]; add([w, -LD(x, p)] + ups)
        return V[k]
    def pre(x, j): return T if j == 0 else -lowv(x, j - 1)     # j <= i(x)
    def KK(x, d):                                               # colour d below lambda(x)
        k = ('K', x, d)
        if k not in V:
            w = v(*k); add([-w, col[d]]); add([-w, LD(x, d)]); add([w, -col[d], -LD(x, d)])
        return V[k]
    def notle(x, y, m): return [b(x, y, u) for u in range(n) if not le[u][m]]        # F(x,y) not <= m
    for c in atoms:                                             # colour rows: land, Tb, ColourGain
        add([-col[c], lands(c)])
        ib = [-v('inBad', c)]
        for c2 in atoms:
            if c2 != c: add([v('inBad', c), -v('bad', min(c, c2), max(c, c2))])
        for c2 in atoms: add([v('inBadK', c), -v('inBad', c2), -KK(c2, c)])
        for y in (hi if 'noTb' not in drop else []):
            if 'TbFr' in drop:
                add([-col[c], -v('belowFr', c)] + notle(c, y, c))
                if 'TbFrB' in drop: add([-col[c], -v('inBad', c)] + notle(c, y, c))
            elif 'TbBadK' in drop: add([-col[c], -v('inBad', c)] + notle(c, y, c)); add([-col[c], -v('inBadK', c)] + notle(c, y, c))
            else: add([-col[c]] + (ib if 'TbBad' in drop else []) + notle(c, y, c))
        if 'noCG' not in drop: add([-col[c]] + (ib if 'CGBad' in drop else []) + [KK(c, d) for d in atoms if d != c])
    for m in two: add([-pj[m], lands(m)])                       # pair-join rows land
    for q in (atoms if 'noNF' not in drop else []):             # NoFix
        for p in range(n):
            if h[p] <= 2: add([-Z(q), -lam(q, p), Z(p), -eqv(bot, p, q)])
    def dp(m, cond):                                            # cond -> m lands and lambda(m) not <= m
        add(cond + [lands(m)]); add(cond + [LD(m, u) for u in range(n) if not le[u][m]])
    # W+ (guard X)
    for x in low:
        add([-g['X'], -Z(x), lands(x)])
        if x != bot:
            for y in hi: add([-g['X'], -Z(x)] + ([pj[x]] if x in pj else []) + notle(x, y, x))
        add([-g['X'], -Z(x)] + ([pj[x]] if x in pj else []) + [KK(x, d) for d in atoms if not le[d][x]])
    # hint fails (guard H)
    sel = []; bad = {}
    for c, c2 in itertools.combinations(atoms, 2):
        s = v('sel', c, c2); sel.append(s); add([-s, col[c]]); add([-s, col[c2]])
        for d in atoms: add([-s, -KK(c, d), -KK(c2, d)])
        bad[c, c2] = v('bad', c, c2)                            # forced: bad pair -> bad
        add([bad[c, c2], -col[c], -col[c2]] + [v('both', c, c2, d) for d in atoms])
        for d in atoms: add([-v('both', c, c2, d), KK(c, d)]); add([-v('both', c, c2, d), KK(c2, d)])
    add([-g['H']] + sel)
    # DpL (guard L), DpUp (guard U), PairSelf (guard P)
    for m in two:
        for c in atoms: add([-g['L'], -Z(m), -col[c], -lam(c, m), -lands(m)] + [LD(m, u) for u in range(n) if not le[u][m]])
        for t in atoms:
            if le[t][m]:
                for c in atoms: dp(m, [-g['U'], -pj[m], -col[c], -lam(c, t)])
        dp(m, [-g['P'], -pj[m]])
    def Mv(c, c2, j, k, u):                                     # u <= d_j(c) meet d_k(c')
        kk = ('M', c, c2, j, k, u)
        if kk not in V:
            w = v(*kk); add([-w, D(c, j, u)]); add([-w, D(c2, k, u)]); add([w, -D(c, j, u), -D(c2, k, u)])
        return V[kk]
    # UC (guard C): ucd(z) forced true when z = d_j(c) meet d_k(c'), j <= i(c), k <= i(c'), (c, c') bad
    if 'C' in need:
        for (c, c2), bb in bad.items():
            for j in range(NJ + 1):
                for k in range(NJ + 1):
                    M = lambda u, c=c, c2=c2, j=j, k=k: Mv(c, c2, j, k, u)
                    for z in two:
                        add([v('ucd', z), -bb, -pre(c, j), -pre(c2, k), -M(z)] + [M(z2) for z2 in L.covers_up[z]])
        for z in two: dp(z, [-g['C'], -v('ucd', z), -pj[z]])
    if 'Q' in need:                                             # UH: high-high corners and bad-colour landings
        for (c, c2), bb in bad.items():
            for j in range(NJ):
                for k in range(NJ):
                    for z in two:
                        add([v('uhd', z), -bb, -pre(c, j + 1), -pre(c2, k + 1), -Mv(c, c2, j, k, z)] + [Mv(c, c2, j, k, z2) for z2 in L.covers_up[z]])
            for z in two:
                for x in (c, c2): add([v('uhd', z), -bb, -lam(x, z)])
        for z in two: dp(z, [-g['Q'], -v('uhd', z), -pj[z]])
    if 'cyc2' in drop:                                           # some 2-cycle of atom landings; it is a selected pair
        cy = []
        for c, c2 in itertools.combinations(atoms, 2):
            w = v('cyc', c, c2); cy.append(w); add([-w, col[c]]); add([-w, col[c2]]); add([-w, lam(c, c2)]); add([-w, lam(c2, c)])
            add([-w, v('sel', c, c2)])
        add(cy)
    if 'cyc3' in drop:                                           # some 3-cycle c1 -> c2 -> c3 -> c1 of atom landings; (c1, c2) selected
        cy = []
        for c1, c2, c3 in itertools.permutations(atoms, 3):
            w = v('cyc3', c1, c2, c3); cy.append(w)
            for x in (c1, c2, c3): add([-w, col[x]])
            add([-w, lam(c1, c2)]); add([-w, lam(c2, c3)]); add([-w, lam(c3, c1)]); add([-w, v('sel', min(c1, c2), max(c1, c2))])
        add(cy)
    if 'Y' in need:                                              # UP: frontier D_p for the SELECTED bad pair(s) only
        def hv3(c, c2, j, k):
            kk = ('hv', c, c2, j, k)
            if kk not in V:
                w = v(*kk); ms = [Mv(c, c2, j, k, u) for u in h3]; add([-w] + ms); [add([w, -m_]) for m_ in ms]
            return V[kk]
        for c, c2 in itertools.combinations(atoms, 2):
            ss_ = v('sel', c, c2)
            for j in range(NJ):
                for k in range(NJ):
                    for z in two:
                        if j >= 1 and k >= 1:
                            isz = [-Mv(c, c2, j, k, z)] + [Mv(c, c2, j, k, z2) for z2 in L.covers_up[z]]
                            add([v('upd', z), -ss_, -pre(c, j + 1), -pre(c2, k + 1), -hv3(c, c2, j - 1, k), -hv3(c, c2, j, k - 1)] + isz)
            for z in two:
                for x in (c, c2): add([v('upd', z), -ss_, -lam(x, z)])
        for z in two: dp(z, [-g['Y'], -v('upd', z), -pj[z]])
    if need & set('RSBO'):                                       # UH sub-families
        def hv(c, c2, j, k):                                     # d_j(c) meet d_k(c') is high
            kk = ('hv', c, c2, j, k)
            if kk not in V:
                w = v(*kk); ms = [Mv(c, c2, j, k, u) for u in h3]; add([-w] + ms); [add([w, -m_]) for m_ in ms]
            return V[kk]
        for (c, c2), bb in bad.items():
            for j in range(NJ):
                for k in range(NJ):
                    for z in two:
                        isz = [-Mv(c, c2, j, k, z)] + [Mv(c, c2, j, k, z2) for z2 in L.covers_up[z]]
                        add([v('hhd', z), -bb, -pre(c, j + 1), -pre(c2, k + 1)] + isz)
                        if j >= 1 and k >= 1:
                            add([v('bnd', z), -bb, -pre(c, j + 1), -pre(c2, k + 1), -hv(c, c2, j - 1, k), -hv(c, c2, j, k - 1)] + isz)
            for z in two:
                for x in (c, c2): add([v('bld', z), -bb, -lam(x, z)])
        for z in two:
            dp(z, [-g['R'], -v('hhd', z), -pj[z]]); dp(z, [-g['S'], -v('bld', z), -pj[z]])
            dp(z, [-g['B'], -v('bnd', z), -pj[z]]); dp(z, [-g['B'], -v('bld', z), -pj[z]]); dp(z, [-g['O'], -v('bnd', z), -pj[z]])
    if 'TbFr' in drop:                                           # belowFr(t) forced: t below a frontier corner of a bad pair
        def hv2(c, c2, j, k):
            kk = ('hv', c, c2, j, k)
            if kk not in V:
                w = v(*kk); ms = [Mv(c, c2, j, k, u) for u in h3]; add([-w] + ms); [add([w, -m_]) for m_ in ms]
            return V[kk]
        for (c, c2), bb in bad.items():
            for j in range(NJ + 1):
                for k in range(NJ + 1):
                    for z in low:
                        if z == bot: continue
                        isz = [-Mv(c, c2, j, k, z)] + [Mv(c, c2, j, k, z2) for z2 in L.covers_up[z]]
                        par = ([-hv2(c, c2, j - 1, k)] if j >= 1 else []) + ([-hv2(c, c2, j, k - 1)] if k >= 1 else [])
                        for t in atoms:
                            if le[t][z]: add([v('belowFr', t), -bb, -pre(c, j), -pre(c2, k)] + par + isz)
    # JoinDp (guard J): ub(e) -> e above every colour-row landing; bJ(m) forced unless some ub(e) with m not <= e
    if 'J' in need:
        for e_ in range(n):
            for c in atoms:
                for u in range(n):
                    if not le[u][e_]: add([-v('ub', e_), -col[c], -LD(c, u)])
        for m in two:
            add([v('bJ', m)] + [v('ub', e_) for e_ in range(n) if not le[m][e_]])
            dp(m, [-g['J'], -v('bJ', m), -pj[m]])
    if need & set('kbsmtnew'):                                    # brief run 26: sink of the colour digraph
        A = len(atoms)
        inS = {c: v('inS', c) for c in atoms}; rs = {c: v('rs', c) for c in atoms}
        add([-g['k']] + [rs[c] for c in atoms])
        for c, c2 in itertools.combinations(atoms, 2): add([-rs[c], -rs[c2]])   # exactly one root (bug fix: two roots let S exceed a sink)
        for c in atoms:
            add([-inS[c], col[c]]); add([-rs[c], inS[c]])
            for e_ in atoms:
                if e_ != c: add([-inS[c], -KK(c, e_), inS[e_]])          # forward-closed
            for t in range(A + 1):                                   # bk(c,t): c reaches the root within t steps in S
                if t == 0: add([-v('bk', c, 0), rs[c]]); add([-v('fw', c, 0), rs[c]]); continue
                axs = []; ays = []
                for e_ in atoms:
                    if e_ == c: continue
                    ax = v('ax', c, e_, t); axs.append(ax); add([-ax, KK(c, e_)]); add([-ax, inS[e_]]); add([-ax, v('bk', e_, t - 1)])
                    ay = v('ay', e_, c, t); ays.append(ay); add([-ay, KK(e_, c)]); add([-ay, inS[e_]]); add([-ay, v('fw', e_, t - 1)])
                add([-v('bk', c, t), v('bk', c, t - 1)] + axs); add([-v('fw', c, t), v('fw', c, t - 1)] + ays)
            add([-inS[c], v('bk', c, A)]); add([-inS[c], v('fw', c, A)])
        def actbad(w, c, c2):                                        # w -> (c, c2) is a bad pair inside S
            add([-w, inS[c]]); add([-w, inS[c2]]); add([-w, col[c]]); add([-w, col[c2]])
            for d_ in atoms: add([-w, -KK(c, d_), -KK(c2, d_)])
        def hv5(c, c2, j, k):
            kk = ('hv', c, c2, j, k)
            if kk not in V:
                w = v(*kk); ms = [Mv(c, c2, j, k, u) for u in h3]; add([-w] + ms); [add([w, -m_]) for m_ in ms]
            return V[kk]
        def frforce(tagv, cond, c, c2):                              # cond -> tagv(z) for every frontier pair-join z
            for j in range(NJ):
                for k in range(NJ):
                    if j >= 1 and k >= 1:
                        for z in two:
                            isz = [-Mv(c, c2, j, k, z)] + [Mv(c, c2, j, k, z2) for z2 in L.covers_up[z]]
                            add([v(tagv, z), -cond, -pre(c, j + 1), -pre(c2, k + 1), -hv5(c, c2, j - 1, k), -hv5(c, c2, j, k - 1)] + isz)
            for z in two:
                for x in (c, c2): add([v(tagv, z), -cond, -lam(x, z)])
        sbs = []; sss = []
        for c, c2 in itertools.combinations(atoms, 2):
            w = v('sb', c, c2); sbs.append(w); actbad(w, c, c2)
            w2 = v('ssel', c, c2); sss.append(w2); actbad(w2, c, c2)
            bS = v('bS', c, c2); add([bS, -inS[c], -inS[c2], -bad[c, c2]])   # forced when (c, c2) bad inside S
            if 's' in need: frforce('skd', bS, c, c2)
            if 'm' in need: frforce('sk1d', w2, c, c2)
            add([-g['n'], -inS[c], -inS[c2]] + [v('both', c, c2, d_) for d_ in atoms])   # no bad pair inside S
        add([-g['b']] + sbs); add([-g['m']] + sss)
        if 'w' in need:
            for c, c2 in itertools.combinations(atoms, 2):
                w2 = v('ssel', c, c2)
                for x in atoms:
                    if x in (c, c2): add([v('inN', x), -w2])
                    else: add([v('inN', x), -w2, -KK(c, x)]); add([v('inN', x), -w2, -KK(c2, x)])
            for c, c2 in itertools.combinations(atoms, 2):
                bN = v('bN', c, c2); add([bN, -v('inN', c), -v('inN', c2), -bad[c, c2], -col[c], -col[c2]])
                frforce('nbd', bN, c, c2)
            for z in two: dp(z, [-g['w'], -v('nbd', z), -pj[z]])
        for z in two:
            if 's' in need: dp(z, [-g['s'], -v('skd', z), -pj[z]])
            if 'm' in need: dp(z, [-g['m'], -v('sk1d', z), -pj[z]])
        tri = []
        for a1, a2, a3 in itertools.combinations(atoms, 3):
            w = v('tri', a1, a2, a3); tri.append(w); [add([-w, inS[x]]) for x in (a1, a2, a3)]
        add([-g['t']] + tri)
        for c in atoms: add([-g['t'], -inS[c]] + [lam(c, t_) for t_ in atoms])
        ues = []
        for e_ in atoms:
            u_ = v('ue', e_); ues.append(u_); add([-u_, inS[e_]])
            for c in atoms: add([-u_, -inS[c], KK(c, e_)])
            for m in two: dp(m, [-g['e'], -u_, -lam(e_, m), -pj[m]])
        add([-g['e']] + ues)
    if nge is not None: add([D(bot, nge, a) for a in atoms] if nge <= NJ else [-T])   # N >= nge: t_nge != bot
    def readF(model):
        Ms = set(l for l in model if l > 0)
        def val(x, y):
            if h[x] > 2: return top
            ins = [u for u in range(n) if u == bot or V[('b', x, y, u)] in Ms]
            return max(ins, key=lambda u: h[u])
        return [[val(x, y) for y in range(n)] for x in range(n)]
    return S, g, readF

def main():
    a = sys.argv[1:]
    if a[0] == 'replay':
        Ms = json.load(open(a[1])); Ms = Ms if isinstance(Ms, list) else [Ms]; cnt = collections.Counter()
        for m in Ms:
            F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
            colv, info = check(ss.Lat(m['sets']), F); cnt[colv[a[2]]] += 1
            print(f"  |L| {len(m['sets'])}: {a[2]} = {colv[a[2]]}  all {colv}  info {info}")
        print('replay', a[1], a[2], dict(cnt)); return
    COLS = a[0].split(','); args = a[1:]; part = None; tag = ''
    if 'part' in args: i = args.index('part'); part = (int(args[i + 1]), int(args[i + 2])); args = args[:i] + args[i + 3:]
    if 'tag' in args: i = args.index('tag'); tag = args[i + 1]; args = args[:i] + args[i + 2:]
    maxn = None; nge = None
    XF = []
    while 'xfile' in args: i = args.index('xfile'); XF.append(args[i + 1]); args = args[:i] + args[i + 2:]
    DROPS = ('noNF', 'noCG', 'noTb', 'noUnb', 'noAbot', 'TbBad', 'CGBad', 'TbBadK', 'TbFr', 'TbFrB', 'cyc2', 'cyc3'); drop = frozenset(x for x in args if x in DROPS); args = [x for x in args if x not in DROPS]
    if 'Nge' in args: i = args.index('Nge'); nge = int(args[i + 1]); args = args[:i] + args[i + 2:]
    if 'maxn' in args: i = args.index('maxn'); maxn = int(args[i + 1]); args = args[:i] + args[i + 2:]
    assert all(c in COLS_ALL for c in COLS), COLS
    assert args[0] != 'planted' or len(args) == 6, ('unknown arguments', args)
    print(f'uc_probe {COLS} corpus {args} part {part} maxn {maxn} N>={nge} drop {sorted(drop)} | per lattice: exists F | SAT = the column has a model:', flush=True)
    for c in COLS: print(f'  {c}: guards {sorted(GUARDS[c])}  meaning: SAT = exists F with the column hypotheses (see docstring)', flush=True)
    xstore = collections.defaultdict(list)
    for xf in XF:
        for m in json.load(open(xf)):
            if 'lattice' in m: xstore[m['lattice']].append(m)
    print(f'  cross-check: {sum(len(x) for x in xstore.values())} stored models from {XF}', flush=True)
    tot = {c: collections.Counter() for c in COLS}; dump = collections.defaultdict(list); br = collections.Counter()
    for li, L in enumerate(lattices(args)):
        if part and li % part[1] != part[0]: continue
        if L.rank[L.top] < 3 or (maxn and L.n > maxn): continue
        need = set().union(*(GUARDS[c] for c in COLS)); t0 = time.time()
        S, g, readF = encode(L, need, nge, drop); te = time.time() - t0; row = []
        for c in COLS:
            t1 = time.time(); r = S.solve(assumptions=[g[k] for k in GUARDS[c]]); dt = time.time() - t1
            if r:
                F = readF(S.get_model()); colv, info = check(L, F, drop)
                assert colv[c] and (nge is None or info['N'] >= nge), ('SAT/replay mismatch', c, colv, info)
                tot[c]['SAT'] += 1; dump[c].append(dict(sets=L.S, F=F, lattice=li, info=repr(info)))
                row.append(f"{c}:SAT({dt:.0f}s N{info['N']} hd{info['hd']} |C(m)|{info['Cm']} viol{info['viol']} in{info['violIn']})")
            else:
                tot[c]['UNSAT'] += 1; row.append(f'{c}:unsat({dt:.0f}s)')
        S.delete()
        for xm in xstore.get(li, []):                             # stored model of this lattice: its true columns must be SAT
            assert xm['sets'] == L.S, ('stored lattice mismatch', li)
            xv, _ = check(L, json.loads(xm['F']) if isinstance(xm['F'], str) else xm['F'], drop)
            for c in COLS:
                assert not xv[c] or tot[c]['SAT'] and row[COLS.index(c)].startswith(c + ':SAT'), ('encode stronger than check', li, c)
        wdt = max(sum(1 for j in range(L.n) if L.rank[j] == r_) for r_ in range(L.height + 1))
        kk_ = max((sum(1 for a_ in range(L.n) if L.rank[a_] == 1 and L.le[a_][z_]) for z_ in range(L.n) if L.rank[z_] == 2), default=0)
        print(f'  #{li} |L|={L.n} H={L.height} width={wdt} k={kk_} enc {te:.0f}s xchk {len(xstore.get(li, []))} ' + ' '.join(row), flush=True)
    print('TOTAL', COLS, args, part, {c: dict(tot[c]) for c in COLS}, flush=True)
    for c, ms in dump.items():
        json.dump(ms, open(f'sk_{c}_{"_".join(args)}{"_" + "_".join(sorted(drop)) if drop else ""}{"_p" + str(part[0]) if part else ""}{tag}.json', 'w'))

if __name__ == '__main__':
    main()
