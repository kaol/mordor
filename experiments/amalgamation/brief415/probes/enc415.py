#!/usr/bin/env python3
"""brief415 enc415.py = brief412 enc412.py + env FIXDESC=model.json (S and the S-descent steps of the model are
imposed; F is otherwise free) and FIXX=x (the NBJ witness x is imposed).
brief412 enc412.py (copy of brief410 enc410.py + descent-crossing columns NEC/NRC/NDC/NECJ and flag HOtop-only fix).
brief410 enc410.py: an independent SAT encoding (third lineage: written from the brief's statements, shares no code
with the ej (order) or cc (one-hot) testers). Fixed lattice from a JSON 'sets' file, k = 2.

Encoding in words.
  F one-hot: f(x,y,v) <=> F(x,y) = v, exactly one v per (x,y); Fle(x,y,z) <=> F(x,y) <= z (defined both ways).
  Monotone: for every cover x < x' and every y, F(x,y) <= F(x',y); for every cover y < y' and x, F(x,y) <= F(x,y').
  Descents: for each height-2 q, reach(q,w) <=> w = top, or w = F(q,w0) for a reached w0 of height >= 4 (exact both ways;
  the descent is strictly decreasing until it lands or stalls). Land(q,l) <=> reach(q,l) and h(l) <= 3: the line lam_q.
  Row(q) <=> some Land(q,l) with q < l. Edge E(c,e) <=> Row(c), Row(e), e != c, e <= lam_c, lam_e != lam_c.
  S: s(q) => Row(q); every s(c) has an s(e) with E(c,e); S nonempty. J one-hot: an upper bound of every lam_c (c in S)
  and, for each lower cover w of J, some lam_c (c in S) not below w.
World flags (comma list):
  HU0      no high B (h >= 4) has F(bot,B) = bot.
  HO       hinge outputs as stated in §34.3z⁴⁰⁹: for every edge p -> c inside S with lam_c !<= lam_p, every atom
           t <= p ^ c and every T >= lam_p v lam_c with F(t,T) <= T: c <= F(t,T) v t.
  HOcore   HO only at the items p -> c whose source p has an S-predecessor (no outputs on edges out of source rows).
  HOtop    mutant: the same outputs only at T = top.
  EHT      HT at every edge-meet atom (t <= p ^ c for an edge p -> c inside S), every high B >= t: F(t,B) !<= t.
  THT      HT at every trace atom (atom below a row of S).
  OAF      no one-atom closed sub-cycle: for every atom s the rows of S above s admit a peeling rank (each row, at its
           rank, lacks an S-successor or an S-predecessor among the rows above s of rank >= its own); equivalently the
           greatest subset of S n up(s) in which every row has a successor and a predecessor is empty.
  CLOSED   every row of S has an S-predecessor.
  NCA      (mutant world) no atom lies below every row of S: weaker than OAF (OAF => NCA when S is closed); refuted
           relative: s409_zoj/zox/zos (gen28), s409_zot (down48) have NCA, a one-atom triangle, and J !<= b(J).
  CHG      some edge inside S is a change edge (p ^ c = bot).
  JNT      J != top.
  JOUT     outputs at T = J (whether or not J is F_t-prefixed): for every edge p -> c inside S with lam_c !<= lam_p and
           every atom t <= p ^ c: c <= F(t,J) v t.  (HO and hingeTop(t,lam_p,lam_c) <= J give it by monotonicity.)
  PJ       F(bot,J) <= J.
  A3       some row of S has at least three atoms below it (non-distributive room for rows_le_of_jout_closed).
  SRC      some row of S has no S-predecessor (a source row).
  LOW      (hypothesis form of AllLow+) every hinge top of every S-edge, at s = bot and at each meet atom, lies below J.
Conclusion columns (SAT refutes):
  NBJ      some x (exactly one selected) with F(x,J) <= x and J !<= x: SAT refutes "world => J <= b(J)".
  NLOW     some edge p -> c inside S (lam_c !<= lam_p) and some s in {bot} u {atoms <= p ^ c} whose hinge top
           hingeTop(s, lam_p, lam_c) (least F_s-prefixed point above lam_p v lam_c) is NOT below J: SAT refutes AllLow+(2).
  NLOWA    the same with s ranging over the meet atoms only (AllLow);  NLOWB  s = bot only (BotLow, implied by PJ).
  NJOUT    some edge p -> c inside S (lam_c !<= lam_p) and atom t <= p ^ c with c !<= F(t,J) v t: SAT refutes
           "world => JOut".
  NPJ      F(bot,J) !<= J: SAT refutes "world => PJ".
  NONE     no conclusion: SAT = the world has a model (vacuity check).
  (brief412) Descent steps: a step of row q is (w0 -> w) with w0 reached, h(w0) >= 4, w = F(q,w0).
  NEC      some hinge item (p -> c inside S, lam_c !<= lam_p, atom t <= p ^ c) where NEITHER p's nor c's descent has a
           step w0 -> w with lam_p v lam_c <= w0 and w <= J: SAT refutes EdgeCross(2).
  NRC      no row q of S has a step w0 -> w with J <= w0 and w <= J: SAT refutes RowCross(2).
  NDC      NEC or NRC: SAT refutes DescCross(2) = EdgeCross(2) and RowCross(2).
  NAP      no hinge-item atom t has F(t,J) <= J: SAT refutes AtomPJ(2).
  NEP      NEC or NAP: SAT refutes DescLow(2) = EdgeCross(2) and AtomPJ(2).
  NECJ     (statement mutant) some hinge item where neither p nor c has a step w0 -> w with J <= w0, w <= J
           (EdgeCrossJ; it implies JPre, refuted by s407_jointprefixp_hu0_k2_U8R4).
Usage: enc410.py LATTICE.json FLAGS COLUMN [OUT.json] [timeout_s]
Prints the quantifier and SAT meaning, the size, and on SAT replays the model with lat410.Model (brute force from the
statements) and writes it as {'sets','F','k','S','x'}.
"""
import json, sys, time, itertools
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
from lat410 import Model

def main():
    lat, flags, colname = sys.argv[1], set(sys.argv[2].split(',')) - {''}, sys.argv[3]
    out = sys.argv[4] if len(sys.argv) > 4 else None
    m = json.load(open(lat)); m = m[0] if isinstance(m, list) else m
    L = Model({'sets': m['sets'], 'F': [[0]], 'S': []}) if False else None
    sets = m['sets']; n = len(sets)
    le = [[(sets[i] | sets[j]) == sets[j] for j in range(n)] for i in range(n)]
    h = [0] * n
    for i in sorted(range(n), key=lambda i: bin(sets[i]).count('1')):
        h[i] = max([h[j] + 1 for j in range(n) if j != i and le[j][i]], default=0)
    bot = next(i for i in range(n) if all(le[i][j] for j in range(n)))
    top = next(i for i in range(n) if all(le[j][i] for j in range(n)))
    lt = lambda a, b: le[a][b] and a != b
    cov_up = [[j for j in range(n) if lt(i, j) and not any(lt(i, k) and lt(k, j) for k in range(n))] for i in range(n)]
    cov_dn = [[i for i in range(n) if j in cov_up[i]] for j in range(n)]
    def join(x, y):
        ub = [z for z in range(n) if le[x][z] and le[y][z]]
        return next(z for z in ub if all(le[z][w] for w in ub))
    def meet(x, y):
        lb = [z for z in range(n) if le[z][x] and le[z][y]]
        return next(z for z in lb if all(le[w][z] for w in lb))
    JN = [[join(x, y) for y in range(n)] for x in range(n)]
    MT = [[meet(x, y) for y in range(n)] for x in range(n)]
    atoms = [t for t in range(n) if h[t] == 1]
    cand = [q for q in range(n) if h[q] == 2]
    high = [B for B in range(n) if h[B] >= 4]
    print(f'# enc410 {lat} n={n} H={h[top]} flags={sorted(flags)} column={colname}', flush=True)
    print('# quantifier: exists F (monotone), S (cycle set), and the column witness; SAT ' +
          {'NBJ': 'refutes "world => J <= b(J)" (a prefixed x of column J with J !<= x)', 'NONE': '= the world has a model',
           'NLOW': 'refutes AllLow+ (some hinge top at bot or a meet atom of an S-edge is not below J)',
           'NLOWA': 'refutes AllLow (some meet-atom hinge top of an S-edge is not below J)',
           'NJOUT': 'refutes JOut (some hinge item has c !<= F(t,J) v t)',
           'NPJ': 'refutes PJ (F(bot,J) !<= J)',
           'NLOWB': 'refutes BotLow (some bot hinge top of an S-edge is not below J)',
           'NEC': 'refutes EdgeCross (an item where no step of p or c goes from above lam_p v lam_c to below J)',
           'NRC': 'refutes RowCross (no row of S has a step from above J to below J)',
           'NDC': 'refutes DescCross = EdgeCross and RowCross',
           'NECJ': 'refutes the mutant EdgeCrossJ (an item where neither p nor c steps from above J to below J)',
           'NAP': 'refutes AtomPJ (no hinge-item atom t has F(t,J) <= J)',
           'NEP': 'refutes DescLow = EdgeCross and AtomPJ', 'NJB': 'refutes JBridge (no y with F(bot,y) = bot and J <= F(y,J))', 'NGB': 'refutes GfpBridge (no y with F(bot,y) = bot and J <= a(y))', 'NCC': 'refutes ChainCross_2 (a column-J chain point not above J and not in R_2; needs ABOT)', 'NEJ': 'refutes EdgeJoinStage_2 (every edge of S has its line join outside R_2; needs ABOT)'}[colname], flush=True)
    pool = IDPool(); V = lambda *a: pool.id(a)
    cl = []
    add = cl.append
    def iff_or(g, lits):
        add([-g] + list(lits))
        for l in lits: add([g, -l])
    def iff_and(g, lits):
        add([g] + [-l for l in lits])
        for l in lits: add([-g, l])
    f = lambda x, y, v: V('f', x, y, v)
    Fle = lambda x, y, z: V('Fle', x, y, z)
    for x in range(n):
        for y in range(n):
            lits = [f(x, y, v) for v in range(n)]
            add(lits)
            for a, b in itertools.combinations(lits, 2): add([-a, -b])
            for z in range(n): iff_or(Fle(x, y, z), [f(x, y, v) for v in range(n) if le[v][z]])
    for x in range(n):
        for x2 in cov_up[x]:
            for y in range(n):
                for v in range(n): add([-f(x2, y, v), Fle(x, y, v)])
    for y in range(n):
        for y2 in cov_up[y]:
            for x in range(n):
                for v in range(n): add([-f(x, y2, v), Fle(x, y, v)])
    # descents and landings
    reach = lambda q, w: V('reach', q, w)
    Land = lambda q, l: V('land', q, l)
    Row = lambda q: V('row', q)
    for q in cand:
        add([reach(q, top)])
        for w in range(n):
            if w == top: continue
            srcs = []
            for w0 in range(n):
                if h[w0] >= 4 and w0 != w and le[w][w0]:
                    g = V('rs', q, w0, w); iff_and(g, [reach(q, w0), f(q, w0, w)]); srcs.append(g)
            iff_or(reach(q, w), srcs)
        for l in range(n):
            if h[l] <= 3: iff_and(Land(q, l), [reach(q, l)])
            else: pass
        iff_or(Row(q), [Land(q, l) for l in range(n) if h[l] <= 3 and lt(q, l)])
    def LandL(q, l): return Land(q, l) if h[l] <= 3 else None
    E = lambda c, e: V('E', c, e)
    for c in cand:
        for e in cand:
            if c == e: continue
            gs = []
            for l in range(n):
                if h[l] <= 3 and le[e][l]:
                    g = V('Eg', c, e, l); iff_and(g, [Land(c, l), -Land(e, l)]); gs.append(g)
            a = V('Ea', c, e); iff_or(a, gs)
            iff_and(E(c, e), [Row(c), Row(e), a])
    s = lambda q: V('s', q)
    for q in cand:
        add([-s(q), Row(q)])
        add([-s(q)] + [V('succ', q, e) for e in cand if e != q])
        for e in cand:
            if e != q: iff_and(V('succ', q, e), [s(e), E(q, e)])
    add([s(q) for q in cand])
    j = lambda z: V('j', z)
    add([j(z) for z in range(n)])
    for a, b in itertools.combinations(range(n), 2): add([-j(a), -j(b)])
    for z in range(n):
        for c in cand:
            for l in range(n):
                if h[l] <= 3 and not le[l][z]: add([-j(z), -s(c), -Land(c, l)])
        for w in cov_dn[z]:
            wit = []
            for c in cand:
                for l in range(n):
                    if h[l] <= 3 and not le[l][w]:
                        g = V('jw', z, w, c, l); iff_and(g, [s(c), Land(c, l)]); wit.append(g)
            add([-j(z)] + wit)
    LT = lambda q, T: V('LT', q, T)
    for q in cand:
        for T in range(n): iff_or(LT(q, T), [Land(q, l) for l in range(n) if h[l] <= 3 and le[l][T]])
    NL = lambda p, c: V('NL', p, c)
    for p in cand:
        for c in cand:
            if p == c: continue
            gs = []
            for l0 in range(n):
                for l1 in range(n):
                    if h[l0] <= 3 and h[l1] <= 3 and not le[l1][l0]:
                        g = V('nlg', p, c, l0, l1); iff_and(g, [Land(p, l0), Land(c, l1)]); gs.append(g)
            iff_or(NL(p, c), gs)
    pre = lambda x, B: Fle(x, B, x)
    if 'HU0' in flags:
        for B in high: add([-f(bot, B, bot)])
    if 'HOcore' in flags:  # HO only at items p -> c whose source p has an S-predecessor (none out of source rows)
        for p in cand:
            hp = V('haspred', p)
            gs = []
            for d in cand:
                if d != p:
                    g = V('hpg', d, p); iff_and(g, [s(d), E(d, p)]); gs.append(g)
            iff_or(hp, gs)
            for c in cand:
                if p == c: continue
                for t in atoms:
                    if not (le[t][p] and le[t][c]): continue
                    for T in range(n):
                        outs = [f(t, T, v) for v in range(n) if le[c][JN[v][t]]]
                        add([-hp, -s(p), -s(c), -E(p, c), -NL(p, c), -LT(p, T), -LT(c, T), -Fle(t, T, T)] + outs)
    if 'HO' in flags or 'HOtop' in flags:
        for p in cand:
            for c in cand:
                if p == c: continue
                for t in atoms:
                    if not (le[t][p] and le[t][c]): continue
                    for T in range(n):
                        if 'HOtop' in flags and 'HO' not in flags and T != top: continue
                        outs = [f(t, T, v) for v in range(n) if le[c][JN[v][t]]]
                        add([-s(p), -s(c), -E(p, c), -NL(p, c), -LT(p, T), -LT(c, T), -Fle(t, T, T)] + outs)
    if 'EHT' in flags:
        for p in cand:
            for c in cand:
                if p == c: continue
                for t in atoms:
                    if le[t][p] and le[t][c]:
                        for B in high:
                            if le[t][B]: add([-s(p), -s(c), -E(p, c), -pre(t, B)])
    if 'THT' in flags:
        for c in cand:
            for t in atoms:
                if le[t][c]:
                    for B in high:
                        if le[t][B]: add([-s(c), -pre(t, B)])
    if 'CLOSED' in flags:
        for c in cand: add([-s(c)] + [V('pred', p, c) for p in cand if p != c])
        for c in cand:
            for p in cand:
                if p != c: iff_and(V('pred', p, c), [s(p), E(p, c)])
    if 'CHG' in flags:
        gs = []
        for p in cand:
            for c in cand:
                if p != c and MT[p][c] == bot:
                    g = V('chg', p, c); iff_and(g, [s(p), s(c), E(p, c)]); gs.append(g)
        add(gs)
    if 'JNT' in flags: add([-j(top)])
    if 'NCA' in flags:   # calibrated mutant world: no atom lies below every row of S (S not over one atom)
        for a in atoms: add([s(q) for q in cand if not le[a][q]])
    if 'OAF' in flags:
        for a in atoms:
            up = [q for q in cand if le[a][q]]
            mm = len(up)
            if mm == 0: continue
            r = lambda q, i: V('rk', a, q, i)
            for q in up:
                lits = [r(q, i) for i in range(mm)]
                add([-s(q)] + lits)
                for x1, x2 in itertools.combinations(lits, 2): add([-x1, -x2])
                A = V('oafA', a, q); Bp = V('oafB', a, q)
                add([-s(q), A, Bp])
                for e in up:
                    if e == q: continue
                    for i in range(mm):
                        for i2 in range(i, mm):
                            add([-A, -r(q, i), -s(e), -E(q, e), -r(e, i2)])
                            add([-Bp, -r(q, i), -s(e), -E(e, q), -r(e, i2)])
    TleJ = lambda T: V('TleJ', T)
    for T in range(n): iff_or(TleJ(T), [j(z) for z in range(n) if le[T][z]])
    # brief415: edge-meet HT restricted to columns B <= J (EHTJ) or B !<= J (EHTN), atoms optionally restricted by env HTATOMS
    if 'EHTJ' in flags or 'EHTN' in flags:
        import os
        hta = [int(x) for x in os.environ['HTATOMS'].split(',')] if os.environ.get('HTATOMS') else atoms
        for p in cand:
            for c in cand:
                if p == c: continue
                for t in atoms:
                    if t in hta and le[t][p] and le[t][c]:
                        for B in high:
                            if le[t][B]: add([-s(p), -s(c), -E(p, c), -pre(t, B)] + ([-TleJ(B)] if 'EHTJ' in flags else [TleJ(B)]))
    def tops(p, c, which):
        ss = ([bot] if which in ('both', 'bot') else []) + ([t for t in atoms if le[t][p] and le[t][c]] if which in ('both', 'atoms') else [])
        return ss
    if 'LOW' in flags:   # hypothesis form of AllLow+: every hinge top (s = bot or a meet atom) of every S-edge lies below J
        for p in cand:
            for c in cand:
                if p == c: continue
                for s0 in tops(p, c, 'both'):
                    ws = []
                    for T in range(n):
                        g = V('lowT', p, c, s0, T); iff_and(g, [LT(p, T), LT(c, T), Fle(s0, T, T), TleJ(T)]); ws.append(g)
                    add([-s(p), -s(c), -E(p, c), -NL(p, c)] + ws)
    if colname in ('NLOW', 'NLOWA', 'NLOWB'):
        which = {'NLOW': 'both', 'NLOWA': 'atoms', 'NLOWB': 'bot'}[colname]
        sels = []
        for p in cand:
            for c in cand:
                if p == c: continue
                for s0 in tops(p, c, which):
                    g = V('nlow', p, c, s0); sels.append(g)
                    add([-g, s(p)]); add([-g, s(c)]); add([-g, E(p, c)]); add([-g, NL(p, c)])
                    for T in range(n): add([-g, -LT(p, T), -LT(c, T), -TleJ(T), -Fle(s0, T, T)])
        add(sels)

    # brief412: descent-crossing columns
    if colname in ('NEC', 'NRC', 'NDC', 'NECJ', 'NAP', 'NEP'):
        Bq = lambda q, w0: V('B412', q, w0)    # B(q,w0) <=> w0 reached high and F(q,w0) <= J
        JGE = lambda w0: V('JGE412', w0)        # J <= w0
        for w0 in range(n): iff_or(JGE(w0), [j(z) for z in range(n) if le[z][w0]])
        for q in cand:
            for w0 in range(n):
                if h[w0] < 4: continue
                gs = []
                for w in range(n):
                    if w != w0 and le[w][w0]:
                        g = V('Bg412', q, w0, w); iff_and(g, [V('rs', q, w0, w), TleJ(w)]); gs.append(g)
                iff_or(Bq(q, w0), gs)
        gec, grc = V('gec412'), V('grc412')
        if colname in ('NEC', 'NECJ'): add([gec])
        gap = V('gap412')
        if colname == 'NAP': add([gap])
        if colname == 'NEP': add([gec, gap])
        if colname in ('NAP', 'NEP'):
            for p in cand:
                for c in cand:
                    if p == c: continue
                    for t in atoms:
                        if not (le[t][p] and le[t][c]): continue
                        for z in range(n): add([-gap, -s(p), -s(c), -E(p, c), -NL(p, c), -j(z), -Fle(t, z, z)])
        if colname == 'NRC': add([grc])
        if colname == 'NDC': add([gec, grc])
        if colname in ('NEC', 'NDC', 'NECJ', 'NEP'):
            sels = []
            for p in cand:
                for c in cand:
                    if p == c: continue
                    for t in atoms:
                        if not (le[t][p] and le[t][c]): continue
                        g = V('nec412', p, c, t); sels.append(g)
                        add([-g, s(p)]); add([-g, s(c)]); add([-g, E(p, c)]); add([-g, NL(p, c)])
                        for q in (p, c):
                            for w0 in range(n):
                                if h[w0] < 4: continue
                                if colname == 'NECJ': add([-g, -JGE(w0), -Bq(q, w0)])
                                else: add([-g, -LT(p, w0), -LT(c, w0), -Bq(q, w0)])
            add([-gec] + sels)
        if colname in ('NRC', 'NDC'):
            for q in cand:
                for w0 in range(n):
                    if h[w0] >= 4: add([-grc, -s(q), -JGE(w0), -Bq(q, w0)])
    if 'JOUT' in flags:  # outputs at T = J itself (no prefixedness asked): c <= F(t,J) v t at every hinge item
        for p in cand:
            for c in cand:
                if p == c: continue
                for t in atoms:
                    if not (le[t][p] and le[t][c]): continue
                    for z in range(n):
                        if not le[c][z]: continue
                        add([-s(p), -s(c), -E(p, c), -NL(p, c), -j(z)] + [f(t, z, v) for v in range(n) if le[c][JN[v][t]]])
    if colname == 'NJOUT':
        sels = []
        for p in cand:
            for c in cand:
                if p == c: continue
                for t in atoms:
                    if not (le[t][p] and le[t][c]): continue
                    g = V('njo', p, c, t); sels.append(g)
                    add([-g, s(p)]); add([-g, s(c)]); add([-g, E(p, c)]); add([-g, NL(p, c)])
                    for z in range(n):
                        for v in range(n):
                            if le[c][JN[v][t]]: add([-g, -j(z), -f(t, z, v)])
        add(sels)
    if colname == 'NPJ':   # F(bot,J) !<= J
        for z in range(n): add([-j(z), -Fle(bot, z, z)])
    if 'PJ' in flags:
        for z in range(n): add([-j(z), Fle(bot, z, z)])
    if 'A3' in flags:      # some row of S has at least three atoms below it
        add([s(q) for q in cand if sum(1 for t in atoms if le[t][q]) >= 3])
    if 'SRC' in flags:     # some row of S has no S-predecessor (a source row)
        gs = []
        for c in cand:
            g = V('src', c); gs.append(g); add([-g, s(c)])
            for p in cand:
                if p != c: add([-g, -s(p), -E(p, c)])
        add(gs)
    if colname == 'NJB':   # brief415: refutes JBridge: every y has F(bot,y) != bot or J !<= F(y,J)
        for z in range(n):
            for y in range(n):
                for v in range(n):
                    if le[z][v]: add([-j(z), -f(bot, y, bot), -f(y, z, v)])
    if colname == 'NGB':   # brief415: refutes GfpBridge: no y with F(bot,y) = bot and J <= a(y) = gfp F(y,.),
        # i.e. for every flat y and every z >= J: z !<= F(y,z)
        for zJ in range(n):
            for y in range(n):
                for z in range(n):
                    if not le[zJ][z]: continue
                    for v in range(n):
                        if le[z][v]: add([-j(zJ), -f(bot, y, bot), -f(y, z, v)])
    if colname == 'NCC':   # brief415: refutes ChainCross_2 (with a(bot) = bot, forced here): some point x of the column-J
        # chain bot, F(bot,J), ... has J !<= x and x not in R_2 (mem_two_iff_cert: x not flat, no flat y with x <= w <= F(y,w),
        # no flat z with F(z,x) <= z)
        assert 'ABOT' in flags
        ch = lambda w: V('ch', w)
        FJ = lambda w, v: V('FJ', w, v)
        for w in range(n):
            for v in range(n):
                if not le[w][v]: continue
                gs = []
                for z in range(n):
                    g = V('FJg', w, v, z); iff_and(g, [j(z), f(w, z, v)]); gs.append(g)
                iff_or(FJ(w, v), gs)
        add([ch(bot)])
        for v in range(n):
            if v == bot: continue
            gs = []
            for w in range(n):
                if w != v and le[w][v]:
                    g = V('chg', w, v); iff_and(g, [ch(w), FJ(w, v)]); gs.append(g)
            iff_or(ch(v), gs)
        Xc = lambda x: V('Xc', x)
        add([Xc(x) for x in range(n)])
        for x in range(n):
            add([-Xc(x), ch(x)]); add([-Xc(x), -f(bot, x, bot)])
            for z in range(n):
                if le[z][x]: add([-Xc(x), -j(z)])
            for y in range(n):
                for w in range(n):
                    if not le[x][w]: continue
                    for v in range(n):
                        if le[w][v]: add([-Xc(x), -f(bot, y, bot), -f(y, w, v)])
                for v in range(n):
                    if le[v][y]: add([-Xc(x), -f(bot, y, bot), -f(y, x, v)])
    if colname == 'NEJ':   # brief415: refutes EdgeJoinStage_2 (with a(bot) = bot, forced): every edge c -> e inside S has
        # lam_c v lam_e not in R_2 (mem_two_iff_cert)
        assert 'ABOT' in flags
        NR2 = lambda x: V('NR2', x)
        used = set()
        for c in cand:
            for e in cand:
                if c == e: continue
                for l0 in range(n):
                    if h[l0] > 3 or not le[c][l0]: continue
                    for l1 in range(n):
                        if h[l1] > 3 or not le[e][l1] or not le[e][l0] or l1 == l0: continue
                        x = JN[l0][l1]; used.add(x)
                        add([-s(c), -s(e), -E(c, e), -Land(c, l0), -Land(e, l1), NR2(x)])
        for x in used:
            add([-NR2(x), -f(bot, x, bot)])
            for y in range(n):
                for w in range(n):
                    if not le[x][w]: continue
                    for v in range(n):
                        if le[w][v]: add([-NR2(x), -f(bot, y, bot), -f(y, w, v)])
                for v in range(n):
                    if le[v][y]: add([-NR2(x), -f(bot, y, bot), -f(y, x, v)])
    if 'ABOT' in flags or 'ROOM' in flags:   # brief415: a(bot) = bot (no z != bot with z <= F(bot,z))
        for z in range(n):
            if z == bot: continue
            for v in range(n):
                if le[z][v]: add([-f(bot, z, v)])
    if 'ROOM' in flags:    # brief415: top not in R_2 (with a(bot) = bot): every flat y has F(y,top) != top and F(y,top) !<= y
        for y in range(n):
            for v in range(n):
                if v == top or le[v][y]: add([-f(bot, y, bot), -f(y, top, v)])
    if 'HU1' in flags:     # brief415: HT at every atom t at every high B >= t
        for t in atoms:
            for B in high:
                if le[t][B]: add([-pre(t, B)])
    X = lambda x: V('X', x)
    if colname == 'NBJ':
        add([X(x) for x in range(n)])
        for a, b in itertools.combinations(range(n), 2): add([-X(a), -X(b)])
        for x in range(n):
            for z in range(n):
                add([-X(x), -j(z), Fle(x, z, x)])
                if le[z][x]: add([-X(x), -j(z)])
    import os
    if os.environ.get('FIXDESC'):
        fm = json.load(open(os.environ['FIXDESC'])); fm = fm[0] if isinstance(fm, list) else fm
        assert fm['sets'] == sets
        for q in cand: add([s(q)] if q in fm['S'] else [-s(q)])
        for q in fm['S']:
            w = top
            while h[w] >= 4:
                w2 = fm['F'][q][w]; add([f(q, w, w2)]); w = w2
        print('# FIXDESC', os.environ['FIXDESC'], 'S', fm['S'], flush=True)
    if os.environ.get('FIXX') and colname == 'NBJ':
        add([X(int(os.environ['FIXX']))]); print('# FIXX', os.environ['FIXX'], flush=True)
    print(f'# vars={pool.top} clauses={len(cl)}', flush=True)
    t0 = time.time()
    sol = Cadical153(bootstrap_with=cl)
    ok = sol.solve()
    dt = time.time() - t0
    if not ok:
        print(f'RESULT UNSAT ({colname}, flags {sorted(flags)}) {dt:.1f}s', flush=True); return
    mdl = set(l for l in sol.get_model() if l > 0)
    F = [[next(v for v in range(n) if f(x, y, v) in mdl) for y in range(n)] for x in range(n)]
    S = [q for q in cand if s(q) in mdl]
    xs = [x for x in range(n) if X(x) in mdl]
    rec = dict(sets=sets, F=F, k=2, S=S, x=xs, source=f'brief410 enc410 {lat} {sorted(flags)} {colname}')
    # replay by brute force
    M = Model(rec)
    J = M.J()
    rep = dict(S_ok=M.S_ok(), J=J, hJ=M.h[J], top=M.top, HU0=M.HU0(), HO=M.HO_all(), HOU=M.HO_U(),
               bJ=M.b(J), BJ=M.BJ(), x=xs, x_prefixed=[M.le[M.F[x][J]][x] and not M.le[J][x] for x in xs])
    edge_atoms = sorted({t for (p, c) in M.edges() for t in M.atoms() if M.le[t][p] and M.le[t][c]})
    trace = sorted({t for t in M.atoms() if any(M.le[t][c] for c in S)})
    rep['EHT'] = all(M.HT(t) for t in edge_atoms); rep['THT'] = all(M.HT(t) for t in trace)
    from oa410 import closed_one_atom
    rep['OAF'] = not closed_one_atom(M, S)
    rep['JOUT'] = all(M.le[c][M.join(M.F[t][J], t)] for (p, c, t, U) in M.hinge_items())
    rep['LOWA'] = all(M.le[U][J] for (p, c, t, U) in M.hinge_items())
    rep['JB'] = [y for y in range(M.n) if M.F[M.bot][y] == M.bot and M.le[J][M.F[y][J]]] if hasattr(M, 'n') else None
    def _gfp(x):
        w = M.top
        while M.F[x][w] != w: w = M.F[x][w]
        return w
    rep['GB'] = [y for y in range(M.n) if M.F[M.bot][y] == M.bot and M.le[J][_gfp(y)]]
    _flat = [y for y in range(M.n) if M.F[M.bot][y] == M.bot]
    rep['aBot'] = _gfp(M.bot) == M.bot
    rep['topR2'] = any(_gfp(y) == M.top for y in _flat) or any(M.le[M.F[z][M.top]][z] for z in _flat)
    _lfp = lambda y: (lambda w: w)(None)
    def _b(y):
        w = M.bot
        while M.F[w][y] != w: w = M.F[w][y]
        return w
    _R = [{M.bot}]
    for _k in range(3):
        _g = _R[-1] | {_gfp(x) for x in _R[-1]} | {y for y in range(M.n) if _b(y) in _R[-1]}
        _R.append({z for z in range(M.n) if any(M.le[z][g] for g in _g)})
    _ch = [M.bot]
    while M.F[_ch[-1]][J] != _ch[-1]: _ch.append(M.F[_ch[-1]][J])
    rep['chain'] = _ch; rep['CC2'] = all(w in _R[2] or M.le[J][w] for w in _ch); rep['JinR2'] = J in _R[2]; rep['JinR3'] = J in _R[3]
    rep['EJ2'] = [(c, e) for (c, e) in M.edges() if M.join(M.lam(c), M.lam(e)) in _R[2]]
    rep['change_edges'] = [(p, c) for (p, c) in M.edges() if M.meet(p, c) == M.bot]
    rep['edges'] = M.edges(); rep['lines'] = {c: M.lam(c) for c in S}
    import dd412, lm412
    MM = lm412.Mod(rec)
    rep['EC_bad'] = dd412.edgecross_bad(MM); rep['RC'] = dd412.rowcross(MM); rep['ECJ_bad'] = dd412.edgecross_bad(MM, J_only=True); rep['AP'] = dd412.atompj(MM)
    rep['lm412_HO'] = MM.HO(); rep['lm412_HU0'] = MM.HU0(); rep['lm412_AllLow'] = MM.AllLow(); rep['lm412_PJ'] = MM.PJ()
    print(f'RESULT SAT ({colname}, flags {sorted(flags)}) {dt:.1f}s S={S} replay={rep}', flush=True)
    ok_rep = rep['S_ok'] and (('HU0' not in flags) or rep['HU0']) and (('HO' not in flags) or rep['HO']) \
        and (('EHT' not in flags) or rep['EHT']) and (('THT' not in flags) or rep['THT']) and \
        (colname != 'NBJ' or (not rep['BJ'] and all(rep['x_prefixed']))) and \
        (('OAF' not in flags) or rep['OAF']) and (('JOUT' not in flags) or rep['JOUT']) and \
        (colname != 'NJOUT' or not rep['JOUT']) and (colname != 'NJB' or rep['JB'] == []) and (colname != 'NGB' or rep['GB'] == []) and (colname != 'NCC' or not rep['CC2']) and (colname != 'NEJ' or rep['EJ2'] == []) and (('ROOM' not in flags) or (rep['aBot'] and not rep['topR2'])) and (('ABOT' not in flags) or rep['aBot']) and (colname != 'NLOWA' or not rep['LOWA']) and \
        (colname != 'NEC' or rep['EC_bad']) and (colname != 'NRC' or not rep['RC']) and \
        (colname != 'NDC' or rep['EC_bad'] or not rep['RC']) and (colname != 'NECJ' or rep['ECJ_bad']) and (colname != 'NAP' or not rep['AP']) and \
        (colname != 'NEP' or rep['EC_bad'] or not rep['AP']) and \
        (('HO' not in flags) or rep['lm412_HO']) and (('HU0' not in flags) or rep['lm412_HU0'])
    print('REPLAY', 'OK' if ok_rep else 'MISMATCH', flush=True)
    if out: json.dump(rec, open(out, 'w'))

if __name__ == '__main__':
    main()
