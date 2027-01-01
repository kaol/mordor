"""brief436 (brief run 72): copy of direct435/enc435.py plus the hinge-OUTPUT world flags (written from the statements):
  HO2  d an atom lying in two distinct sigma-rows => for every sigma-row c >= d with sigma-predecessor p:
       lam_c meet (F(d, U_c) v d) != d, i.e. (distributive) some JI p0 <= lam_c, p0 != d, has p0 <= F(d, U_c),
       where U_c = hingeTop(d, lam_c, lam_p) = least T >= lam_c v lam_p with F(d,T) <= T.   [hinge output, the lead]
  HOT  the same output at T = top (F(d,top) meet lam_c not <= d)                          [calibrated mutant]
  HOW  weaker output: (lam_c v lam_p) meet F(d, U_c) not <= d (output into the in-edge column)
  HON  separation: HO2 FAILS (existential)
  XHN  separation: XH2 FAILS (some sigma-row c >= d, d an atom in two sigma-rows, has a pin of d in [lam_c, U_c])
Encoding of HO2: for each T >= lam_c v lam_p: (isd[t] & two[t,c] & SCv[p,c] & lam_c = y0 & lam_p = y1 & pq(t,T))
  => (some WQ(t,T') with T' >= y0 v y1, T not <= T')  or  out(t,T,y0).  pq(t,T) is forced TRUE when F(t,T) <= T and
  two[t,c] is forced TRUE when another sigma-row contains t (both used only negatively: sound for UNSAT); WQ(t,T') ->
  F(t,T') <= T' (escape witness, one-directional).  So the clause is imposed exactly at T = U_c.
Every SAT model is additionally replayed by lib436 (brief436's own brute force) at the end.
"""
"""brief428 (brief run 69): copy of direct426/enc426.py (import paths moved to brief428/probes) plus JointDom columns.
T* = least w >= J_C with F(m_i,w) <= w for every edge atom m_i of the simple cycle S (flag SC required), encoded EXACTLY.
  JSA  SAT = a simple cycle where NO RISING flat z (z <= a(z)) has T* <= F(a(z),T*)   [JointDom-rising JDR, the lead]
  JSR  SAT = NO y in R_2 has T* <= F(y,T*)                                [weaker]
  JSF  mutant: SAT = NO flat y has T* <= F(y,T*)
  JSW  mutant: SAT = SOME maximal rising flat z has NOT T* <= F(a(z),T*)  [canonical witness]
  JUN  SAT = T* not<= join over RISING flat z of F(a(z),T*)              [union half]
  AUR  SAT = some edge atom of S lies below no rising flat z             [atoms under rising]
  AUM  mutant: SAT = some edge atom m has m not<= a(m)
  AUA  SAT = some edge atom of S lies below a(z) for no flat z           [atoms under a(R_1)]
  JPA  SAT = NO flat z has J_C <= F(a(z), J_C)                          [JBridge-A, the lead after JSA fell]
  JPF  mutant (= JBridge, refuted s415): SAT = NO flat y has J_C <= F(y, J_C)
  JPW  mutant: SAT = SOME maximal flat z has NOT J_C <= F(a(z), J_C)
  JTOP flag: J_C = top
  DIRU SAT = the family {F(a(z),T*) : z flat} has no greatest element   [directedness, untruncated]
Every SAT model is replayed by vrf416/vrf405 and by lib428 (brief428's own brute force, no shared code).
"""
"""§34.3z⁴²⁵ verdict: enc425w = direct424/enc424 + worker-written columns (exact T_y, domination), brute-force replay vrf425w:
  HDA  SAT = a simple HU_1 cycle such that for EVERY flat z, y = a(z) fails D1 (y <= F(y,T_y)) or D2 (J <= y v join of b1 over
       full-graph atom edges b0->b1 with lam(b0) v lam(b1) <= T_y and m v F(m,T_y) <= F(y,T_y), m = b0 meet b1)   [HJDa]
  HDF  mutant: the same with y = z flat
  SYMW=v0,v1,...: worker-written prefix units (set values) for the 2^7 symmetry cubes
"""
"""§34.3z⁴²² direct round (enc422b adds CWL: a(z) >= lam_c for a flat row c of S; CWM: z >= both edge atoms of a flat row c
of S with c <= a(z)): enc421 plus columns naming the CycleGfpARoute witness (SAT = no witness of the named shape;
a witness is a flat z with J_S <= a(z) or J_S <= a(a(z)), S one simple cycle (flag SC)):
  CWR  z a row of S          CWB  z below a row of S        CWS  z <= s_C (join of the cycle's edge atoms)
  CWA  a(z) >= some row of S  CWF  a(z) >= some flat row of S  CWX  z <= s_C and a(z) >= some row of S
"""
"""§34.3z⁴²¹ direct round: enc420 plus columns on the single simple cycle S (flag SC) (SAT = the statement fails):
  CGA  CycleGfpARoute(2): some flat z with J_S <= a(a(z)) (or a flat y with J_S <= a(y))
  CGB  b-route: some y with F(x,y) <= x for a flat x and J_S <= a(y)
  EAF  every edge atom c meet succ(c) is flat          EAB (mutant) every atom below a row of S is flat
  SRF  some row of S is flat                            ARF (mutant) every row of S is flat
"""
"""§34.3z⁴²⁰ verdict on brief run 66: enc419b plus flag SC (S is ONE simple cycle: a chosen successor permutation on S,
every row of S reachable from a chosen root) and columns (SAT = the statement fails for the cycle S):
  CGS  CycleGfpStage(2): some y in R_2 has J_S <= a(y)   (J_S = join of the lines of S)
  CGF  CycleGfpFlat(2) (mutant): some y in R_1 has J_S <= a(y)
"""
"""§34.3z⁴¹⁹ direct round: enc418 plus columns (SAT = the statement fails at EVERY internal edge p -> c of S;
j = lam_p v lam_c, m = p meet c, T_s = least F(s,.)-prefixed point >= j):
  D2T   some edge has a flat y above a trace atom with T_bot <= a(y)
  D2M   some edge has a flat y >= m with T_bot <= a(y)
  D2S   some edge has a flat y with T_m <= a(y)          (T_bot <= T_m, so D2S is stronger than D2)
  D2MS  some edge has a flat y >= m with T_m <= a(y)
  D2MST some edge has a flat y with m <= y <= T_m <= a(y)
  XFA   flag: some flat atom has a high post-fixed point (SAT = a cycle model with a flat atom of high gfp)
§34.3z⁴¹⁸ direct round: enc417 plus FlatGfp ablation columns and the D2 HingeTopRoute column.
New flags (all need R_1; with a(bot) = bot, forced by HU_1 and a cycle, R_1 is the flat set):
  HAd   AH_1 only at y in R_1 with h(y) <= d            (SAT = a cycle with every such y of low gfp)
  TA    AH_1 only at y in R_1 above some trace atom (an atom below a row of S)
  NA    AH_1 only at y in R_1 above no trace atom
  HT2   every internal edge p -> c of S has T = hingeTop F bot lam_p lam_c (least F(bot,.)-prefixed z >= lam_p v lam_c)
        outside R_1 u down a(R_1)                        (SAT = D2 HingeTopRoute fails)
  HT2A  some internal edge has that                      (the all-edges form fails: the mutant)

§34.3z⁴¹⁷ second distributive encoding (worker's; written from the statements, shares no code with brief417/bk417.py).

Usage: python3 enc417.py LATTICE.json FLAGS [OUT.json]      FLAGS = '+'-joined, e.g. HU1+EH3 (= C1 (world))

Representation.  L must be distributive: element x <-> the down-set mask(x) of its join-irreducibles (JIs, elements
with exactly one lower cover); h(x) = |mask(x)|.  Variables f[x][y][p] = "JI p <= F(x,y)", down-closed in p and monotone
along covers in x and in y.  Exact by Birkhoff.

Stages, EXACT (both directions; bk417 uses upward closure only):
  pf[x][w] <-> w <= F(x,w);   ga[x][y] <-> OR_{w >= y} pf[x][w]  (y <= a(x));   pre[x][y] <-> F(x,y) <= x  (b(y) <= x)
  r[0] = {bot};  r[j][y] <-> r[j-1][y] OR OR_x (r[j-1][x] AND (ga[x][y] OR pre[x][y]))
  (R_{j+1} = down(R_j u a(R_j) u b^-1(R_j)); b(y) in R_j iff some x in R_j has F(x,y) <= x.)

Lines.  For each height-2 q: D[q][0] = top; sel[q][i][x] <-> D[q][i] = mask(x); if x high (h >= 4)
D[q][i+1] = F(q,x), else D[q][i+1] = x (frozen).  After I = H-2 steps the chain has landed iff D[q][I] is low,
and then lam_q = D[q][I].  X[q] <-> lam_q exists and q < lam_q (q is a row).
Cycle set S (rows): nonempty, each c in S has e in S with e != c, e <= lam_c, lam_e != lam_c.

Flags (world / column):
  HUj   for h(s) <= j, B >= s, h(B) >= 4: not F(s,B) <= s
  EHj   no y with h(y) >= 4 in R_j                    AHj  x in R_j => no high w <= F(x,w)
  TKj   x in R_j, h(y) >= 4 => not F(x,y) <= x        TOj  top not in R_j
  CY    a cycle set exists (always on)
  EJS2  every internal edge join of S is outside R_2            (SAT = EdgeJoinStage_2 fails)
  AR2   every internal edge join is outside R_1 u down(a(R_1))  (SAT = ARoute fails)
  C1(world) = HU1+EH3.   FlatGfp = HU1+AH1.   EntryC1 = EH2.   AHC1 = TK2+AH2.
Every SAT model is replayed by brute force (vrf416/vrf405, independent of this file) before it is reported.
SAT means: a cycle set exists under the flags (and the columns' failure conditions)."""
import json, sys, time
from itertools import combinations
from pysat.solvers import Solver

def lattice(path):
    m = json.load(open(path)); sets = m['sets']; n = len(sets)
    le = [[(sets[i] & sets[j]) == sets[i] for j in range(n)] for i in range(n)]
    lt = [[le[i][j] and i != j for j in range(n)] for i in range(n)]
    cov = [[lt[i][j] and not any(lt[i][k] and lt[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    ji = [x for x in range(n) if sum(cov[y][x] for y in range(n)) == 1]
    mask = [frozenset(p for p in ji if le[p][x]) for x in range(n)]
    assert len(set(mask)) == n, 'JI masks not injective: not distributive'
    # every down-set of the JI poset is a mask
    jl = len(ji); downs = 0
    for b in range(1 << jl):
        s = {ji[i] for i in range(jl) if b >> i & 1}
        if all(q in s for p in s for q in ji if le[q][p]): downs += 1
    assert downs == n, ('not distributive', downs, n)
    h = [len(mask[x]) for x in range(n)]
    for i in range(n):
        for j in range(n):
            if cov[i][j]: assert h[j] == h[i] + 1
    top = max(range(n), key=lambda x: h[x]); bot = min(range(n), key=lambda x: h[x])
    return m, n, le, cov, ji, mask, h, top, bot

def main():
    path, flags = sys.argv[1], sys.argv[2].split('+') if sys.argv[2] else []
    out = sys.argv[3] if len(sys.argv) > 3 else None
    m, n, le, cov, ji, mask, h, top, bot = lattice(path)
    H = h[top]; hi = [x for x in range(n) if h[x] >= 4]; lo = [x for x in range(n) if h[x] <= 3]
    byset = {mask[x]: x for x in range(n)}
    join = lambda x, y: byset[mask[x] | mask[y]]
    cnt = [0]
    def nv():
        cnt[0] += 1; return cnt[0]
    C = []
    f = [[{p: nv() for p in ji} for y in range(n)] for x in range(n)]
    for x in range(n):
        for y in range(n):
            for p in ji:
                for q in ji:
                    if q != p and le[q][p]: C.append([-f[x][y][p], f[x][y][q]])
                for x2 in range(n):
                    if cov[x][x2]: C.append([-f[x][y][p], f[x2][y][p]])
                for y2 in range(n):
                    if cov[y][y2]: C.append([-f[x][y][p], f[x][y2][p]])
    # pf, ga, pre
    pf = [[nv() for w in range(n)] for x in range(n)]
    pre = [[nv() for y in range(n)] for x in range(n)]
    ga = [[nv() for y in range(n)] for x in range(n)]
    for x in range(n):
        for w in range(n):
            ps = mask[w]
            for p in ps: C.append([-pf[x][w], f[x][w][p]])
            C.append([pf[x][w]] + [-f[x][w][p] for p in ps])
            out_ = [p for p in ji if p not in mask[x]]
            for p in out_: C.append([-pre[x][w], -f[x][w][p]])
            C.append([pre[x][w]] + [f[x][w][p] for p in out_])
        for y in range(n):
            ws = [w for w in range(n) if le[y][w]]
            C.append([-ga[x][y]] + [pf[x][w] for w in ws])
            for w in ws: C.append([ga[x][y], -pf[x][w]])
    need = {int(t[2:]) for t in flags if t[:2] in ('EH', 'AH', 'TK', 'TO')}
    if 'EJS2' in flags: need.add(2)
    if 'AR2' in flags: need.add(1)
    if any(t[:2] in ('HA', 'TA', 'NA', 'HT', 'D2', 'XF') for t in flags): need.add(1)
    if 'CGS' in flags: need.add(2)
    if any(t in flags for t in ('HJ2', 'HJF', 'HJA', 'HXd', 'HXc', 'HXb')): need.add(2)
    if 'CGF' in flags: need.add(1)
    if any(t in flags for t in ('HDA', 'HDF', 'HDR', 'HDM', 'HDC', 'HDI', 'HDX', 'HDU')): need.add(1)
    if any(t in flags for t in ('CGA', 'CGB', 'EAF', 'EAB', 'SRF', 'ARF') + ('CWR', 'CWB', 'CWS', 'CWA', 'CWF', 'CWX', 'CWU', 'CWE', 'CWL', 'CWM')): need.add(1)
    if any(t in flags for t in ('JSA', 'JSR', 'JSF', 'JSW', 'JUN', 'AUR', 'AUM', 'AUA', 'DIRU', 'JPA', 'JPF', 'JPW', 'JTOP', 'JSU', 'U4N', 'UFN')): need.add(1)
    if 'JSR' in flags: need.add(2)
    if 'HSN' in flags: need.add(2)
    if any(t in flags for t in ('AUN', 'BUN', 'HIN', 'HIA', 'HIB')): need.add(1)
    J = max(need | {1})
    TRUE = nv(); C.append([TRUE])
    r = [[TRUE if y == bot else -TRUE for y in range(n)]]
    for j in range(1, J + 1):
        rj = [nv() for y in range(n)]
        for y in range(n):
            terms = [r[j - 1][y]]
            C.append([-r[j - 1][y], rj[y]])
            for x in range(n):
                if r[j - 1][x] == -TRUE: continue
                g = nv()   # g <-> ga[x][y] or pre[x][y]
                C += [[-g, ga[x][y], pre[x][y]], [g, -ga[x][y]], [g, -pre[x][y]]]
                t = nv()   # t <-> r[j-1][x] and g
                C += [[-t, r[j - 1][x]], [-t, g], [t, -r[j - 1][x], -g]]
                C.append([-t, rj[y]]); terms.append(t)
            C.append([-rj[y]] + terms)
        r.append(rj)
    # world flags
    for t in flags:
        k = t[2:]
        if t[:2] == 'HU':
            for s in range(n):
                if h[s] <= int(k):
                    for B in hi:
                        if le[s][B]: C.append([f[s][B][p] for p in ji if p not in mask[s]])
        elif t[:2] == 'EH':
            for y in hi: C.append([-r[int(k)][y]])
        elif t[:2] == 'AH':
            for x in range(n):
                for w in hi: C.append([-r[int(k)][x], -pf[x][w]])
        elif t[:2] == 'TK':
            for x in range(n):
                for y in hi: C.append([-r[int(k)][x], -pre[x][y]])
        elif t[:2] == 'TO':
            C.append([-r[int(k)][top]])
        elif t in ('EJS2', 'AR2', 'CY', '', 'TA', 'NA', 'HT2', 'HT2A', 'D2T', 'D2M', 'D2S', 'D2MS', 'D2MST', 'XFA', 'SC', 'CGS', 'CGF', 'CGA', 'CGB', 'EAF', 'EAB', 'SRF', 'ARF') + ('CWR', 'CWB', 'CWS', 'CWA', 'CWF', 'CWX', 'CWU', 'CWE', 'CWL', 'CWM', 'HDA', 'HDF', 'HDR', 'HDM', 'HDC', 'HDI', 'HDX', 'HDU') + ('HJ2', 'HJF', 'HJA', 'HXd', 'HXc', 'HXb') + ('JSA', 'JSR', 'JSF', 'JSW', 'JUN', 'AUR', 'AUM', 'AUA', 'DIRU', 'JPA', 'JPF', 'JPW', 'JTOP', 'JSU', 'U4N', 'UFN', 'XT', 'XE', 'HSN', 'AUN', 'BUN', 'XDA', 'HIN', 'HIA', 'HIB', 'XDR', 'XDE', 'XDO', 'XD2', 'XDH', 'XH2', 'HO2', 'HOT', 'XHN', 'HOW', 'HON') or t[:2] == 'HA' or t[:2] == 'JH': pass
        else: raise SystemExit('unknown flag ' + t)
    # lines
    Q = [q for q in range(n) if h[q] == 2]
    I = H - 2
    lam = {}; X = {}
    for q in Q:
        D = [{p: (TRUE if True else None) for p in ji}]
        D = [{p: TRUE for p in ji}]
        sels = {0: {top: TRUE}}
        for i in range(I):
            cur = D[i]; nxt = {p: nv() for p in ji}
            if i == 0:
                for p in ji:
                    C += [[-nxt[p], f[q][top][p]], [nxt[p], -f[q][top][p]]]
            else:
                sl = {}
                for x in range(n):
                    s = nv(); sl[x] = s
                    mis = [-cur[p] if p in mask[x] else cur[p] for p in ji]
                    for lit in mis: C.append([-s, -lit])
                    C.append([s] + mis)
                    for p in ji:
                        src = f[q][x][p] if h[x] >= 4 else (TRUE if p in mask[x] else -TRUE)
                        C += [[-s, -nxt[p], src], [-s, nxt[p], -src]]
                sels[i] = sl
            D.append(nxt)
        last = D[I]; sl = {}
        for x in range(n):
            s = nv(); sl[x] = s
            mis = [-last[p] if p in mask[x] else last[p] for p in ji]
            for lit in mis: C.append([-s, -lit])
            C.append([s] + mis)
        lam[q] = {y: sl[y] for y in lo}
        X[q] = nv()
        ok = [y for y in lo if le[q][y] and y != q]
        C.append([-X[q]] + [lam[q][y] for y in ok])
        for y in ok: C.append([X[q], -lam[q][y]])
    # cycle set
    S = {q: nv() for q in Q}
    JN = [[next(z for z in range(n) if le[a_][z] and le[b_][z] and all(le[z][w] for w in range(n) if le[a_][w] and le[b_][w])) for b_ in range(n)] for a_ in range(n)]
    C.append([S[q] for q in Q])
    import os as _osf
    if _osf.environ.get('FIX'):                  # §34.3z⁴³³ worker: F fixed to a stored model (same sets); FIXS: S fixed too
        _fm = json.load(open(_osf.environ['FIX'])); assert _fm['sets'] == m['sets']
        for x in range(n):
            for y in range(n):
                for p in ji: C.append([f[x][y][p]] if p in mask[_fm['F'][x][y]] else [-f[x][y][p]])
        if _osf.environ.get('FIXS'):
            for q in Q: C.append([S[q]] if q in _fm['S'] else [-S[q]])
    for q in Q: C.append([-S[q], X[q]])
    for c in Q:
        alts = []
        for e in Q:
            if e == c: continue
            sg = nv(); alts.append(sg)
            C += [[-sg, S[e]], [-sg, X[e]]]
            C.append([-sg] + [lam[c][y] for y in lo if le[e][y]])
            for y in lo: C.append([-sg, -lam[c][y], -lam[e][y]])
        C.append([-S[c]] + alts)
    # §420: S is one simple cycle
    SCv = {}
    if 'SC' in flags:
        for c in Q:
            for e in Q:
                if e == c: continue
                v_ = nv(); SCv[c, e] = v_
                C += [[-v_, S[c]], [-v_, S[e]], [-v_, X[e]]]
                C.append([-v_] + [lam[c][y] for y in lo if le[e][y]])
                for y in lo: C.append([-v_, -lam[c][y], -lam[e][y]])
        for c in Q:
            outs = [SCv[c, e] for e in Q if e != c]; ins = [SCv[e, c] for e in Q if e != c]
            C.append([-S[c]] + outs); C.append([-S[c]] + ins)
            for i1 in range(len(outs)):
                for i2 in range(i1 + 1, len(outs)):
                    C.append([-outs[i1], -outs[i2]]); C.append([-ins[i1], -ins[i2]])
        rt = {c: nv() for c in Q}
        C.append([rt[c] for c in Q])
        for c in Q:
            C.append([-rt[c], S[c]])
            for c2 in Q:
                if c2 > c: C.append([-rt[c], -rt[c2]])
        NR = len(Q)
        rch = [{c: nv() for c in Q} for i in range(NR + 1)]
        for c in Q: C += [[-rch[0][c], rt[c]], [rch[0][c], -rt[c]]]
        for i in range(NR):
            for e in Q:
                alts = [rch[i][e]]
                for c in Q:
                    if c == e: continue
                    ax = nv(); alts.append(ax)
                    C += [[-ax, rch[i][c]], [-ax, SCv[c, e]]]
                C.append([-rch[i + 1][e]] + alts)
        for c in Q: C.append([-S[c], rch[NR][c]])
        import os as _os
        symw = [m['sets'].index(int(t)) for t in _os.environ.get('SYMW', '').split(',') if t]
        if symw:                                    # worker's prefix units: c0 is the root, c_i in S, c_i -> c_{i+1}
            assert all(q in Q for q in symw)
            C.append([rt[symw[0]]])
            for q in symw: C.append([S[q]])
            for i_ in range(len(symw) - 1): C.append([SCv[symw[i_], symw[i_ + 1]]])
            print('  SYMW prefix', symw, flush=True)
    # §34.3z⁴²⁹ world ablations (use with HU0): XT = HT at every atom below a row of S; XE = HT at the cycle's edge atoms
    if 'XT' in flags or 'XE' in flags:
        assert 'SC' in flags
        htc = lambda s0, B: [f[s0][B][p] for p in ji if p not in mask[s0]]
        for s0 in range(n):
            if h[s0] != 1: continue
            for B in range(n):
                if h[B] < 4 or not le[s0][B]: continue
                if 'XT' in flags:
                    for c in Q:
                        if le[s0][c]: C.append([-S[c]] + htc(s0, B))
                if 'XE' in flags:
                    for c in Q:
                        for e in Q:
                            if e != c and byset[mask[c] & mask[e]] == s0:
                                C.append([-SCv[c, e]] + htc(s0, B))
    # §34.3z⁴³⁵: XDH = HT at d only on the hinge regions lam_c <= B <= hingeTop(d, lam_c, lam_p) for a sigma-row c >= d
    # and its sigma-predecessor p (the hypothesis hingeK_U consumes at s = d, L0 = lam_c, L1 = lam_p, b = c); XH2: the same,
    # imposed only when d lies in two distinct sigma-rows.  hingeTop = least T >= lam_c v lam_p with F(d,T) <= T.
    # isd[t] is forced TRUE when d = t (used only negatively); wq(t,T) -> F(t,T) <= T (escape witnesses: sound for UNSAT).
    if 'XDH' in flags or 'XH2' in flags:
        nU_ = lambda x: [-f[bot][top][p] for p in ji if p in mask[x]] + [f[bot][top][p] for p in ji if p not in mask[x]]
        nFe_ = lambda x, y, e: [-f[x][y][p] for p in ji if p in mask[e]] + [f[x][y][p] for p in ji if p not in mask[e]]
        atoms_ = [t for t in range(n) if h[t] == 1]
        isd = {t: nv() for t in atoms_}
        for x in range(n):
            for t in atoms_: C.append(nU_(x) + nFe_(bot, x, t) + [isd[t]])
        wqv = {}
        def WQ(t, T):
            if (t, T) not in wqv:
                w = nv(); wqv[t, T] = w
                for p in ji:
                    if p not in mask[T]: C.append([-w, -f[t][T][p]])
            return wqv[t, T]
        for t in atoms_:
            for c in Q:
                if not le[t][c]: continue
                seconds = [None] if 'XDH' in flags else [c2 for c2 in Q if c2 != c and le[t][c2]]
                for pp in Q:
                    if pp == c or (pp, c) not in SCv: continue
                    for y0 in lo:
                        if not le[c][y0]: continue
                        for y1 in lo:
                            if y1 == y0 or not le[pp][y1] or not le[c][y1]: continue
                            for B in hi:
                                if not le[y0][B]: continue
                                wit = [WQ(t, T) for T in range(n) if le[y0][T] and le[y1][T] and not le[B][T]]
                                base = [-isd[t], -SCv[pp, c], -lam[c][y0], -lam[pp][y1]] + htc(t, B) + wit
                                for c2 in seconds:
                                    C.append(base + ([] if c2 is None else [-S[c2]]))
    # brief436: hinge-OUTPUT flags HO2 / HOT and the separation flag XHN (see header)
    if any(t_ in flags for t_ in ('HO2', 'HOT', 'XHN', 'HOW', 'HON')):
        assert 'SC' in flags
        nU6 = lambda x: [-f[bot][top][p] for p in ji if p in mask[x]] + [f[bot][top][p] for p in ji if p not in mask[x]]
        nFe6 = lambda x, y, e: [-f[x][y][p] for p in ji if p in mask[e]] + [f[x][y][p] for p in ji if p not in mask[e]]
        atoms6 = [t for t in range(n) if h[t] == 1]
        isd6 = {t: nv() for t in atoms6}                      # forced TRUE when d = t
        for x in range(n):
            for t in atoms6: C.append(nU6(x) + nFe6(bot, x, t) + [isd6[t]])
        two6 = {}
        for t in atoms6:
            for c in Q:
                if not le[t][c]: continue
                v6 = nv(); two6[t, c] = v6                    # forced TRUE when another sigma-row contains t
                for c2 in Q:
                    if c2 != c and le[t][c2]: C.append([v6, -S[c2]])
        pq6 = {}
        def PQ6(t, T):                                        # forced TRUE when F(t,T) <= T
            if (t, T) not in pq6:
                v6 = nv(); pq6[t, T] = v6
                C.append([v6] + [f[t][T][p] for p in ji if p not in mask[T]])
            return pq6[t, T]
        wq6 = {}
        def WQ6(t, T):                                        # -> F(t,T) <= T
            if (t, T) not in wq6:
                v6 = nv(); wq6[t, T] = v6
                for p in ji:
                    if p not in mask[T]: C.append([-v6, -f[t][T][p]])
            return wq6[t, T]
        for t in atoms6:
            for c in Q:
                if not le[t][c]: continue
                for pp in Q:
                    if pp == c or (pp, c) not in SCv: continue
                    for y0 in lo:
                        if not le[c][y0] or h[y0] != 3: continue
                        for y1 in lo:
                            if y1 == y0 or not le[pp][y1] or not le[c][y1] or h[y1] != 3: continue
                            base = [-isd6[t], -two6[t, c], -SCv[pp, c], -lam[c][y0], -lam[pp][y1]]
                            Ts = [T for T in range(n) if le[y0][T] and le[y1][T]]
                            outs = lambda T: [f[t][T][p] for p in ji if le[p][y0] and p != t]
                            if 'HO2' in flags:
                                for T in Ts:
                                    esc = [WQ6(t, T2) for T2 in Ts if not le[T][T2]]
                                    C.append(base + [-PQ6(t, T)] + esc + outs(T))
                            if 'HOW' in flags:                # output into the in-edge column lam_c v lam_p
                                yj = join(y0, y1)
                                for T in Ts:
                                    esc = [WQ6(t, T2) for T2 in Ts if not le[T][T2]]
                                    C.append(base + [-PQ6(t, T)] + esc + [f[t][T][p] for p in ji if le[p][yj] and p != t])
                            if 'HOT' in flags:
                                C.append(base + outs(top))
        if 'HON' in flags:                                    # existential: HO2 FAILS at some sigma-row c >= d
            tup = []
            for t in atoms6:
                for c in Q:
                    if not le[t][c]: continue
                    c2s = [c2 for c2 in Q if c2 != c and le[t][c2]]
                    if not c2s: continue
                    for pp in Q:
                        if pp == c or (pp, c) not in SCv: continue
                        for y0 in lo:
                            if not le[c][y0] or h[y0] != 3: continue
                            for y1 in lo:
                                if y1 == y0 or not le[pp][y1] or not le[c][y1] or h[y1] != 3: continue
                                Ts = [T for T in range(n) if le[y0][T] and le[y1][T]]
                                for T in Ts:                      # T = U_c exactly, and no JI of y0 other than t below F(t,T)
                                    w6 = nv(); tup.append(w6)
                                    C.append([-w6, SCv[pp, c]]); C.append([-w6, lam[c][y0]]); C.append([-w6, lam[pp][y1]])
                                    C.append([-w6] + [S[c2] for c2 in c2s])
                                    for p in ji:
                                        if p not in mask[T]: C.append([-w6, -f[t][T][p]])
                                        if le[p][y0] and p != t: C.append([-w6, -f[t][T][p]])
                                    for T2 in Ts:
                                        if not le[T][T2]: C.append([-w6] + [f[t][T2][p] for p in ji if p not in mask[T2]])
                                    for x in range(n):
                                        for p in ji:
                                            C.append([-w6] + nU6(x) + ([f[bot][x][p]] if p in mask[t] else [-f[bot][x][p]]))
            C.append(tup)
        if 'XHN' in flags:                                    # existential: some tuple witnesses a pin in the region
            tup = []
            for t in atoms6:
                for c in Q:
                    if not le[t][c]: continue
                    c2s = [c2 for c2 in Q if c2 != c and le[t][c2]]
                    if not c2s: continue
                    for pp in Q:
                        if pp == c or (pp, c) not in SCv: continue
                        for y0 in lo:
                            if not le[c][y0] or h[y0] != 3: continue
                            for y1 in lo:
                                if y1 == y0 or not le[pp][y1] or not le[c][y1] or h[y1] != 3: continue
                                Ts = [T for T in range(n) if le[y0][T] and le[y1][T]]
                                for B in hi:
                                    if not (le[y0][B] and le[t][B]): continue
                                    w6 = nv(); tup.append(w6)
                                    C.append([-w6, SCv[pp, c]]); C.append([-w6, lam[c][y0]]); C.append([-w6, lam[pp][y1]])
                                    C.append([-w6] + [S[c2] for c2 in c2s])
                                    for p in ji:                  # pin: F(t,B) <= t
                                        if p not in mask[t]: C.append([-w6, -f[t][B][p]])
                                    for T in Ts:                  # B <= U: every T >= y0 v y1 with B not <= T is not prefixed
                                        if not le[B][T]: C.append([-w6] + [f[t][T][p] for p in ji if p not in mask[T]])
                                    for x in range(n):            # d = t: u = x -> F(bot,x) = t
                                        for p in ji:
                                            C.append([-w6] + nU6(x) + ([f[bot][x][p]] if p in mask[t] else [-f[bot][x][p]]))
            C.append(tup)
    # §34.3z⁴³¹ worker (written from the statement, not from brief431): u = F(bot,top), d = F(bot,u)
    if any(t in flags for t in ('HSN', 'AUN', 'BUN', 'XDA', 'HIN', 'HIA', 'HIB', 'XDR', 'XDE', 'XDO', 'XD2', 'XDH', 'XH2')):
        nU = lambda x: [-f[bot][top][p] for p in ji if p in mask[x]] + [f[bot][top][p] for p in ji if p not in mask[x]]  # u != x
        nFe = lambda x, y, e: [-f[x][y][p] for p in ji if p in mask[e]] + [f[x][y][p] for p in ji if p not in mask[e]]  # F(x,y) != e
        for x in range(n):
            if 'HSN' in flags: C.append(nU(x) + [-r[2][x]])                      # SAT = u not in R_2 (r exact)
            if 'BUN' in flags:                                                    # SAT = b(u) not in R_1
                for z in range(n): C.append(nU(x) + [-r[1][z], -pre[z][x]])
            if 'AUN' in flags:                                                    # SAT = no z in R_1 has u <= a(z)
                for z in range(n): C.append(nU(x) + [-r[1][z], -ga[z][x]])
            # §34.3z⁴³² HubInt: SAT = no flat z with d <= z <= u routes u (HIN: u <= a(z) or F(z,u) <= z; HIA: a-route only;
            # HIB: b-route only).  d = F(bot,u) = F(bot,x) when u = x; "d <= z" is F(bot,x) <= z.
            for z in range(n):
                if not le[z][x]: continue
                nd = [f[bot][x][p] for p in ji if p not in mask[z]]            # NOT F(bot,x) <= z
                if 'HIN' in flags or 'HIA' in flags: C.append(nU(x) + [-r[1][z]] + nd + [-ga[z][x]])
                if 'HIN' in flags or 'HIB' in flags: C.append(nU(x) + [-r[1][z]] + nd + [-pre[z][x]])
            if 'XDE' in flags or 'XDO' in flags:   # §34.3z⁴³⁴: d an atom, sigma-edge c -> e with d <= c (XDO) or d <= c or
                # d <= e (XDE): F(d, lam_c v lam_e) not <= d  (the edge column; h(lam_c v lam_e) = 4 checked per pair)
                for t0 in range(n):
                    if h[t0] != 1: continue
                    for c in Q:
                        for e in Q:
                            if e == c or (c, e) not in SCv: continue
                            if not (le[t0][c] or ('XDE' in flags and le[t0][e])): continue
                            for y1 in lo:
                                if not le[c][y1]: continue
                                for y2 in lo:
                                    if not le[e][y2] or y2 == y1: continue
                                    B = JN[y1][y2]
                                    if h[B] < 4: continue
                                    C.append(nU(x) + nFe(bot, x, t0) + [-SCv[c, e], -lam[c][y1], -lam[e][y2]] + [f[t0][B][p] for p in ji if p not in mask[t0]])
            if 'XD2' in flags:      # §34.3z⁴³⁴: XDR only when d lies in two distinct sigma-rows c, c2
                for t0 in range(n):
                    if h[t0] != 1: continue
                    for c in Q:
                        if not le[t0][c]: continue
                        for c2 in Q:
                            if c2 == c or not le[t0][c2]: continue
                            for y in lo:
                                if not le[c][y]: continue
                                for B in hi:
                                    if le[y][B]:
                                        C.append(nU(x) + nFe(bot, x, t0) + [-S[c], -S[c2], -lam[c][y]] + [f[t0][B][p] for p in ji if p not in mask[t0]])
            if 'XDR' in flags:      # §34.3z⁴³³ worker: d an atom, c in S with d <= c, lam_c <= B, h(B) >= 4 -> F(d,B) not <= d
                for t0 in range(n):
                    if h[t0] != 1: continue
                    for c in Q:
                        if not le[t0][c]: continue
                        for y in lo:
                            if not le[c][y]: continue
                            for B in hi:
                                if le[y][B]:
                                    C.append(nU(x) + nFe(bot, x, t0) + [-S[c], -lam[c][y]] + [f[t0][B][p] for p in ji if p not in mask[t0]])
            if 'XDA' in flags:                                                    # world: d an atom -> HT at d
                for t0 in range(n):
                    if h[t0] != 1: continue
                    for B in hi:
                        if le[t0][B]: C.append(nU(x) + nFe(bot, x, t0) + [f[t0][B][p] for p in ji if p not in mask[t0]])
    geJall = None
    def mkgeJ():
        g = [nv() for z in range(n)]
        for z in range(n):
            us = []
            for c in Q:
                u_ = nv(); us.append(u_)
                C.append([-u_, S[c]]); C.append([-u_] + [lam[c][x] for x in lo if not le[x][z]])
            C.append([g[z]] + us)
        return g
    hiz = [z for z in range(n) if h[z] >= 4]
    if 'CGA' in flags or 'CGB' in flags:
        geJall = mkgeJ()
        for y in range(n):
            for z in hiz: C.append([-r[1][y], -ga[y][z], -geJall[z]])
    if 'CGA' in flags:
        for z in range(n):
            for w in range(n):
                for x in hiz: C.append([-r[1][z], -ga[z][w], -ga[w][x], -geJall[x]])
    if 'CGB' in flags:
        for xf in range(n):
            for y in range(n):
                for x in hiz: C.append([-r[1][xf], -pre[xf][y], -ga[y][x], -geJall[x]])
    meet2 = lambda x, y: byset[mask[x] & mask[y]]
    CW = [t for t in ('CWR', 'CWB', 'CWS', 'CWA', 'CWF', 'CWX', 'CWU', 'CWE', 'CWL', 'CWM') if t in flags]
    if CW:
        gJ = mkgeJ() if geJall is None else geJall
        wit = [nv() for z in range(n)]          # forced TRUE when z is a witness (J <= a(z) or J <= a(a(z)))
        for z in range(n):
            for x in hiz: C.append([wit[z], -ga[z][x], -gJ[x]])
            for w in range(n):
                for x in hiz: C.append([wit[z], -ga[z][w], -ga[w][x], -gJ[x]])
        atomSel = {}
        for p in ji:
            es = [v_ for (c, e), v_ in SCv.items() if meet2(c, e) == p]
            av = nv(); atomSel[p] = av
            C.append([-av] + es)
            for v_ in es: C.append([av, -v_])
        leS = [nv() for z in range(n)]          # forced TRUE when z <= s_C
        for z in range(n): C.append([leS[z]] + [-atomSel[p] for p in mask[z]])
        for z in range(n):
            if 'CWS' in CW: C.append([-leS[z], -r[1][z], -wit[z]])
            for c in Q:
                if 'CWR' in CW and z == c: C.append([-S[c], -r[1][c], -wit[c]])
                if 'CWB' in CW and le[z][c]: C.append([-S[c], -r[1][z], -wit[z]])
                if 'CWA' in CW: C.append([-S[c], -r[1][z], -ga[z][c], -wit[z]])
                if 'CWF' in CW: C.append([-S[c], -r[1][c], -r[1][z], -ga[z][c], -wit[z]])
                if 'CWX' in CW: C.append([-S[c], -leS[z], -r[1][z], -ga[z][c], -wit[z]])
                if 'CWU' in CW and le[c][z]: C.append([-S[c], -r[1][z], -wit[z]])
            if 'CWL' in CW:
                for c in Q:
                    for x in lo: C.append([-S[c], -r[1][c], -lam[c][x], -ga[z][x], -r[1][z], -wit[z]])
            if 'CWM' in CW:
                for (p_, c), v1 in SCv.items():
                    for (c2, e), v2 in SCv.items():
                        if c2 != c: continue
                        if le[meet2(p_, c)][z] and le[meet2(c, e)][z]:
                            C.append([-v1, -v2, -r[1][c], -r[1][z], -ga[z][c], -wit[z]])
            if 'CWE' in CW:                     # mutant: a(z) >= EVERY row of S
                cov = [nv() for c in Q]
                for k_, c in enumerate(Q): C += [[-cov[k_], S[c]], [-cov[k_], -ga[z][c]]]
                C.append([-r[1][z], -wit[z]] + cov)
    # §34.3z⁴²³ HingeCoverX columns (worker's encoding, written from the statement)
    HJC = [t for t in ('HJ2', 'HJF', 'HJA', 'HXd', 'HXc', 'HXb') if t in flags]
    HDC = [t for t in ('HDA', 'HDF', 'HDR', 'HDM', 'HDC', 'HDI', 'HDX', 'HDU') if t in flags]
    JSC = [t for t in ('JSA', 'JSR', 'JSF', 'JSW', 'JUN', 'AUR', 'AUM', 'AUA', 'DIRU', 'JPA', 'JPF', 'JPW', 'JTOP', 'JSU', 'U4N', 'UFN') if t in flags]
    if JSC: assert 'SC' in flags, 'brief428 columns need SC'
    if HJC or HDC or JSC or any(t[:2] == 'JH' for t in flags):
        inJ = {}
        for p in ji:
            iv = nv(); inJ[p] = iv; ws = []
            for c in Q:
                for x in lo:
                    if p in mask[x]:
                        w_ = nv(); ws.append(w_)
                        C += [[-w_, S[c]], [-w_, lam[c][x]], [w_, -S[c], -lam[c][x]]]
            C.append([-iv] + ws)
            for w_ in ws: C.append([iv, -w_])
        for t in flags:
            if t[:2] == 'JH':
                d_ = int(t[2:]); zs = [z for z in range(n) if h[z] <= d_]
                sel = {z: nv() for z in zs}; C.append(list(sel.values()))
                for z in zs:
                    for p in ji:
                        if p not in mask[z]: C.append([-sel[z], -inJ[p]])
    EXACT = any(t in flags for t in ('HXd', 'HXc', 'HXb'))
    if HJC:
        rowsQ = Q
        E_ = {}
        for b0 in Q:
            for b1 in Q:
                if b1 == b0 or h[meet2(b0, b1)] != 1: continue
                ev = nv(); E_[b0, b1] = ev        # forced TRUE when b0 -> b1 is a row-graph edge
                for x0 in lo:
                    if not le[b1][x0]: continue
                    for x1 in lo:
                        if x1 == x0 or not le[b1][x1]: continue
                        C.append([ev, -X[b0], -X[b1], -lam[b0][x0], -lam[b1][x1]])
                if EXACT:
                    C += [[-ev, X[b0]], [-ev, X[b1]]]
                    C.append([-ev] + [lam[b0][x] for x in lo if le[b1][x]])
                    for x in lo: C.append([-ev, -lam[b0][x], -lam[b1][x]])
        lineOK = {}
        def lok(x, y):
            if (x, y) not in lineOK:
                lv = nv(); lineOK[x, y] = lv    # forced TRUE when x <= J v y
                C.append([lv] + [-inJ[p] for p in mask[x] if p not in mask[y]])
                if EXACT:
                    for p in mask[x]:
                        if p not in mask[y]: C.append([-lv, inJ[p]])
            return lineOK[x, y]
        LB = {}
        def lb(b, y):
            if (b, y) not in LB:
                v_ = nv(); LB[b, y] = v_       # forced TRUE when lam(b) <= J v y
                for x in lo:
                    if le[b][x] and x != b: C.append([v_, -lam[b][x], -lok(x, y)])
                if EXACT:
                    okx = [x for x in lo if le[b][x] and x != b]
                    C.append([-v_] + [lam[b][x] for x in okx])
                    for x in okx: C.append([-v_, -lam[b][x], lok(x, y)])
            return LB[b, y]
        ys = range(n) if ('HJ2' in HJC or 'HJF' in HJC) else []
        diag = {}; cover = {}
        def mk_cover(y):
            if y in cover: return cover[y]
            adm = {}; admw = {}
            for (b0, b1), ev in E_.items():
                if not le[meet2(b0, b1)][y]: continue
                if b1 not in adm: adm[b1] = nv()  # forced TRUE when some admissible edge targets b1
                C.append([adm[b1], -ev, -lb(b0, y), -lb(b1, y)])
                if EXACT:
                    tv = nv(); admw.setdefault(b1, []).append(tv)
                    C.extend([[-tv, ev], [-tv, lb(b0, y)], [-tv, lb(b1, y)]])
            cv = nv(); cover[y] = cv; bads = []
            for p in ji:
                if p in mask[y]: continue
                bd = nv(); bads.append(bd)
                C.append([-bd, inJ[p]])
                for b1, av in adm.items():
                    if p in mask[b1]: C.append([-bd, -av])
            C.append([cv] + bads)
            if EXACT:
                for b1, av in adm.items(): C.append([-av] + admw[b1])
                for p in ji:
                    if p in mask[y]: continue
                    C.append([-cv, -inJ[p]] + [av for b1, av in adm.items() if p in mask[b1]])
            return cv
        def mk_diag(y):
            if y in diag: return diag[y]
            dv = nv(); diag[y] = dv
            for e in range(n):
                if not le[y][e]: continue
                ee = nv()   # forced TRUE when e = J v y
                C.append([ee] + [-inJ[p] for p in mask[e] if p not in mask[y]] + [inJ[p] for p in ji if p not in mask[e]])
                C.append([dv, -ee] + [-f[y][e][p] for p in mask[y]])
                if EXACT:
                    for p in mask[e]:
                        if p not in mask[y]: C.append([-ee, inJ[p]])
                    for p in ji:
                        if p not in mask[e]: C.append([-ee, -inJ[p]])
                    for p in mask[y]: C.append([-dv, -ee, f[y][e][p]])
            return dv
        if EXACT:
            selJ = {}
            for z in range(n):
                sj = nv(); selJ[z] = sj
                mis = [-inJ[p] if p in mask[z] else inJ[p] for p in ji]
                for lit in mis: C.append([-sj, -lit])
                C.append([sj] + mis)
            ysel = {}
            for y in range(n):
                yv = nv(); ysel[y] = yv; C.append([-yv, r[2][y]])
                cw = []
                for z in range(n):
                    w_ = nv(); cw.append(w_); C += [[-w_, selJ[z]], [-w_, ga[y][z]]]
                C.append([-yv] + cw)
                if 'HXd' in flags: C.append([-yv, -mk_diag(y)])
                if 'HXc' in flags: C.append([-yv, -mk_cover(y)])
                if 'HXb' in flags: C.append([-yv, -mk_diag(y), -mk_cover(y)])
            C.append(list(ysel.values()))
        for y in ys:
            if 'HJ2' in HJC: C.append([-r[2][y], -mk_diag(y), -mk_cover(y)])
            if 'HJF' in HJC: C.append([-r[1][y], -mk_diag(y), -mk_cover(y)])
        if 'HJA' in HJC:
            # y = a(z): eqa[z][y] forced TRUE when y = a(z) (y post-fixed in row z, every w > y not post-fixed)
            for z in range(n):
                for y in range(n):
                    if not le[z][y]: continue
                    eq = nv()
                    C.append([eq, -pf[z][y]] + [pf[z][w] for w in range(n) if le[y][w] and w != y])
                    C.append([-r[1][z], -eq, -mk_cover(y)])
    if HDC:
        # ---- §34.3z⁴²⁵ HJDa (worker's encoding, written from the statement) ----
        EDn = {}                                   # exact full-graph edge literal b0 -> b1 with atom meet
        for b0 in Q:
            for b1 in Q:
                if b1 == b0 or h[meet2(b0, b1)] != 1: continue
                ev = nv(); EDn[b0, b1] = ev
                C.extend([[-ev, X[b0]], [-ev, X[b1]]])
                C.append([-ev] + [lam[b0][x] for x in lo if le[b1][x]])
                for x in lo: C.append([-ev, -lam[b0][x], -lam[b1][x]])
                for x0 in lo:
                    if not le[b1][x0]: continue
                    for x1 in lo:
                        if x1 == x0 or not le[b1][x1]: continue
                        C.append([ev, -X[b0], -X[b1], -lam[b0][x0], -lam[b1][x1]])
        geJ = {}
        for T in range(n):                          # geJ[T] <-> J <= T (exact)
            g_ = nv(); geJ[T] = g_; out_ = [p for p in ji if p not in mask[T]]
            for p in out_: C.append([-g_, -inJ[p]])
            C.append([g_] + [inJ[p] for p in out_])
        tb = {}; eqT = {}; gT = {}
        for y in range(n):
            ups = [T for T in range(n) if le[y][T]]
            cand = {}
            for T in ups:                           # cand <-> J <= T and F(y,T) <= T (exact)
                cv = nv(); cand[T] = cv; out_ = [p for p in ji if p not in mask[T]]
                C.append([-cv, geJ[T]])
                for p in out_: C.append([-cv, -f[y][T][p]])
                C.append([cv, -geJ[T]] + [f[y][T][p] for p in out_])
            for p in ji:                            # tb(y,p) <-> p <= T_y = meet of the candidates (exact)
                tv = nv(); tb[y, p] = tv
                if p in mask[y]: C.append([tv]); continue
                offs = [T for T in ups if p not in mask[T]]
                for T in offs: C.append([-cand[T], -tv])
                C.append([tv] + [cand[T] for T in offs])
            for e in ups:                           # eqT(y,e) <-> T_y = e (exact)
                qv = nv(); eqT[y, e] = qv
                lits = [tb[y, p] if p in mask[e] else -tb[y, p] for p in ji]
                for l_ in lits: C.append([-qv, l_])
                C.append([qv] + [-l_ for l_ in lits])
            for p in ji:                            # gT(y,p) <-> p <= F(y,T_y) (exact; T_y unique)
                gv = nv(); gT[y, p] = gv
                for e in ups:
                    C.extend([[-eqT[y, e], -f[y][e][p], gv], [-eqT[y, e], f[y][e][p], -gv]])
        lT = {}
        def lTv(b, y):                              # forced TRUE when lam(b) <= T_y
            if (b, y) not in lT:
                v_ = nv(); lT[b, y] = v_
                for x in lo:
                    if le[b][x] and x != b: C.append([v_, -lam[b][x]] + [-tb[y, p] for p in mask[x]])
            return lT[b, y]
        dmv = {}
        def dm(m_, y):                              # forced TRUE when m v F(m,T_y) <= F(y,T_y)
            if (m_, y) not in dmv:
                v_ = nv(); dmv[m_, y] = v_
                for e in range(n):
                    if not le[y][e]: continue
                    ws = []                          # ws: some p with p <= F(m,e), p not<= F(y,e)
                    for p in ji:
                        w_ = nv(); ws.append(w_)
                        C.extend([[-w_, f[m_][e][p]], [-w_, -f[y][e][p]]])
                    C.append([v_, -eqT[y, e]] + [-f[y][e][p] for p in mask[m_]] + ws)
            return dmv[m_, y]
        badY = {}
        def bad(y, mode='all'):                     # disjunction of literals, each -> a real failure of D1 or D2 at y
            if (y, mode) in badY: return badY[y, mode]
            nd1 = nv(); C.append([-nd1] + [-gT[y, p] for p in mask[y]])
            adm = {}
            for (b0, b1), ev in EDn.items():
                m_ = meet2(b0, b1)
                if mode == 'cyc' and (b0, b1) not in SCv: continue
                if mode == 'into' and b1 not in S: continue
                extra = [-SCv[b0, b1]] if mode == 'cyc' else ([-S[b1]] if mode == 'into' else [])
                if b1 not in adm: adm[b1] = nv()
                C.append([adm[b1], -ev, -lTv(b0, y), -lTv(b1, y), -dm(m_, y)] + extra)
            bds = []
            for p in ji:
                if p in mask[y]: continue
                bd = nv(); bds.append(bd); C.append([-bd, inJ[p]])
                for b1, av in adm.items():
                    if p in mask[b1]: C.append([-bd, -av])
            badY[y, mode] = [nd1] + bds
            return badY[y, mode]
        if 'HDF' in HDC:
            for y in range(n): C.append([-r[1][y]] + bad(y))
        usel = []
        if any(t in HDC for t in ('HDA', 'HDR', 'HDM', 'HDC', 'HDI', 'HDX', 'HDU')):
            for z in range(n):
                ups1 = [w for w in range(n) if cov[z][w]]
                for y in range(n):
                    eq = nv()                        # eq <-> y = a(z) (exact via ga bits)
                    lits = [ga[z][p] if p in mask[y] else -ga[z][p] for p in ji]
                    for l_ in lits: C.append([-eq, l_])
                    C.append([eq] + [-l_ for l_ in lits])
                    if 'HDA' in HDC: C.append([-r[1][z], -eq] + bad(y))
                    if 'HDR' in HDC: C.append([-r[1][z], -ga[z][z], -eq] + bad(y))          # rising z only
                    if 'HDM' in HDC: C.append([-r[1][z], -eq] + [r[1][w] for w in ups1] + bad(y))   # maximal flat z
                    if 'HDC' in HDC: C.append([-r[1][z], -eq] + bad(y, 'cyc'))              # cycle edges only
                    if 'HDI' in HDC: C.append([-r[1][z], -eq] + bad(y, 'into'))             # edges into cycle rows
                    if 'HDX' in HDC:                  # rising, maximal flat z, cycle edges only
                        C.append([-r[1][z], -ga[z][z], -eq] + [r[1][w] for w in ups1] + bad(y, 'cyc'))
                    if 'HDU' in HDC:                  # SAT = SOME maximal flat z has y = a(z) failing (all edges)
                        u_ = nv(); usel.append((z, u_))
                        C.append([-u_, eq]); C.append([-u_] + bad(y))
            if 'HDU' in HDC:
                sel = {}
                for z, u_ in usel: sel.setdefault(z, []).append(u_)
                zs = {z: nv() for z in sel}
                C.append(list(zs.values()))
                for z, sv in zs.items():
                    C.append([-sv, r[1][z]])
                    for w in range(n):
                        if cov[z][w]: C.append([-sv, -r[1][w]])
                    C.append([-sv] + sel[z])

    if JSC:
        # ---- brief428 JointDom columns (joint bound T* = least w >= J_C with F(m,w) <= w for every edge atom m) ----
        atomsL = [x for x in range(n) if h[x] == 1]
        eat = {}
        for x in atomsL:                           # eat[x] <-> x is an edge atom of the cycle S (exact)
            es = [v_ for (c, e), v_ in SCv.items() if meet2(c, e) == x]
            ev = nv(); eat[x] = ev
            C.append([-ev] + es)
            for v_ in es: C.append([ev, -v_])
        geJs = {}
        for w in range(n):                         # geJs[w] <-> J <= w (exact)
            g_ = nv(); geJs[w] = g_; out_ = [p for p in ji if p not in mask[w]]
            for p in out_: C.append([-g_, -inJ[p]])
            C.append([g_] + [inJ[p] for p in out_])
        candS = {}
        for w in range(n):                         # candS[w] <-> J <= w and F(m,w) <= w for every edge atom m (exact)
            cv = nv(); candS[w] = cv; out_ = [p for p in ji if p not in mask[w]]
            C.append([-cv, geJs[w]])
            qs = []
            for x in atomsL:
                pw = nv()                           # pw <-> F(x,w) <= w (exact)
                for p in out_: C.append([-pw, -f[x][w][p]])
                C.append([pw] + [f[x][w][p] for p in out_])
                C.append([-cv, -eat[x], pw])
                q_ = nv(); qs.append(q_); C += [[-q_, eat[x]], [-q_, -pw]]
            C.append([cv, -geJs[w]] + qs)
        ts = {}
        for p in ji:                               # ts[p] <-> p <= T* = meet of the candidates (exact)
            tv = nv(); ts[p] = tv
            offs = [w for w in range(n) if p not in mask[w]]
            for w in offs: C.append([-candS[w], -tv])
            C.append([tv] + [candS[w] for w in offs])
        eqS = {}
        for e in range(n):                         # eqS[e] <-> T* = e (exact)
            qv = nv(); eqS[e] = qv
            lits = [ts[p] if p in mask[e] else -ts[p] for p in ji]
            for l_ in lits: C.append([-qv, l_])
            C.append([qv] + [-l_ for l_ in lits])
        npv = {}
        def nP(y):                                 # nP(y) -> NOT (T* <= F(y,T*))
            if y not in npv:
                v_ = nv(); npv[y] = v_
                for e in range(n): C.append([-v_, -eqS[e]] + [-f[y][e][p] for p in mask[e]])
            return npv[y]
        eqa = {}
        def eqA(z, y):                             # eqA <-> y = a(z) (exact via ga bits)
            if (z, y) not in eqa:
                q_ = nv(); eqa[z, y] = q_
                lits = [ga[z][p] if p in mask[y] else -ga[z][p] for p in ji]
                for l_ in lits: C.append([-q_, l_])
                C.append([q_] + [-l_ for l_ in lits])
            return eqa[z, y]
        if 'JSA' in JSC:                           # SAT = NO RISING flat z has T* <= F(a(z),T*) (y = a(z) >= z: rising)
            for z in range(n):
                for y in range(n):
                    if le[z][y]: C.append([-r[1][z], -eqA(z, y), nP(y)])
        if 'U4N' in JSC or 'UFN' in JSC:           # §34.3z⁴³⁰: u = F(bot, top)
            neqU = lambda x: [-f[bot][top][p] for p in ji if p in mask[x]] + [f[bot][top][p] for p in ji if p not in mask[x]]
            for x in range(n):
                if 'U4N' in JSC and h[x] == 4: C.append(neqU(x))                       # SAT = h(u) != 4
                if 'UFN' in JSC: C.append(neqU(x) + [-f[x][top][p] for p in ji])       # SAT = F(u, top) != top
        if 'JSU' in JSC:                           # §34.3z⁴²⁹: SAT = NO flat z (rising or not) has T* <= F(a(z),T*)
            for z in range(n):
                for y in range(n): C.append([-r[1][z], -eqA(z, y), nP(y)])
        if 'JSR' in JSC:                           # SAT = NO y in R_2 has T* <= F(y,T*)
            for y in range(n): C.append([-r[2][y], nP(y)])
        if 'JSF' in JSC:                           # mutant: SAT = NO flat y has T* <= F(y,T*)
            for y in range(n): C.append([-r[1][y], nP(y)])
        if 'JSW' in JSC:                           # mutant: SAT = SOME maximal RISING flat z has NOT T* <= F(a(z),T*)
            zsel = {z: nv() for z in range(n)}; C.append(list(zsel.values()))
            for z in range(n):
                C.append([-zsel[z], r[1][z]]); C.append([-zsel[z], ga[z][z]])     # z rising
                for w in range(n):
                    if cov[z][w]: C.append([-zsel[z], -r[1][w]])
                for y in range(n):
                    if le[z][y]: C.append([-zsel[z], -eqA(z, y), nP(y)])
        if 'JUN' in JSC:                           # SAT = some JI p <= T* with p not<= F(a(z),T*) for every RISING flat z
            nfp = {}
            for y in range(n):
                for p in ji:
                    v_ = nv(); nfp[y, p] = v_       # nfp -> NOT p <= F(y,T*)
                    for e in range(n): C.append([-v_, -eqS[e], -f[y][e][p]])
            psel = {p: nv() for p in ji}; C.append(list(psel.values()))
            for p in ji:
                C.append([-psel[p], ts[p]])
                for z in range(n):
                    for y in range(n):
                        if le[z][y]: C.append([-psel[p], -r[1][z], -eqA(z, y), nfp[y, p]])



        if 'JTOP' in JSC:                          # flag: J_C = top (every JI below J)
            for p in ji: C.append([inJ[p]])
        if any(t_ in JSC for t_ in ('JPA', 'JPF', 'JPW')):
            # ---- JBridge-A family: the column J_C itself as certificate ----
            selJe = {}
            for e in range(n):                     # selJe[e] <-> J = e (exact via inJ)
                sj = nv(); selJe[e] = sj
                mis = [-inJ[p] if p in mask[e] else inJ[p] for p in ji]
                for lit in mis: C.append([-sj, -lit])
                C.append([sj] + mis)
            njp = {}
            def nJP(y):                            # nJP(y) -> NOT (J <= F(y,J))
                if y not in njp:
                    v_ = nv(); njp[y] = v_
                    for e in range(n): C.append([-v_, -selJe[e]] + [-f[y][e][p] for p in mask[e]])
                return njp[y]
            if 'JPA' in JSC:                       # SAT = NO flat z (rising or not) has J <= F(a(z),J)
                for z in range(n):
                    for y in range(n): C.append([-r[1][z], -eqA(z, y), nJP(y)])
            if 'JPF' in JSC:                       # mutant (= JBridge): SAT = NO flat y has J <= F(y,J)
                for y in range(n): C.append([-r[1][y], nJP(y)])
            if 'JPW' in JSC:                       # mutant: SAT = SOME maximal flat z has NOT J <= F(a(z),J)
                zsel2 = {z: nv() for z in range(n)}; C.append(list(zsel2.values()))
                for z in range(n):
                    C.append([-zsel2[z], r[1][z]])
                    for w in range(n):
                        if cov[z][w]: C.append([-zsel2[z], -r[1][w]])
                    for y in range(n): C.append([-zsel2[z], -eqA(z, y), nJP(y)])
        if 'AUA' in JSC:                           # SAT = some edge atom x with x not<= a(z) for every flat z
            xs2 = {x: nv() for x in atomsL}; C.append(list(xs2.values()))
            for x in atomsL:
                C.append([-xs2[x], eat[x]])
                for z in range(n): C.append([-xs2[x], -r[1][z], -ga[z][x]])
        if 'DIRU' in JSC:                          # SAT = NO flat z* has F(a(z),T*) <= F(a(z*),T*) for every flat z
            fy = {}
            for y in range(n):
                for p in ji:
                    v_ = nv(); fy[y, p] = v_        # fy <-> p <= F(y,T*) (exact; T* unique)
                    for e in range(n): C.extend([[-eqS[e], -f[y][e][p], v_], [-eqS[e], f[y][e][p], -v_]])
            Fa = {}
            for z in range(n):
                for p in ji:
                    v_ = nv(); Fa[z, p] = v_        # Fa <-> p <= F(a(z),T*) (exact; a(z) unique)
                    for y in range(n):            # every y: a(z) need not lie above z
                        C.extend([[-eqA(z, y), -fy[y, p], v_], [-eqA(z, y), fy[y, p], -v_]])
            vj = {}
            for p in ji:                           # vj -> some flat z has p <= F(a(z),T*)
                v_ = nv(); vj[p] = v_; ts_ = []
                for z in range(n):
                    t_ = nv(); ts_.append(t_); C += [[-t_, r[1][z]], [-t_, Fa[z, p]]]
                C.append([-v_] + ts_)
            for zs_ in range(n):
                us = []
                for p in ji:
                    u_ = nv(); us.append(u_); C += [[-u_, -Fa[zs_, p]], [-u_, vj[p]]]
                C.append([-r[1][zs_]] + us)
        if 'AUR' in JSC or 'AUM' in JSC:
            xsel = {x: nv() for x in atomsL}; C.append(list(xsel.values()))
            for x in atomsL:
                C.append([-xsel[x], eat[x]])
                if 'AUR' in JSC:                   # SAT = some edge atom lies below no rising flat z
                    for z in range(n):
                        if le[x][z]: C.append([-xsel[x], -r[1][z], -ga[z][z]])
                if 'AUM' in JSC:                   # mutant: SAT = some edge atom x has x not<= a(x)
                    C.append([-xsel[x], -ga[x][x]])
    if 'EAF' in flags:
        alts = []
        for (c, e), v_ in SCv.items():
            ax = nv(); alts.append(ax); C += [[-ax, v_], [-ax, -r[1][meet2(c, e)]]]
        C.append(alts)
    if 'EAB' in flags:
        alts = []
        for c in Q:
            for t in range(n):
                if h[t] == 1 and le[t][c]:
                    ax = nv(); alts.append(ax); C += [[-ax, S[c]], [-ax, -r[1][t]]]
        C.append(alts)
    if 'SRF' in flags:
        for c in Q: C.append([-S[c], -r[1][c]])
    if 'ARF' in flags:
        alts = []
        for c in Q:
            ax = nv(); alts.append(ax); C += [[-ax, S[c]], [-ax, -r[1][c]]]
        C.append(alts)
    for col, st in (('CGS', 2), ('CGF', 1)):
        if col not in flags: continue
        geJ = [nv() for z in range(n)]
        for z in range(n):
            us = []
            for c in Q:
                u_ = nv(); us.append(u_)
                C.append([-u_, S[c]]); C.append([-u_] + [lam[c][x] for x in lo if not le[x][z]])
            C.append([geJ[z]] + us)
            for y in range(n): C.append([-r[st][y], -ga[y][z], -geJ[z]])
    # §418 flags
    for t in flags:
        if t[:2] == 'HA':
            for y in range(n):
                if h[y] <= int(t[2:]):
                    for w in hi: C.append([-r[1][y], -pf[y][w]])
    if 'TA' in flags or 'NA' in flags:
        atoms = [t for t in range(n) if h[t] == 1]
        tr = {t: nv() for t in atoms}
        for t in atoms:
            cs = [c for c in Q if le[t][c]]
            C.append([-tr[t]] + [S[c] for c in cs])
            for c in cs: C.append([tr[t], -S[c]])
        for y in range(n):
            below = [t for t in atoms if le[t][y]]
            for w in hi:
                if 'TA' in flags:
                    for t in below: C.append([-tr[t], -r[1][y], -pf[y][w]])
                if 'NA' in flags: C.append([-r[1][y], -pf[y][w]] + [tr[t] for t in below])
    if 'HT2' in flags or 'HT2A' in flags:
        pp = [nv() for z in range(n)]
        for z in range(n):
            outz = [p for p in ji if p not in mask[z]]
            for p in outz: C.append([-pp[z], -f[bot][z][p]])
            C.append([pp[z]] + [f[bot][z][p] for p in outz])
        inA2 = [nv() for z in range(n)]; dz = [nv() for z in range(n)]; up = [nv() for z in range(n)]
        for z in range(n):
            ts = []
            for y in range(n):
                tv = nv(); ts.append(tv)
                C += [[-tv, r[1][y]], [-tv, ga[y][z]], [tv, -r[1][y], -ga[y][z]]]
            C.append([-inA2[z], r[1][z]] + ts); C.append([inA2[z], -r[1][z]])
            for tv in ts: C.append([inA2[z], -tv])
            C += [[-dz[z], pp[z]], [-dz[z], inA2[z]], [dz[z], -pp[z], -inA2[z]]]
        for j in range(n):
            zs = [z for z in range(n) if le[j][z]]
            C.append([-up[j]] + [dz[z] for z in zs])
            for z in zs: C.append([up[j], -dz[z]])
        if 'HT2A' in flags:
            wsel = []
            for c in Q:
                for e in Q:
                    if e == c: continue
                    wv = nv(); wsel.append(wv)
                    C += [[-wv, S[c]], [-wv, S[e]], [-wv, X[c]], [-wv, X[e]]]
                    C.append([-wv] + [lam[c][y] for y in lo if le[e][y]])
                    for y in lo: C.append([-wv, -lam[c][y], -lam[e][y]])
                    for y1 in lo:
                        for y2 in lo:
                            if y1 != y2: C.append([-wv, -lam[c][y1], -lam[e][y2], -up[join(y1, y2)]])
            C.append(wsel)
    # §419
    sets_ = m['sets']
    meetof = lambda x, y: byset[mask[x] & mask[y]]
    if 'XFA' in flags:
        xs = []
        for t in range(n):
            if h[t] != 1: continue
            for w in hi:
                xv = nv(); xs.append(xv); C += [[-xv, r[1][t]], [-xv, pf[t][w]]]
        C.append(xs)
    D2X = [t for t in flags if t in ('D2T', 'D2M', 'D2S', 'D2MS', 'D2MST')]
    if D2X:
        meets = sorted({meetof(c, e) for c in Q for e in Q if c != e})
        ppS = {}
        for s0 in set(meets) | {bot}:
            ppS[s0] = [nv() for z in range(n)]
            for z in hi: C.append([ppS[s0][z]] + [f[s0][z][p] for p in ji if p not in mask[z]])
        def upchain(inX, sbase):
            dz_ = [nv() for z in range(n)]; up_ = [nv() for z in range(n)]
            for z in hi: C.append([dz_[z], -ppS[sbase][z], -inX[z]])
            for j in hi:
                for z in hi:
                    if le[j][z]: C.append([up_[j], -dz_[z]])
            return up_
        upT = upM = upS = None
        if 'D2T' in flags:
            atoms = [t for t in range(n) if h[t] == 1]
            trv = {t: nv() for t in atoms}
            for t in atoms:
                for c in Q:
                    if le[t][c]: C.append([trv[t], -S[c]])
            ytr = [nv() for y in range(n)]
            for y in range(n):
                for t in atoms:
                    if le[t][y]: C.append([ytr[y], -trv[t]])
            inT = [nv() for z in range(n)]
            for z in hi:
                for y in range(n): C.append([inT[z], -r[1][y], -ga[y][z], -ytr[y]])
            upT = upchain(inT, bot)
        if 'D2M' in flags:
            upM = {}
            for t in set(meets):
                inM = [nv() for z in range(n)]
                for z in hi:
                    for y in range(n):
                        if le[t][y]: C.append([inM[z], -r[1][y], -ga[y][z]])
                upM[t] = upchain(inM, bot)
        if 'D2S' in flags:
            inG = [nv() for z in range(n)]
            for z in hi:
                for y in range(n): C.append([inG[z], -r[1][y], -ga[y][z]])
            upS = {t: upchain(inG, t) for t in set(meets)}
        if 'D2MS' in flags:
            upMS = {}
            for t in set(meets):
                inM2 = [nv() for z in range(n)]
                for z in hi:
                    for y in range(n):
                        if le[t][y]: C.append([inM2[z], -r[1][y], -ga[y][z]])
                upMS[t] = upchain(inM2, t)
        if 'D2MST' in flags:
            upMT = {}
            for t in set(meets):
                inM3 = [nv() for z in range(n)]
                for z in hi:
                    for y in range(n):
                        if le[t][y] and le[y][z]: C.append([inM3[z], -r[1][y], -ga[y][z]])
                upMT[t] = upchain(inM3, t)
    # columns on internal edges
    if 'AR2' in flags:
        inA = [nv() for y in range(n)]
        for y in range(n):
            for x in range(n): C.append([inA[y], -r[1][x], -ga[x][y]])
            C.append([inA[y], -r[1][y]])
    for c in Q:
        for e in Q:
            if e == c: continue
            for y1 in lo:
                if not le[e][y1]: continue
                for y2 in lo:
                    if y2 == y1: continue
                    j = join(y1, y2); base = [-S[c], -S[e], -lam[c][y1], -lam[e][y2]]
                    if 'EJS2' in flags: C.append(base + [-r[2][j]])
                    if 'AR2' in flags: C.append(base + [-inA[j]])
                    if 'HT2' in flags: C.append(base + [-up[j]])
                    if 'D2T' in flags: C.append(base + [-upT[j]])
                    if 'D2M' in flags: C.append(base + [-upM[meetof(c, e)][j]])
                    if 'D2S' in flags: C.append(base + [-upS[meetof(c, e)][j]])
                    if 'D2MS' in flags: C.append(base + [-upMS[meetof(c, e)][j]])
                    if 'D2MST' in flags: C.append(base + [-upMT[meetof(c, e)][j]])
    print(f'enc417 {path} {"+".join(flags)}: n={n} H={H} |JI|={len(ji)} vars={cnt[0]} clauses={len(C)}', flush=True)
    print('SAT means: a cycle set exists under the flags (EJS2/AR2: with every internal edge join outside R_2 / '
          'outside R_1 u down a(R_1))', flush=True)
    t0 = time.time()
    with Solver(name='cd19', bootstrap_with=C) as s:
        res = s.solve(); dt = time.time() - t0
        if not res:
            print(f'RESULT UNSAT {dt:.1f}s', flush=True); return
        M = set(l for l in s.get_model() if l > 0)
    Fv = [[byset[frozenset(p for p in ji if f[x][y][p] in M)] for y in range(n)] for x in range(n)]
    Sv = sorted(q for q in Q if S[q] in M)
    model = dict(sets=m['sets'], F=Fv, k=2, S=Sv, source=f'enc417 {path} {"+".join(flags)}')
    # brute-force replay (vrf416 / vrf405: independent stages, lines, edges)
    from vrf416 import check
    from vrf405 import load
    rep = check(model, Sv); L = load(model)
    Rb, a = L['R'], L['a']
    hu = lambda j: rep['HU1'] if j == 1 else rep['HU0']
    viol = []
    for t in flags:
        k = t[2:]
        if t[:2] == 'HU' and not hu(int(k)): viol.append(t)
        if t[:2] == 'EH' and any(h[y] >= 4 for y in Rb[int(k)]): viol.append(t)
        if t[:2] == 'AH' and any(h[a(x)] >= 4 for x in Rb[int(k)]): viol.append(t)
        if t[:2] == 'TK' and any(le[Fv[x][y]][x] for x in Rb[int(k)] for y in hi): viol.append(t)
        if t[:2] == 'TO' and top in Rb[int(k)]: viol.append(t)
    if 'EJS2' in flags and rep['EJ2_holds']: viol.append('EJS2')
    if 'AR2' in flags and rep['JA2_holds']: viol.append('AR2')
    if not rep['S_ok'] or not rep['monotone'] or not rep['lattice']: viol.append('S/mono/lattice')
    flatlow = lambda y: h[a(y)] <= 3
    if any(t[:2] == 'HA' for t in flags):
        d = int([t for t in flags if t[:2] == 'HA'][0][2:])
        if not all(flatlow(y) for y in Rb[1] if h[y] <= d): viol.append('HA')
    trs = {t for t in range(n) if h[t] == 1 and any(le[t][c] for c in Sv)}
    if 'TA' in flags and not all(flatlow(y) for y in Rb[1] if any(le[t][y] for t in trs)): viol.append('TA')
    if 'NA' in flags and not all(flatlow(y) for y in Rb[1] if not any(le[t][y] for t in trs)): viol.append('NA')
    def d2(j):
        T = min((z for z in range(n) if le[j][z] and le[Fv[bot][z]][z]), key=lambda z: h[z])
        assert all(le[T][z] for z in range(n) if le[j][z] and le[Fv[bot][z]][z])
        return T in Rb[1] or any(le[T][a(y)] for y in Rb[1])
    D2 = [d2(e['j']) for e in rep['edges']]
    def Tof(s0, j):
        pre = [z for z in range(n) if le[j][z] and le[Fv[s0][z]][z]]
        return next(z for z in pre if all(le[z][w] for w in pre))
    trs2 = {t for t in range(n) if h[t] == 1 and any(le[t][c] for c in Sv)}
    def d2x(kind, c, e, j):
        mm = meetof(c, e)
        if kind == 'D2T': T = Tof(bot, j); return any(le[T][a(y)] for y in Rb[1] if any(le[t][y] for t in trs2))
        if kind == 'D2M': T = Tof(bot, j); return any(le[T][a(y)] for y in Rb[1] if le[mm][y])
        if kind == 'D2S': T = Tof(mm, j); return any(le[T][a(y)] for y in Rb[1])
        if kind == 'D2MS': T = Tof(mm, j); return any(le[T][a(y)] for y in Rb[1] if le[mm][y])
        if kind == 'D2MST': T = Tof(mm, j); return any(le[T][a(y)] for y in Rb[1] if le[mm][y] and le[y][T])
    for kind in D2X:
        if any(d2x(kind, ed['c'], ed['e'], ed['j']) for ed in rep['edges']): viol.append(kind)
    if 'XFA' in flags and not any(h[t] == 1 and h[a(t)] >= 4 for t in Rb[1]): viol.append('XFA')
    JS = None
    for c in Sv:
        lc = L['lam'](c); JS = lc if JS is None else L['join'](JS, lc)
    if 'CGS' in flags and any(le[JS][a(y)] for y in Rb[2]): viol.append('CGS')
    if 'CGF' in flags and any(le[JS][a(y)] for y in Rb[1]): viol.append('CGF')
    if 'CGA' in flags and (any(le[JS][a(y)] for y in Rb[1]) or any(le[JS][a(a(z))] for z in Rb[1])): viol.append('CGA')
    if 'CGB' in flags and any(le[JS][a(y)] for y in range(n) if any(le[Fv[x][y]][x] for x in Rb[1])): viol.append('CGB')
    if any(t in flags for t in ('CWR', 'CWB', 'CWS', 'CWA', 'CWF', 'CWX', 'CWU', 'CWE', 'CWL', 'CWM')):
        sc2 = {c: e for (c, e), v_ in SCv.items() if v_ in M}
        sC = bot
        for c, e in sc2.items(): sC = byset[mask[sC] | mask[meetof(c, e)]]
        W = [z for z in Rb[1] if le[JS][a(z)] or le[JS][a(a(z))]]
        print(f'  witnesses W = {W}  s_C = {sC}', flush=True)
        named = {'CWR': [z for z in W if z in Sv], 'CWB': [z for z in W if any(le[z][c] for c in Sv)],
                 'CWS': [z for z in W if le[z][sC]], 'CWA': [z for z in W if any(le[c][a(z)] for c in Sv)],
                 'CWF': [z for z in W if any(le[c][a(z)] and c in Rb[1] for c in Sv)],
                 'CWX': [z for z in W if le[z][sC] and any(le[c][a(z)] for c in Sv)],
                 'CWL': [z for z in W if any(c in Rb[1] and le[L['lam'](c)][a(z)] for c in Sv)],
                 'CWM': [z for z in W if any(c in Rb[1] and le[c][a(z)] and le[meetof(p_, c)][z] and le[meetof(c, sc2[c])][z] for p_, c in sc2.items())],
                 'CWU': [z for z in W if any(le[c][z] for c in Sv)], 'CWE': [z for z in W if all(le[c][a(z)] for c in Sv)]}
        for t in ('CWR', 'CWB', 'CWS', 'CWA', 'CWF', 'CWX', 'CWU', 'CWE', 'CWL', 'CWM'):
            if t in flags and named[t]: viol.append(t)
    if any(t in flags for t in ('HJ2', 'HJF', 'HJA', 'HXd', 'HXc', 'HXb', 'HDA', 'HDF', 'HDR', 'HDM', 'HDC', 'HDI', 'HDX', 'HDU')):
        sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief428/probes')
        import vrf426w as vrf423w
        sc3 = {c: e for (c, e), v_ in SCv.items() if v_ in M}
        model['sigma'] = {str(c): e for c, e in sc3.items()}
        try:
            vr = vrf423w.check(model); vr.pop('HJ2w', None)
            print('  vrf423w:', {k_: vr[k_] for k_ in ('N', 'J', 'hJ', 'H', 'HJ2', 'HJA', 'HJF', 'CGS', 'CGA', 'lem')}, flush=True)
            for t in ('HJ2', 'HJF', 'HJA'):
                if t in flags and vr[t]: viol.append(t)
            for t in ('HXd', 'HXc', 'HXb'):
                if t in flags and vr[t]: viol.append(t)
            print('  vrf425w HDA/HDF/HDlem:', vr['HDA'], vr['HDF'], vr['HDlem'], flush=True)
            print('  vrf426w HDR/HDM/HDC/HDI/HDX/HDU:', vr['HDR'], vr['HDM'], vr['HDC'], vr['HDI'], vr['HDX'], vr['HDU'], flush=True)
            for t in ('HDA', 'HDF', 'HDR', 'HDM', 'HDC', 'HDI', 'HDX'):
                if t in flags and vr[t]: viol.append(t)
            if 'HDU' in flags and vr['HDU']: viol.append('HDU')
        except AssertionError as ex: viol.append('vrf423w:' + str(ex))

    if JSC:
        sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief428/probes')
        import lib428
        sig4 = {c: e for (c, e), v_ in SCv.items() if v_ in M}
        model['sigma'] = {str(c): e for c, e in sig4.items()}
        try:
            M4 = lib428.Mod(model); seq4 = lib428.cycle_seq(model, M4); C4 = lib428.Cycle(M4, seq4); r4 = C4.cols()
            print('  lib428 replay:', {k_: r4[k_] for k_ in ('JSA', 'JSAR', 'JSR', 'JSF', 'JSW', 'JSWR', 'JUN', 'JUNR', 'AUR', 'AUM', 'AUA', 'DIRU', 'JPA', 'JPF', 'JPW', 'HDX', 'CGS', 'PHI', 'Jtop', 'Ttop')},
                  'HU1', M4.HU1, 'N', C4.N, 'h(J)', M4.L.h[C4.Jc], 'H', M4.L.h[M4.L.top], 'T*', model['sets'][r4['Tstar']], flush=True)
            if not M4.HU1 and 'HU1' in flags: viol.append('lib428:HU1')
            if 'JTOP' in flags and not r4['Jtop']: viol.append('lib428:JTOP')
            for t_ in ('JSA', 'JSR', 'JSF', 'JUN', 'AUR', 'AUM', 'AUA', 'DIRU', 'JPA', 'JPF', 'JPW'):
                k4 = {'JSA': 'JSAR', 'JUN': 'JUNR'}.get(t_, t_)
                if t_ in flags and r4[k4]: viol.append('lib428:' + k4)
            if 'JSW' in flags and r4['JSWR']: viol.append('lib428:JSWR')
        except AssertionError as ex: viol.append('lib428:' + str(ex))
    if 'SC' in flags and not viol:
        succ2 = {c: e for (c, e), v_ in SCv.items() if v_ in M}
        atoms2 = [meetof(c, e) for c, e in succ2.items()]
        if 'EAF' in flags and all(t in Rb[1] for t in atoms2): viol.append('EAF')
    if 'EAB' in flags and all(t in Rb[1] for t in range(n) if h[t] == 1 and any(le[t][c] for c in Sv)): viol.append('EAB')
    if 'SRF' in flags and any(c in Rb[1] for c in Sv): viol.append('SRF')
    if 'ARF' in flags and all(c in Rb[1] for c in Sv): viol.append('ARF')
    if 'SC' in flags:
        succ = {c: e for (c, e), v_ in SCv.items() if v_ in M}
        if sorted(succ) != Sv or sorted(succ.values()) != Sv: viol.append('SC-perm')
        else:
            x = Sv[0]; seen = {x}
            while succ[x] not in seen: x = succ[x]; seen.add(x)
            if len(seen) != len(Sv): viol.append('SC-notsingle')
            if any(e not in L['E'][c] for c, e in succ.items()): viol.append('SC-nonedge')
    print('J_S', JS, 'h', h[JS] if JS is not None else None, flush=True)
    if 'HT2' in flags and any(D2): viol.append('HT2')
    if 'HT2A' in flags and all(D2): viol.append('HT2A')
    # stage exactness check: encoded r == brute-force R
    for j in range(1, J + 1):
        if {y for y in range(n) if r[j][y] in M} != Rb[j]: viol.append(f'r{j}!=R{j}')
    print(f'RESULT SAT {dt:.1f}s S={Sv} replay={"ok" if not viol else "FAIL " + str(viol)} '
          f'D2edges={sum(D2)}/{len(D2)} HU1={rep["HU1"]} R3tight={rep["R3_tight"]} aBot={rep["aBot"]} EJ2={rep["EJ2_holds"]} JA2={rep["JA2_holds"]}', flush=True)
    model['sigma'] = {str(c): e for (c, e), v_ in SCv.items() if v_ in M}
    try:
        sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief436/probes')
        import lib436, bank436
        r6 = lib436.analyse(model); o6 = bank436.hyps(r6)
        print('  lib436 replay:', {k_: r6[k_] for k_ in ('sigma_one_cycle', 'sigma_real_edges', 'Jtop', 'HU0', 'HU1', 'XE', 'u_in_R2', 'hu', 'hd', 'rows_d')},
              {k_: o6[k_] for k_ in ('two', 'd_edge_atom', 'XDR', 'XH2', 'HO2', 'HOW', 'HTU', 'HOT', 'HP2')}, flush=True)
    except Exception as ex:
        print('  lib436 replay error', ex, flush=True)
    if out: json.dump(model, open(out, 'w'))

if __name__ == '__main__':
    main()
