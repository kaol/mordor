#!/usr/bin/env python3
"""brief415 desc415.py = direct414 desc414b.py + columns NLR, NLRz, NLRm, NLRe (LowReach family, see lr415.py and
brief415/brief.md): SAT = an element z with J !<= z that contains an atom of F#(bot,y) for every high y <= J and is closed
under the low-item step (NLR: some T in [lam_p v lam_c, J] with F#(t,T) <= T; NLRz: with z ^ F#(t,T) <= T; NLRm: no item
step, deliberately false mutant) and the descent step (q <= z, d_i(q) <= J => d_{i+1}(q) <= z). NLRe: the EY form
(for every high y <= J some atom a <= F#(bot,y) and a closed z_y >= a with J !<= z_y; steps as NLR).
Old docstring: direct414 desc414.py (copy of direct413 desc413b.py: columns NEF, NAF; §34.3z⁴¹⁴ adds world flags HOat, HOna, HOnb,
HOco, HOinc that impose the hinge outputs (every F_t-prefixed T >= lam_p v lam_e) only at items placed relative to the
selected failing row c: t <= c / t !<= c / edge adjacent to c (c in {p,e}, e -> c or c -> p) / not adjacent / c in {p,e}).
Original docstring: the F#-encoding (fourth lineage; written from the statements, shares no code with ej*, cc*,
enc410/enc411/enc412). Fixed lattice from a JSON 'sets' file that is a closure system (intersection-closed, top = the
full ground set); k = 2.

Why it is exact (the F# normal form, brief412 brief.md section "Lead"): for a cycle set S with descents
d_0 = top > d_1 > ... > d_m = lam_q (q in S), let F#(x,y) = meet{ d_{i+1}(q) : q in S, i < m_q, x <= q, y <= d_i(q) }
(top if empty). F# is monotone, F <= F# pointwise, F# has the same S-descents (rows of S are pairwise incomparable),
and HU_0, HO, HOtop are preserved upward while the failures of AllLow, PJ, EdgeCross, RowCross are preserved too (they
read only the descents, or get worse as F grows). So each of these statements fails for some monotone F iff it fails
for some F#, i.e. for some choice of S-descents. The solver chooses only the descents; F# at bot and at the atoms is
computed bitwise (meet = intersection in a closure system).

Encoding in words.
  For every height-2 q: reach(q,w) (w on q's descent from top), nx(q,w,v) <=> w reached, h(w) >= 4 and the next point
  is v < w (exactly one; strictly decreasing); reach(q,top); reach(q,w) <=> some reached high w0 > w has nx(q,w0,w).
  Land(q,l) <=> reach(q,l), h(l) <= 3 (the line; exactly one). Row(q) <=> q < lam_q. Edge E(c,e) <=> Row(c), Row(e),
  e != c, e <= lam_c, lam_e != lam_c. S: s(q) => Row(q) and an S-successor; S nonempty. J one-hot = join of the lines.
  F# bits: kill(q,w,u) <=> s(q), w reached high, u not in nx(q,w); K(q,y,u) <=> some w >= y has kill(q,w,u)
  (recursion over upper covers); G(x,y,u) <=> no S-row q >= x has K(q,y,u)  (u in F#(x,y)), for x = bot and atoms.
  pre(x,T) <=> F#(x,T) <= T. Outputs c <= F#(t,T) v t: bitwise (u in c\\t => G(t,T,u)) when the family is
  union-closed; otherwise through the one-hot value of F#(t,T) and the join table.
World flags: HU0 (no high B with F#(bot,B) = bot), HOd (outputs only at T = a descent point >= lam_p v lam_c of an
  S-row q >= t; such T are F_t-prefixed automatically), HO (outputs at every F_t-prefixed T >= lam_p v lam_c, every item
  p -> c inside S with lam_c !<= lam_p and atom t <= p ^ c), HOtop (mutant: outputs only at T = top), CLOSED, JNT
  (J != top).
Columns (SAT refutes): NLOWA (an item with no F_t-prefixed T in [lam_p v lam_c, J]: HingeAllLow), NPJ (F(bot,J) !<= J:
  HingePJ), NLP (NLOWA or NPJ: the payoff pair of le_bJ_of_hingeOut_closed), NEC (an item where neither p nor c has a
  descent step w0 -> w with lam_p v lam_c <= w0, w <= J: EdgeCross), NRC (no S-row has a step w0 -> w with J <= w0,
  w <= J: RowCross), NDC (NEC or NRC), NECJ (statement mutant: an item where neither p nor c steps from above J to
  below J), NAP (no hinge-item atom t has F(t,J) <= J: AtomPJ), NEP (NEC or NAP: DescLow = EdgeCross and AtomPJ),
  NRF (some S-row c such that every y <= J of height >= 4 has an atom a <= F#(bot,y) = meet_t F#(t,y) with a !<= c:
  RowFloor(2)), NONE (vacuity).
Usage: desc412.py LATTICE.json FLAGS COLUMN [OUT.json] [FIXDESC.json]
  FIXDESC: a model file whose S-descents are imposed (replay/self-test mode).
On SAT: builds F# as a full table by brute force from the descents (independent of the clauses) and replays every
flag and column with lm412/dd412."""
import json, sys, time, itertools
sys.path.insert(0, __file__.rsplit('/', 1)[0] + '/../../brief412/probes'); sys.path.insert(0, __file__.rsplit('/', 1)[0])
from pysat.formula import IDPool
from pysat.solvers import Cadical153

def hor(M, csel, flags):
    """brute force (§34.3z⁴¹⁴): for some selected row c, the restricted outputs hold (every F_t-prefixed T >= lam_p v lam_e
    at the items of S placed relative to c as the flag says). True when no restricted flag is set."""
    rf = [f for f in ('HOat', 'HOna', 'HOnb', 'HOco', 'HOinc') if f in flags]
    if not rf: return list(csel) or [None]
    rf = rf[0]; Lt = M.L
    def keep(p, e, t, c):
        adj = c in (p, e) or M.edge(e, c) or M.edge(c, p)
        return {'HOat': Lt.le[t][c], 'HOna': not Lt.le[t][c], 'HOnb': adj, 'HOco': c not in (p, e) and not adj, 'HOinc': c in (p, e)}[rf]
    return [c for c in csel if all(M.HO_item(p, e, t) for (p, e, t, U) in M.items() if keep(p, e, t, c))]

def edgefloor_bad(M, adj=False):
    """brute force (§34.3z⁴¹³): rows c of S with no edge join y = lam_a v lam_b (a -> b in S, h(y) >= 4) such that
    every atom below every F(t,y) (t atoms) lies below c."""
    Lt = M.L; bad = []
    ys = {Lt.JN[M.lam(a)][M.lam(b)] for a in M.S for b in M.S if M.edge(a, b)}
    for c in M.S:
        if adj: ys = {Lt.JN[M.lam(a)][M.lam(b)] for a in M.S for b in M.S if M.edge(a, b) and (c in (a, b) or M.edge(b, c) or M.edge(c, a))}
        if not any(Lt.h[y] >= 4 and all(Lt.le[a][c] for a in Lt.atoms if all(Lt.le[a][M.F[t][y]] for t in Lt.atoms)) for y in ys):
            bad.append(c)
    return bad

def hod(M, descs):
    """brute force: outputs at every descent point w (h >= 4) of every S-row q >= t with lam_p v lam_c <= w."""
    Lt = M.L
    for (p, c, t, U) in M.items():
        A = Lt.JN[M.lam(p)][M.lam(c)]
        for q in M.S:
            if not Lt.le[t][q]: continue
            for w in descs[q][:-1]:
                if Lt.le[A][w] and not M.out(c, t, w): return False
    return True

def htf(rec):
    """brute force: HT at every edge-meet atom at every high B >= t (m415, from the statement)."""
    import m415
    M = m415.Model(rec); L = M.L
    eat = {t for (p, c) in M.edges() for t in L.atoms_below(L.M[p][c])}
    return all(not L.le[M.F[t][B]][t] for t in eat for B in range(L.n) if L.h[B] >= 4 and L.le[t][B])

def holh(rec):
    """brute force: HO at every low item / at every high item (low w.r.t. F# of the S-descents, lr415)."""
    import lr415, m415
    M = m415.Model(rec); R = lr415.LR(M)
    return dict(low=all(M.ho_item(*it) for it in R.items if R.low[it]), high=all(M.ho_item(*it) for it in R.items if not R.low[it]),
                nlow=sum(R.low.values()), nitems=len(R.items), ho_fail=M.ho_fails())

def lrcheck(rec):
    """brute force (brief415 lr415.py on m415, independent of the clauses): every z of L tested from the statement."""
    import lr415, m415
    R = lr415.LR(m415.Model(rec))
    return dict(NLR=R.violators('low'), NLRz=R.violators('z'), NLRm=R.violators('none'), EY=R.ey(), NRH=R.violators_ht('low'), HTJfail=lr415.world_htj(R))

def main():
    lat, flags, col = sys.argv[1], set(sys.argv[2].split(',')) - {''}, sys.argv[3]
    out = sys.argv[4] if len(sys.argv) > 4 and sys.argv[4] != '-' else None
    fixf = sys.argv[5] if len(sys.argv) > 5 else None
    m = json.load(open(lat)); m = m[0] if isinstance(m, list) else m
    sets = m['sets']; n = len(sets); idx = {x: i for i, x in enumerate(sets)}
    full = 0
    for x in sets: full |= x
    assert all((a & b) in idx for a in sets for b in sets), 'not intersection-closed'
    assert full in idx
    unionc = all((a | b) in idx for a in sets for b in sets)
    U = [u for u in range(full.bit_length()) if full >> u & 1]
    le = [[(sets[i] & ~sets[j]) == 0 for j in range(n)] for i in range(n)]
    lt = lambda a, b: le[a][b] and a != b
    order = sorted(range(n), key=lambda i: bin(sets[i]).count('1'))
    h = [0] * n
    for i in order:
        for j in order:
            if lt(j, i): h[i] = max(h[i], h[j] + 1)
    bot, top = idx[min(sets, key=lambda x: bin(x).count('1'))], idx[full]
    def lub(i, j):
        r = full
        for k in range(n):
            if le[i][k] and le[j][k]: r &= sets[k]
        return idx[r]
    JN = [[lub(i, j) for j in range(n)] for i in range(n)]
    cov_up = [[j for j in range(n) if lt(i, j) and not any(lt(i, k) and lt(k, j) for k in range(n))] for i in range(n)]
    cov_dn = [[i for i in range(n) if j in cov_up[i]] for j in range(n)]
    atoms = [t for t in range(n) if h[t] == 1]
    cand = [q for q in range(n) if h[q] == 2]
    high = [w for w in range(n) if h[w] >= 4]
    low = [w for w in range(n) if h[w] <= 3]
    X = [bot] + atoms
    print(f'# desc412 {lat} n={n} H={h[top]} |U|={len(U)} union-closed={unionc} flags={sorted(flags)} column={col}', flush=True)
    meaning = {'NLOWA': 'refutes HingeAllLow(2)', 'NPJ': 'refutes HingePJ(2)', 'NLP': 'refutes HingeAllLow(2) and HingePJ(2) jointly',
               'NEC': 'refutes EdgeCross(2)', 'NRC': 'refutes RowCross(2)', 'NDC': 'refutes DescCross(2) = EdgeCross and RowCross',
               'NECJ': 'refutes the mutant EdgeCrossJ', 'NAP': 'refutes AtomPJ(2)', 'NEP': 'refutes DescLow(2) = EdgeCross and AtomPJ', 'NAF': 'refutes AdjFloor(2): some S-row c has no floor witness among the joins of edges a -> b of S with c in {a, b}, b -> c or c -> a', 'NEF': 'refutes EdgeFloor(2): some S-row has no floor witness among the edge joins lam_a v lam_b of S', 'NRF': 'refutes RowFloor(2) (hence, with HU_0, the PHub route is not forced)', 'NONE': '= the world has a model (vacuity check)', 'NLR': 'refutes LowReach(2) (ALL form)', 'NLRz': 'refutes JointReach(2) (ALL form, z-relative prefixedness)', 'NLRm': 'refutes the deliberately false mutant (no item step)', 'NLRe': 'refutes LowReach-EY(2)', 'NRH': 'refutes ReachHT(2)'}[col]
    print(f'# quantifier: exists S-descents (hence F#, equivalently some monotone F) and S; SAT {meaning}', flush=True)
    pool = IDPool(); V = lambda *a: pool.id(a)
    cl = []; add = cl.append
    def iff_or(g, lits):
        add([-g] + list(lits))
        for l in lits: add([g, -l])
    def iff_and(g, lits):
        add([g] + [-l for l in lits])
        for l in lits: add([-g, l])
    reach = lambda q, w: V('reach', q, w)
    nx = lambda q, w, v: V('nx', q, w, v)
    Land = lambda q, l: V('land', q, l)
    for q in cand:
        add([reach(q, top)])
        for w in high:
            outs = [nx(q, w, v) for v in range(n) if lt(v, w)]
            add([-reach(q, w)] + outs)
            for a, b in itertools.combinations(outs, 2): add([-a, -b])
            for o in outs: add([-o, reach(q, w)])
        for w in range(n):
            if w == top: continue
            iff_or(reach(q, w), [nx(q, w0, w) for w0 in high if lt(w, w0)])
        for l in low: iff_and(Land(q, l), [reach(q, l)])
    Row = lambda q: V('row', q)
    for q in cand: iff_or(Row(q), [Land(q, l) for l in low if lt(q, l)])
    E = lambda c, e: V('E', c, e)
    for c in cand:
        for e in cand:
            if c == e: continue
            gs = []
            for l in low:
                if le[e][l]:
                    g = V('Eg', c, e, l); iff_and(g, [Land(c, l), -Land(e, l)]); gs.append(g)
            a = V('Ea', c, e); iff_or(a, gs); iff_and(E(c, e), [Row(c), Row(e), a])
    s = lambda q: V('s', q)
    for q in cand:
        add([-s(q), Row(q)])
        sc = []
        for e in cand:
            if e != q:
                g = V('succ', q, e); iff_and(g, [s(e), E(q, e)]); sc.append(g)
        add([-s(q)] + sc)
    add([s(q) for q in cand])
    if 'CLOSED' in flags:
        for c in cand:
            pr = []
            for p in cand:
                if p != c:
                    g = V('pred', p, c); iff_and(g, [s(p), E(p, c)]); pr.append(g)
            add([-s(c)] + pr)
    j = lambda z: V('j', z)
    add([j(z) for z in range(n)])
    for a, b in itertools.combinations(range(n), 2): add([-j(a), -j(b)])
    for z in range(n):
        for c in cand:
            for l in low:
                if not le[l][z]: add([-j(z), -s(c), -Land(c, l)])
        for w in cov_dn[z]:
            wit = []
            for c in cand:
                for l in low:
                    if not le[l][w]:
                        g = V('jw', z, w, c, l); iff_and(g, [s(c), Land(c, l)]); wit.append(g)
            add([-j(z)] + wit)
    if 'JNT' in flags: add([-j(top)])
    if 'JCO' in flags:   # brief415: J is a coatom (h(J) = H - 1)
        for z_ in range(n):
            if h[z_] != h[top] - 1: add([-j(z_)])
    LT = lambda q, T: V('LT', q, T)
    for q in cand:
        for T in range(n): iff_or(LT(q, T), [Land(q, l) for l in low if le[l][T]])
    TleJ = lambda T: V('TleJ', T)
    for T in range(n): iff_or(TleJ(T), [j(z) for z in range(n) if le[T][z]])
    JgeT = lambda T: V('JgeT', T)   # J <= T
    for T in range(n): iff_or(JgeT(T), [j(z) for z in range(n) if le[z][T]])
    NL = lambda p, c: V('NL', p, c)
    for p in cand:
        for c in cand:
            if p == c: continue
            gs = []
            for l0 in low:
                for l1 in low:
                    if not le[l1][l0]:
                        g = V('nlg', p, c, l0, l1); iff_and(g, [Land(p, l0), Land(c, l1)]); gs.append(g)
            iff_or(NL(p, c), gs)
    # F# bits
    nb = lambda q, w, u: V('nb', q, w, u)
    for q in cand:
        for w in high:
            for u in U:
                iff_or(nb(q, w, u), [nx(q, w, v) for v in range(n) if lt(v, w) and not (sets[v] >> u & 1)])
    kill = lambda q, w, u: V('kill', q, w, u)
    for q in cand:
        for w in high:
            for u in U: iff_and(kill(q, w, u), [s(q), nb(q, w, u)])
    K = lambda q, y, u: V('K', q, y, u)
    for q in cand:
        for y in sorted(range(n), key=lambda i: -h[i]):
            for u in U:
                lits = ([kill(q, y, u)] if h[y] >= 4 else []) + [K(q, y2, u) for y2 in cov_up[y]]
                iff_or(K(q, y, u), lits)
    G = lambda x, y, u: V('G', x, y, u)
    for x in X:
        for y in range(n):
            for u in U:
                ks = [K(q, y, u) for q in cand if le[x][q]]
                # G <=> not OR ks
                add([G(x, y, u)] + ks)
                for k_ in ks: add([-G(x, y, u), -k_])
    pre = lambda x, T: V('pre', x, T)
    for x in X:
        for T in range(n):
            iff_and(pre(x, T), [-G(x, T, u) for u in U if not (sets[T] >> u & 1)])
    val = lambda x, y, v: V('val', x, y, v)
    def outlits_clauses(head, t, T, c):
        """clauses: head => c <= F#(t,T) v t."""
        if unionc:
            for u in U:
                if (sets[c] >> u & 1) and not (sets[t] >> u & 1): add(head + [G(t, T, u)])
        else:
            for v in range(n):
                vv = V('valdef', t, T, v)
            add(head + [val(t, T, v) for v in range(n) if le[c][JN[v][t]]])
    if not unionc:
        for t in atoms:
            for T in range(n):
                for v in range(n):
                    for u in U:
                        add([-val(t, T, v), G(t, T, u) if (sets[v] >> u & 1) else -G(t, T, u)])
                    add([val(t, T, v)] + [(-G(t, T, u) if (sets[v] >> u & 1) else G(t, T, u)) for u in U])
    items = [(p, c, t) for p in cand for c in cand if p != c for t in atoms if le[t][p] and le[t][c]]
    itemhead = lambda p, c: [-s(p), -s(c), -E(p, c), -NL(p, c)]
    if 'HU0' in flags:
        for B in high: add([G(bot, B, u) for u in U])
    if 'HO' in flags or 'HOtop' in flags:
        for (p, c, t) in items:
            for T in range(n):
                if 'HO' not in flags and T != top: continue
                outlits_clauses(itemhead(p, c) + [-LT(p, T), -LT(c, T), -pre(t, T)], t, T, c)
    if 'HOlow' in flags or 'HOhigh' in flags:   # brief415: outputs only at the low (resp. high) items; low(p,c,t) <=> some T
        # in [lam_p v lam_c, J] has F#(t,T) <= T
        for (p, c, t) in items:
            lw = V('lowit', p, c, t); gs = []
            for T in range(n):
                g = V('lowg', p, c, t, T); iff_and(g, [LT(p, T), LT(c, T), TleJ(T), pre(t, T)]); gs.append(g)
            iff_or(lw, gs)
            gate = [-lw] if 'HOlow' in flags else [lw]
            for T in range(n):
                outlits_clauses(itemhead(p, c) + gate + [-LT(p, T), -LT(c, T), -pre(t, T)], t, T, c)
    if 'HTJ' in flags or 'HTF' in flags:   # brief415: HT at every edge-meet atom t (t <= p ^ c, p -> c inside S) at every
        # high B >= t (HTF) or only at high B with t <= B <= J (HTJ): F#(t,B) !<= t
        for (p, c, t) in items:
            for B in high:
                if not le[t][B]: continue
                add([-s(p), -s(c), -E(p, c)] + ([-TleJ(B)] if 'HTJ' in flags else []) + [G(t, B, u) for u in U if not (sets[t] >> u & 1)])
    if 'OAF' in flags:   # §34.3z⁴¹⁴ OAF as acyclicity: for every atom s, the S-edges among rows >= s admit a strictly
        # increasing rank in 1..K (K = number of candidate rows >= s); a closed sub-cycle over s exists iff a directed cycle does.
        for sa in atoms:
            up = [q for q in cand if le[sa][q]]; K = len(up)
            if K < 2: continue
            ge = lambda q, i: V('oafge', sa, q, i)
            for q in up:
                add([ge(q, 1)])
                for i in range(1, K): add([-ge(q, i + 1), ge(q, i)])
            for p_ in up:
                for q in up:
                    if p_ == q: continue
                    act = [-s(p_), -s(q), -E(p_, q)]
                    add(act + [-ge(p_, K)])
                    for i in range(1, K): add(act + [-ge(p_, i), ge(q, i + 1)])
    RFL = [f for f in ('HOat', 'HOna', 'HOnb', 'HOco', 'HOinc') if f in flags]
    assert len(RFL) <= 1 and (not RFL or col in ('NEF', 'NAF')), 'one restricted-HO flag, with NEF or NAF'
    if RFL:   # §34.3z⁴¹⁴ outputs only at items placed relative to the selected row c (efsel(c))
        rf = RFL[0]
        def adj2(p, e, c):
            key = ('adj2', p, e, c)
            g = V(*key)
            if key not in adjdone:
                adjdone.add(key); iff_or(g, [E(e, c), E(c, p)])
            return g
        adjdone = set()
        for (p, e, t) in items:
            for c in cand:
                if rf == 'HOat' and not le[t][c]: continue
                if rf == 'HOna' and le[t][c]: continue
                if rf == 'HOinc' and c not in (p, e): continue
                extra = [-V('efsel', c)]
                if rf == 'HOnb' and c not in (p, e): extra.append(-adj2(p, e, c))
                if rf == 'HOco':
                    if c in (p, e): continue
                    extra.append(adj2(p, e, c))
                for T in range(n):
                    outlits_clauses(itemhead(p, e) + extra + [-LT(p, T), -LT(e, T), -pre(t, T)], t, T, e)
    if 'HOd' in flags:   # outputs only at the descent points w >= lam_p v lam_c (h >= 4) of the S-rows q >= t
        for (p, c, t) in items:
            for q in cand:
                if not le[t][q]: continue
                for w in high:
                    outlits_clauses(itemhead(p, c) + [-s(q), -reach(q, w), -LT(p, w), -LT(c, w)], t, w, c)
    Bq = lambda q, w0: V('Bq', q, w0)
    if col in ('NEC', 'NRC', 'NDC', 'NECJ', 'NEP'):
        for q in cand:
            for w0 in high:
                gs = []
                for w in range(n):
                    if lt(w, w0):
                        g = V('Bg', q, w0, w); iff_and(g, [nx(q, w0, w), TleJ(w)]); gs.append(g)
                iff_or(Bq(q, w0), gs)
    g1, g2 = V('g1'), V('g2')
    if col in ('NLOWA', 'NEC', 'NECJ'): add([g1])
    if col in ('NPJ', 'NRC', 'NAP', 'NRF', 'NEF', 'NAF', 'NLR', 'NLRz', 'NLRm', 'NLRe', 'NRH'): add([g2])
    if col in ('NLP', 'NDC', 'NEP'): add([g1, g2])
    if col in ('NLOWA', 'NLP'):
        sels = []
        for (p, c, t) in items:
            g = V('sel', p, c, t); sels.append(g)
            for l in itemhead(p, c): add([-g, -l])
            for T in range(n): add([-g, -LT(p, T), -LT(c, T), -TleJ(T), -pre(t, T)])
        add([-g1] + sels)
    if col in ('NPJ', 'NLP'):
        for z in range(n): add([-g2, -j(z), -pre(bot, z)])
    if col == 'NRF':   # some S-row c: every y <= J of height >= 4 has an atom a <= F#(bot,y) with a !<= c
        rsel = []
        for c in cand:
            g = V('rfsel', c); rsel.append(g); add([-g, s(c)])
            for y in high:
                add([-g, -TleJ(y)] + [V('ain', a, y) for a in atoms if not le[a][c]])
        add([-g2] + rsel)
        for a in atoms:
            for y in high:
                for u in U:
                    if sets[a] >> u & 1: add([-V('ain', a, y), G(bot, y, u)])
    if col in ('NEF', 'NAF'):   # §34.3z⁴¹³: some S-row c such that every edge join y = lam_a v lam_b (a -> b in S, h(y) >= 4)
        # has an atom a' <= F#(bot,y) with a' !<= c (F#(bot,y) = meet of F#(t,y) over atoms, as in NRF)
        rsel = []
        for c in cand:
            g = V('efsel', c); rsel.append(g); add([-g, s(c)])
            for a_ in cand:
                for b_ in cand:
                    if a_ == b_: continue
                    for l1 in low:
                        for l2 in low:
                            y = JN[l1][l2]
                            if h[y] < 4: continue
                            ad = [] if col == 'NEF' or c in (a_, b_) else [-V('adj', a_, b_, c)]
                            add([-g, -s(a_), -s(b_), -E(a_, b_), -Land(a_, l1), -Land(b_, l2)] + ad + [V('ain', a, y) for a in atoms if not le[a][c]])
        add([-g2] + rsel)
        if col == 'NAF':   # adj(a,b,c) <=> E(b,c) or E(c,a)  (only the direction adj -> is needed for refutation soundness; full iff kept)
            for a_ in cand:
                for b_ in cand:
                    for c in cand:
                        if a_ != b_ and c not in (a_, b_): iff_or(V('adj', a_, b_, c), [E(b_, c) if b_ != c else -E(b_, b_), E(c, a_) if c != a_ else -E(a_, a_)])
        for a in atoms:
            for y in high:
                for u in U:
                    if sets[a] >> u & 1: add([-V('ain', a, y), G(bot, y, u)])

    if col in ('NLR', 'NLRz', 'NLRm', 'NLRe', 'NRH'):   # brief415 LowReach family
        def zblock(tag, ystart):
            zv = lambda e: V('zv', tag, e)
            add([zv(e) for e in range(n)])
            for a_, b_ in itertools.combinations(range(n), 2): add([-zv(a_), -zv(b_)])
            ZLE = lambda x: V('ZLE', tag, x)
            for x in range(n): iff_or(ZLE(x), [zv(e) for e in range(n) if le[x][e]])
            zb = lambda u: V('zb', tag, u)
            for u in U: iff_or(zb(u), [zv(e) for e in range(n) if sets[e] >> u & 1])
            for z_ in range(n):   # J !<= z
                for e in range(n):
                    if le[z_][e]: add([-g2, -j(z_), -zv(e)])
            if col == 'NRH':   # (a) at bot and at every edge-meet atom t <= z: z ^ F#(s,B) !<= s for high B in [s, J]
                ea = lambda t: V('ea', t)
                for t in atoms:
                    iff_or(ea(t), [V('eag', p, c, t) for (p, c, t2) in items if t2 == t])
                for (p, c, t) in items: iff_and(V('eag', p, c, t), [s(p), s(c), E(p, c)])
                for s0 in [bot] + atoms:
                    for B in high:
                        if not le[s0][B]: continue
                        ms = []
                        for u in U:
                            if not (sets[s0] >> u & 1):
                                mm = V('mh', tag, s0, B, u); ms.append(mm); add([-mm, zb(u)]); add([-mm, G(s0, B, u)])
                        guard = [-g2, -TleJ(B)] + ([] if s0 == bot else [-ea(s0), -ZLE(s0)])
                        add(guard + ms)
            elif ystart is None:   # (i) ALL form: z contains an atom of F#(bot,y) for every high y <= J
                for y in high:
                    ws = []
                    for a in atoms:
                        w = V('zw', tag, a, y); ws.append(w); add([-w, ZLE(a)])
                        for u in U:
                            if sets[a] >> u & 1: add([-w, G(bot, y, u)])
                    add([-g2, -TleJ(y)] + ws)
            else:
                ya = ystart
                add([-g2, ZLE(ya)])
            if col != 'NLRm':   # (ii) item step
                for (p, c, t) in items:
                    for T in range(n):
                        if col == 'NLRz':
                            pz = V('prez', tag, t, T)
                            ms = []
                            for u in U:
                                if not (sets[T] >> u & 1):
                                    mm = V('mz', tag, t, T, u); ms.append(mm); add([-mm, zb(u)]); add([-mm, G(t, T, u)])
                            add([pz] + ms)
                            prel = pz
                        else:
                            prel = pre(t, T)
                        add([-g2] + itemhead(p, c) + [-LT(p, T), -LT(c, T), -TleJ(T), -prel, -ZLE(t), ZLE(c)])
            for q in cand:   # (iii) descent step below J
                for w in high:
                    for v in range(n):
                        if lt(v, w): add([-g2, -s(q), -nx(q, w, v), -TleJ(w), -ZLE(q), ZLE(v)])
        if col != 'NLRe':
            zblock('A', None)
        else:   # EY negation: for every high y <= J an atom a_y <= F#(bot,y) and a closed z_y >= a_y with J !<= z_y
            for y in high:
                ay = lambda a: V('ay', y, a)
                add([-g2, -TleJ(y)] + [ay(a) for a in atoms])
                for a in atoms:
                    for u in U:
                        if sets[a] >> u & 1: add([-ay(a), G(bot, y, u)])
            # one z per (y, a) pair would be large; use one z per y with z >= a_y
            for y in high:
                tag = ('y', y)
                zv = lambda e: V('zv', tag, e)
                ZLE = lambda x: V('ZLE', tag, x)
                act = V('yact', y); iff_and(act, [g2, TleJ(y)])
                add([-act] + [zv(e) for e in range(n)])
                for a_, b_ in itertools.combinations(range(n), 2): add([-zv(a_), -zv(b_)])
                for x in range(n): iff_or(ZLE(x), [zv(e) for e in range(n) if le[x][e]])
                for a in atoms: add([-act, -V('ay', y, a), ZLE(a)])
                for z_ in range(n):
                    for e in range(n):
                        if le[z_][e]: add([-act, -j(z_), -zv(e)])
                for (p, c, t) in items:
                    for T in range(n):
                        add([-act] + itemhead(p, c) + [-LT(p, T), -LT(c, T), -TleJ(T), -pre(t, T), -ZLE(t), ZLE(c)])
                for q in cand:
                    for w in high:
                        for v in range(n):
                            if lt(v, w): add([-act, -s(q), -nx(q, w, v), -TleJ(w), -ZLE(q), ZLE(v)])
    if col in ('NAP', 'NEP'):
        for (p, c, t) in items:
            for z in range(n): add([-g2] + itemhead(p, c) + [-j(z), -pre(t, z)])
    if col in ('NEC', 'NDC', 'NECJ', 'NEP'):
        sels = []
        for (p, c, t) in items:
            g = V('sel', p, c, t); sels.append(g)
            for l in itemhead(p, c): add([-g, -l])
            for q in (p, c):
                for w0 in high:
                    if col == 'NECJ': add([-g, -JgeT(w0), -Bq(q, w0)])
                    else: add([-g, -LT(p, w0), -LT(c, w0), -Bq(q, w0)])
        add([-g1] + sels)
    if col in ('NRC', 'NDC'):
        for q in cand:
            for w0 in high: add([-g2, -s(q), -JgeT(w0), -Bq(q, w0)])
    if fixf:
        fm = json.load(open(fixf)); fm = fm[0] if isinstance(fm, list) else fm
        assert fm['sets'] == sets
        for q in fm['S']:
            add([s(q)])
            w = top
            while h[w] >= 4:
                w2 = fm['F'][q][w]; add([nx(q, w, w2)]); w = w2
        for q in cand:
            if q not in fm['S']: add([-s(q)])
    print(f'# vars={pool.top} clauses={len(cl)}', flush=True)
    t0 = time.time()
    sol = Cadical153(bootstrap_with=cl)
    ok = sol.solve(); dt = time.time() - t0
    if not ok:
        print(f'RESULT UNSAT ({col}, flags {sorted(flags)}) {dt:.1f}s', flush=True); return
    md = set(l for l in sol.get_model() if l > 0)
    S = [q for q in cand if s(q) in md]
    csel = [q for q in cand if V('efsel', q) in md]
    descs = {}
    for q in S:
        ch = [top]
        while h[ch[-1]] >= 4:
            ch.append(next(v for v in range(n) if lt(v, ch[-1]) and nx(q, ch[-1], v) in md))
        descs[q] = ch
    # F# by brute force from the descents (independent of the clauses)
    fixed = [(q, ch[i], ch[i + 1]) for q, ch in descs.items() for i in range(len(ch) - 1)]
    F = [[top] * n for _ in range(n)]
    for x in range(n):
        for y in range(n):
            r = full
            for (q, d, w) in fixed:
                if le[x][q] and le[y][d]: r &= sets[w]
            F[x][y] = idx[r]
    mono = all(le[F[x][y]][F[x2][y]] for x in range(n) for x2 in cov_up[x] for y in range(n)) and \
        all(le[F[x][y]][F[x][y2]] for y in range(n) for y2 in cov_up[y] for x in range(n))
    rec = dict(sets=sets, F=F, k=2, S=S, descents=descs, source=f'brief412 desc412 {lat} {sorted(flags)} {col}')
    import lm412, dd412
    M = lm412.Mod(rec)
    sameD = all(dd412.desc(M, q) == descs[q] for q in S)
    J = M.J()
    rep = dict(mono=mono, sameD=sameD, cyc=M.cycle_ok(), closed=M.closed(), J=J, Jtop=(J == M.L.top), HU0=M.HU0(),
               HO=M.HO(), HOtop=dd412.HOtop(M), AllLow=M.AllLow(), PJ=M.PJ(), JOut=M.JOut(), EC_bad=dd412.edgecross_bad(M),
               RC=dd412.rowcross(M), AP=dd412.atompj(M), RF_bad=dd412.rowfloor_bad(M), EF_bad=edgefloor_bad(M), AF_bad=edgefloor_bad(M, adj=True), PHub_bad=dd412.phub_bad(M), ECJ_bad=dd412.edgecross_bad(M, J_only=True), OAF=M.OAF(), BJ=M.BJ(),
               dist=M.L.distributive() if n <= 60 else None, LR=lrcheck(rec), HOlh=holh(rec), HTF=htf(rec), HOd=hod(M, descs), csel=csel, HOr=hor(M, csel, flags))
    print(f'RESULT SAT ({col}, flags {sorted(flags)}) {dt:.1f}s S={S} descents={descs} replay={rep}', flush=True)
    okr = mono and sameD and rep['cyc'] and (('HU0' not in flags) or rep['HU0']) and (('HO' not in flags) or rep['HO']) and \
        (('HOtop' not in flags) or rep['HOtop']) and (('HOd' not in flags) or rep['HOd']) and bool(rep['HOr']) and (('OAF' not in flags) or rep['OAF']) and (('CLOSED' not in flags) or rep['closed']) and (('JNT' not in flags) or not rep['Jtop']) and (('JCO' not in flags) or M.L.h[J] == M.L.h[M.L.top] - 1) and (('HOlow' not in flags) or rep['HOlh']['low']) and (('HOhigh' not in flags) or rep['HOlh']['high']) and (('HTJ' not in flags) or not rep['LR']['HTJfail']) and (('HTF' not in flags) or rep['HTF'])
    colok = {'NLOWA': not rep['AllLow'], 'NPJ': not rep['PJ'], 'NLP': (not rep['AllLow']) or (not rep['PJ']),
             'NEC': bool(rep['EC_bad']), 'NRC': not rep['RC'], 'NDC': bool(rep['EC_bad']) or not rep['RC'],
             'NECJ': bool(rep['ECJ_bad']), 'NAP': not rep['AP'], 'NEP': bool(rep['EC_bad']) or not rep['AP'], 'NRF': bool(rep['RF_bad']), 'NEF': bool(set(rep['EF_bad']) & set(rep['HOr'])) if RFL else bool(rep['EF_bad']), 'NAF': bool(set(rep['AF_bad']) & set(rep['HOr'])) if RFL else bool(rep['AF_bad']), 'NONE': True, 'NLR': bool(rep['LR']['NLR']), 'NLRz': bool(rep['LR']['NLRz']), 'NLRm': bool(rep['LR']['NLRm']), 'NLRe': rep['LR']['EY'] is None, 'NRH': bool(rep['LR']['NRH'])}[col]
    print('REPLAY', 'OK' if (okr and colok) else 'MISMATCH', flush=True)
    if out: json.dump(rec, open(out, 'w'))

if __name__ == '__main__':
    main()
