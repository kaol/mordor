#!/usr/bin/env python3
"""brief401 rungs401.py: brute-force evaluation of the k = 2 ladder rungs (frontier §2b/§3 statements) on one model.

Independent of every tester: uses lat401.analyse (subset order on the masks, longest-chain heights, true landings) and
computes, from the definitions in docs/frontier.md §1:
  stages R_0..R_3 (R_{j+1} = down-closure of R_j u a(R_j) u b^{-1}(R_j)), a(bot), b(top), TK_j, HU_0, HU_1,
  the rows of L (height-2 q < lam_q) and their edge relation, cycles (successor-closed cores), cycle above an atom,
  bridges (F(bot,r) = bot, F(r,top) = top), full rows (F(r,top) = top), u = F(bot,top), traces c ^ u,
  J (join of the S-lines), T_joint, T_u, region HT / HT-up / HT above lines / above source lines at the trace atoms,
  HB, HO, JDu, Q_t, HeadGapQ, NextOutQ, J_t.
For every rung it prints  hyp=<bool> concl=<bool>  and REFUTED when the hypothesis holds and the conclusion fails.
S = the model's 'S' (the six cycle rows); 'cycle' rungs are read on S (a successor-closed set of rows of L).
usage: rungs401.py model.json [...]
"""
import json
import sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief401/probes')
from lat401 import analyse


def run(fn):
    m = json.load(open(fn)); r = analyse(m)
    n, le, h, F, jn, S = r['n'], r['le'], r['h'], r['F'], r['jn'], r['S']
    top, bot, k = r['top'], 0, 2
    J, u, L = r['J'], r['u'], r['lines']

    def least(P):
        lst = [x for x in P if all(le[x][y] for y in P)]
        assert len(lst) == 1
        return lst[0]

    def meet(a, b):
        return least_rev([x for x in range(n) if le[x][a] and le[x][b]])

    def least_rev(P):
        g = [x for x in P if all(le[y][x] for y in P)]
        assert len(g) == 1
        return g[0]

    def pref(t, T):
        return le[F[t][T]][T]

    def gfp(x):
        y = top
        while F[x][y] != y:
            y = F[x][y]
        return y

    def lfp(y):
        x = bot
        while F[x][y] != x:
            x = F[x][y]
        return x
    a = [gfp(x) for x in range(n)]; b = [lfp(y) for y in range(n)]
    R = [{bot}]
    for _ in range(3):
        gen = set(R[-1]) | {a[x] for x in R[-1]} | {y for y in range(n) if b[y] in R[-1]}
        R.append({z for z in range(n) if any(le[z][g] for g in gen)})
    high = [B for B in range(n) if h[B] >= k + 2]
    TK = {j: all(not le[F[x][y]][x] for x in R[j] for y in high) for j in (1, 2)}
    atomsL = [x for x in range(n) if h[x] == 1]
    HU0 = all(F[bot][B] != bot for B in high)
    HU1 = all(not le[F[s][B]][s] for s in [bot] + atomsL for B in high if le[s][B])
    # rows of L and edges
    def lam(q):
        d, i = top, 0
        while h[d] > k + 1:
            d = F[q][d]; i += 1
            if i > n + 2:
                return None
        return d
    rows = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    lamL = {q: lam(q) for q in rows}
    E = {c: [e for e in rows if e != c and le[e][lamL[c]] and lamL[e] != lamL[c]] for c in rows}

    def core(V):
        V = set(V)
        while True:
            T = {c for c in V if any(e in V for e in E[c])}
            if T == V:
                return V
            V = T
    cycleS = core(S) == set(S) and len(S) > 0
    cyc_above_atom = any(core([q for q in rows if le[t][q]]) for t in atomsL)
    bridges = [x for x in range(n) if F[bot][x] == bot and F[x][top] == top]
    full_R1 = [x for x in R[1] if F[x][top] == top]
    Sedges = [(c, e) for c in S for e in S if e in E[c]]
    trace = [(c, e, t) for (c, e) in Sedges for t in atomsL if le[t][c] and le[t][e] and le[t][u]]
    tatoms = sorted({t for (_, _, t) in trace})
    change = [(c, e) for (c, e) in Sedges if meet(meet(c, e), u) == bot]
    eatoms = tatoms
    Tj = least([T for T in range(n) if le[J][T] and all(pref(t, T) for t in tatoms)])
    Tu = least([T for T in range(n) if le[J][T] and le[F[u][T]][T]])

    def lpb(t, B):
        return least([T for T in range(n) if le[B][T] and pref(t, T)])

    def region_clean(c, e, t):
        U = lpb(t, jn[L[c]][L[e]])
        return all(not le[F[t][B]][t] for B in high if le[L[c]][B] and le[B][U])
    RHT = all(region_clean(*x) for x in trace)
    HTup = all(not le[F[t][B]][t] for t in tatoms for B in high if le[t][B])
    HTline = all(not le[F[t][B]][t] for t in tatoms for q in S if le[t][q] for B in high if le[L[q]][B])
    HTsrc = all(not le[F[t][B]][t] for (c, e, t) in trace for B in high if le[L[c]][B])
    HB = all(meet(e, F[bot][T]) != bot for (c, e) in Sedges for T in range(n) if le[jn[L[c]][L[e]]][T] and le[F[bot][T]][T])
    HO = all(le[e][jn[F[t][T]][t]] for (c, e, t) in trace for T in range(n) if le[jn[L[c]][L[e]]][T] and pref(t, T))

    def desc_from(t, T):
        ds = [T]
        while F[t][ds[-1]] != ds[-1]:
            ds.append(F[t][ds[-1]])
        return ds
    JDu = all(not le[F[t][B]][t] for t in tatoms for B in desc_from(t, Tj) if h[B] >= k + 2 and le[t][B])
    traces_span = least([x for x in range(n) if all(le[meet(c, u)][x] for c in S)]) == u
    line_bridge = any(le[br][L[c]] and L[c] == br for c in S for br in bridges)
    EJB = any(le[br][jn[L[c]][L[e]]] for (c, e) in Sedges for br in bridges)
    UJB = any(le[u][jn[L[c]][L[e]]] and any(le[br][jn[L[c]][L[e]]] for br in bridges) for (c, e) in Sedges)
    meetS = least_rev([x for x in range(n) if all(le[x][q] for q in S)])
    MFF = any(le[meetS][x] and le[F[meetS][x]][meetS] and F[x][top] == top for x in range(n))
    carried = [x for x in trace if any(e2 == x[0] and le[x[2]][p] for (p, e2) in Sedges)]
    heads = [x for x in trace if x not in carried]
    WPC = r['frame'] and all(region_clean(*x) for x in carried)
    TRw = (not change) and len(eatoms) <= 3 and cycleS and RHT
    Jt, Qt = r['Jt'], r['Qt']
    HGQ = {t: Qt[t] == top or all(not le[e][jn[F[t][Qt[t]]][t]] for (c, e, tt) in heads if tt == t) for t in eatoms}
    NOQ = {t: Qt[t] == top or all(le[e][jn[F[t2][Qt[t]]][t2]] for t2 in r['next'][t] for (c, e, tt) in carried if tt == t2)
           for t in eatoms}
    import itertools

    def je(j):
        # True iff every nonempty successor-closed set of rows of L has an internal edge whose line join is in R_j
        for msk in range(1, 1 << len(rows)):
            V = [rows[i] for i in range(len(rows)) if msk >> i & 1]
            if not all(any(e in V for e in E[c]) for c in V):
                continue
            if not any(jn[lamL[c]][lamL[e]] in R[j] for c in V for e in E[c] if e in V):
                return False, V
        return True, None
    JE = {j: je(j) for j in (1, 2, 3)}
    anycyc = bool(core(rows))
    world = (top not in R[3]) and all(h[z] <= 3 for z in R[3]) and not all(h[z] <= 2 for z in R[2])
    rungs = [
        ('EdgeJoinStage_1(2) (mutant): any cycle set has an internal edge join in R_1', anycyc, JE[1][0]),
        ('EdgeJoinStage_2(2) (lead, no world): any cycle set has an internal edge join in R_2', anycyc, JE[2][0]),
        ('EdgeJoinStage_2(2) under HU_1', anycyc and HU1, JE[2][0]),
        ('EdgeJoinStage_3(2) under HU_1', anycyc and HU1, JE[3][0]),
        ('StageC1+(2): TK_2 => no cycle', TK[2] and cycleS, False),
        ('TopStageK(2): TK_1 & top not in R_2 => no cycle', TK[1] and top not in R[2] and cycleS, False),
        ('TopBandK(2): HU_1 & top not in R_2 => no cycle', HU1 and top not in R[2] and cycleS, False),
        ('TopBandA(2): HU_1 & no full row in R_1 => no cycle', HU1 and not full_R1 and cycleS, False),
        ('TopBandW(2): HU_1 & top not in R_3 => no cycle', HU1 and top not in R[3] and cycleS, False),
        ('C1 in the world W(2)', world and cycleS, False),
        ('BridgeAny(2): HU_1 & no bridge => no cycle', HU1 and not bridges and cycleS, False),
        ('Bridge(2) at height 3: HU_1 & no bridge of h>=3 => no cycle', HU1 and not [x for x in bridges if h[x] >= 3] and cycleS, False),
        ('MeetFlatFull(2): HU_1 cycle => r flat over its meet and full', HU1 and cycleS, MFF),
        ('EdgeJoinBridge(2): HU_1 cycle => edge with a bridge below its join', HU1 and cycleS, EJB),
        ('UJB(2): HU_1 cycle => edge with u <= join and a bridge below', HU1 and cycleS, UJB),
        ('JoinTop(2): HU_1 cycle set => J = top', HU1 and cycleS, J == top),
        ('DualAB(2): HU_1 cycle => b top = top', HU1 and cycleS, b[top] == top),
        ('FullU(2): HU_1 cycle => F(u,top) = top', HU1 and cycleS, F[u][top] == top),
        ('ResLine(2): HU_1 cycle, u not flat => a cycle line is a bridge', HU1 and cycleS and F[bot][u] != bot, line_bridge),
        ('TraceFull(2): HU_1 cycle => traces span u', HU1 and cycleS, traces_span),
        ('TraceJoinTop(2): HU_0, no cycle above an atom, HT-up at trace atoms => J = top', HU0 and not cyc_above_atom and HTup and cycleS, J == top),
        ('TraceLineJoinTop(2): HU_0, acyclic above atoms, HT above lines of rows over t => J = top', HU0 and not cyc_above_atom and HTline and cycleS, J == top),
        ('TraceHingeJoinTop(2) (JTMn): HU_0, HT above source lines => J = top', HU0 and HTsrc and cycleS, J == top),
        ('RegionJoinTop(2) (JTMU): HU_0, region HT => J = top', HU0 and RHT and cycleS, J == top),
        ('RegionHubPrefixTop(2) (RHP): HU_0, region HT => T_u = top', HU0 and RHT and cycleS, Tu == top),
        ('JTMUB(2): HB, region HT => J = top', HB and RHT and cycleS, J == top),
        ('JDO(2): HU_0, HO, JDu => J = top', HU0 and HO and JDu and cycleS, J == top),
        ('TriangleRegion(2): change-free, <=3 atoms, region HT => J = top', TRw, J == top),
        ('JointPrefixTop in TriangleRegion world: T_joint = top', TRw, Tj == top),
        ('SomeHeadGapQ(2): W_PC => some atom Q_t = top or HeadGapQ', WPC, any(HGQ.values())),
        ('SomeNextOutQ(2): W_PC => some atom NextOutQ', WPC, any(NOQ.values())),
        ('SomeFull(2): W_PC => some J_t = J', WPC, any(Jt[t] == J for t in eatoms)),
        ('QE(2): W_PC => every J_t F_t-prefixed', WPC, all(pref(t, Jt[t]) for t in eatoms)),
    ]
    print(f'== {fn}: n={n} H={h[top]} a(bot)={a[bot]} b(top)={b[top]} top in R_1,R_2,R_3 = '
          f'{[top in R[j] for j in (1, 2, 3)]} TK_1={TK[1]} TK_2={TK[2]} HU_0={HU0} HU_1={HU1} rows of L={rows} S={S} '
          f'cycle(S)={cycleS} cycle above an atom={cyc_above_atom}')
    print(f'   J={J} T_joint={Tj} T_u={Tu} u={u} (h {h[u]}, flat {F[bot][u] == bot}) F(u,top)={F[u][top]} bridges={bridges} '
          f'full rows in R_1={full_R1} trace atoms={tatoms} change edges={change} region HT={RHT} HT-up={HTup} '
          f'HB={HB} HO={HO} JDu={JDu} W_PC={WPC}')
    for name, hyp, concl in rungs:
        print(f'   {"REFUTED " if hyp and not concl else "        "} {name}: hyp={hyp} concl={concl}')


if __name__ == '__main__':
    for fn in sys.argv[1:]:
        run(fn)
