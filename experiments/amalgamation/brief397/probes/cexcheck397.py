#!/usr/bin/env python3
"""brief397 cexcheck397.py: independent brute force on a model JSON (keys sets, F, k, S), written from the statements.

No import of lat395 / tight_probe / separator_stages: the order is subset order of the integer masks in `sets`.
Checks: the masks form a lattice (every pair has a unique least upper bound and greatest lower bound), F is monotone
in both arguments, then computes heights (longest chain from bottom), landings lam_q (first point of height <= k+1 on
(F q)^i top), S-edges, min1, change-freeness (c meet e meet u != bot), edge atoms, J, u, trace-meet edges (carried /
head), J_t, Q_t (meet of all F_t-prefixed T >= J_t), hingeTop, region HT, outputs, next atoms; then evaluates

  frame      : min1, change-free, <= 3 edge atoms, J != top, S rows of height k with q < lam_q
  WinOutQ(t) : t's carried outputs at every F_t-prefixed T >= lam_a v lam_j, next atom's carried output at J (if J is
               F_t'-prefixed)  ==>  HeadGapQ(t)
  HGQnxt(t)  : region HT at t's and the next atom's carried edges  ==>  HeadGapQ(t)
  W_PC       : region HT at every carried edge (hypothesis world of PlaneCapE / OneHead / SomeNextOutQ)
  OneHead    : W_PC and region HT at >= 1 head (hypothesis of OneHead(2): its models are refutations since J != top)
  QJ(t)      : Q_t in {J, top}
  NextOutQ(t): Q_t != top ==> next atom's carried output at Q_t
  SomeNextOutQ / SomeQJP : some edge atom t has NextOutQ(t) / (Q_t = top or (Q_t = J and F(t', J) <= J))
  RunJoinEq  : J_t = J at every edge atom;  PlaneCapQ: Q_t != top ==> capped, every edge atom;
  FJ(t)      : J F_t-prefixed ==> F(t,J) v t v Pi below a point of height <= k+1
  PlaneCapE  : some edge atom t with height(F(t,Q_t) v t v Pi) <= k+1 (Pi = join of edge atoms)

usage: cexcheck397.py model.json [model.json ...]
"""
import json
import sys


def analyse(m, name):
    sets, F, k, S = m['sets'], m['F'], m['k'], sorted(m['S'])
    n = len(sets)
    le = [[(sets[i] & ~sets[j]) == 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j and le[i][j] and le[j][i]:
                raise SystemExit(f'{name}: duplicate element {i} {j}')
    bots = [i for i in range(n) if all(le[i][j] for j in range(n))]
    tops = [i for i in range(n) if all(le[j][i] for j in range(n))]
    assert len(bots) == 1 and len(tops) == 1, 'no bottom/top'
    bot, top = bots[0], tops[0]

    def lub(i, j):
        ub = [x for x in range(n) if le[i][x] and le[j][x]]
        least = [x for x in ub if all(le[x][y] for y in ub)]
        assert len(least) == 1, ('no join', i, j)
        return least[0]

    def glb(i, j):
        lb = [x for x in range(n) if le[x][i] and le[x][j]]
        great = [x for x in lb if all(le[y][x] for y in lb)]
        assert len(great) == 1, ('no meet', i, j)
        return great[0]

    jn = [[lub(i, j) for j in range(n)] for i in range(n)]
    mt = [[glb(i, j) for j in range(n)] for i in range(n)]
    for x in range(n):
        for y in range(n):
            for x2 in range(n):
                if le[x][x2]:
                    assert le[F[x][y]][F[x2][y]], ('F not monotone in arg 1', x, x2, y)
                    assert le[F[y][x]][F[y][x2]], ('F not monotone in arg 2', y, x, x2)
    # heights: longest chain from bottom (strict order)
    order = sorted(range(n), key=lambda i: bin(sets[i]).count('1'))
    h = [0] * n
    for i in order:
        h[i] = max([h[j] + 1 for j in range(n) if j != i and le[j][i]], default=0)

    def joinall(xs):
        r = bot
        for x in xs:
            r = jn[r][x]
        return r

    def meetall(xs):
        r = top
        for x in xs:
            r = mt[r][x]
        return r

    def lam(q):
        d, seen = top, 0
        while h[d] > k + 1:
            d = F[q][d]; seen += 1
            assert seen <= n + 1, 'descent does not reach height k+1'
        return d

    L = {q: lam(q) for q in S}
    for q in S:
        assert h[q] == k and le[q][L[q]] and q != L[q], ('row', q)
    edges = [(c, e) for c in S for e in S if e != c and le[e][L[c]] and L[e] != L[c]]
    u = F[bot][top]
    atoms = [x for x in range(n) if h[x] == 1]
    min1 = all(sum(1 for (c, e) in edges if c == q) == 1 and any(e == q for (c, e) in edges) for q in S)
    change = [(c, e) for (c, e) in edges if mt[mt[c][e]][u] == bot]
    trace = [(c, e, t) for (c, e) in edges for t in atoms if le[t][c] and le[t][e] and le[t][u]]
    eatoms = sorted({t for (_, _, t) in trace})
    J = joinall(L.values())
    Pi = joinall(eatoms)
    carried = [(c, e, t) for (c, e, t) in trace if any(e2 == c and le[t][p] for (p, e2) in edges)]
    heads = [x for x in trace if x not in carried]
    frame = min1 and not change and len(eatoms) <= 3 and J != top

    def pref(t, T):
        return le[F[t][T]][T]

    def lpb(t, B):     # least F_t-prefixed point above B (meet of all of them; prefixed points are meet-closed)
        P = [T for T in range(n) if le[B][T] and pref(t, T)]
        r = meetall(P)
        assert pref(t, r) and le[B][r]
        return r

    def hingetop(t, L0, L1):
        return lpb(t, jn[L0][L1])

    def region_ht(c, e, t):
        U = hingetop(t, L[c], L[e])
        return all(not le[F[t][B]][t] for B in range(n) if h[B] > k + 1 and le[L[c]][B] and le[B][U])

    def out_at(c, e, t, T):
        return le[e][jn[F[t][T]][t]]

    def out_all(c, e, t):
        return all(out_at(c, e, t, T) for T in range(n) if le[jn[L[c]][L[e]]][T] and pref(t, T))

    Jt = {t: joinall(L[q] for q in S if le[t][q]) for t in eatoms}
    Qt = {t: lpb(t, Jt[t]) for t in eatoms}
    car_of = {t: [x for x in carried if x[2] == t] for t in eatoms}
    head_of = {t: [x for x in heads if x[2] == t] for t in eatoms}

    def nxt(t):        # next atoms: atoms != t of a head edge leaving the target of t's carried edge
        return sorted({t2 for (c, e, _) in car_of[t] for (c2, e2, t2) in trace if c2 == e and t2 != t})

    def hgq(t):        # HeadGapQ(t): Q_t != top ==> no head target of t below F(t,Q_t) v t
        return Qt[t] == top or all(not le[e][jn[F[t][Qt[t]]][t]] for (c, e, _) in head_of[t])

    def nextoutq(t):
        return Qt[t] == top or all(out_at(c, e, t2, Qt[t]) for t2 in nxt(t) for (c, e, _) in car_of[t2])

    def qjp(t):
        return Qt[t] == top or (Qt[t] == J and all(pref(t2, J) for t2 in nxt(t)))

    wpc = all(region_ht(*x) for x in carried)
    clean_heads = [x for x in heads if region_ht(*x)]
    clean_carried = [x for x in carried if region_ht(*x)]
    res = dict(n=n, H=max(h), J=J, top=top, u=u, frame=frame, min1=min1, change=change, edge_atoms=eatoms,
               W_PC=wpc, clean_heads=clean_heads, clean_carried=clean_carried)
    per = {}
    for t in eatoms:
        win_in = all(out_all(*x) for x in car_of[t]) and all(out_at(c, e, t2, J) for t2 in nxt(t) for (c, e, _) in car_of[t2] if pref(t2, J))
        nx_in = all(region_ht(*x) for x in car_of[t]) and all(region_ht(*x) for t2 in nxt(t) for x in car_of[t2])
        per[t] = dict(next=nxt(t), Q=Qt[t], hQ=h[Qt[t]], QJ=Qt[t] in (J, top), HGQ=hgq(t), WinOutQ_in=win_in,
                      HGQnxt_in=nx_in, NextOutQ=nextoutq(t), QJP=qjp(t),
                      capped=h[jn[jn[F[t][Qt[t]]][t]][Pi]] <= k + 1, Jt=Jt[t],
                      FJ=(not pref(t, J)) or any(h[y] <= k + 1 and le[jn[jn[F[t][J]][t]][Pi]][y] for y in range(n)))
    res['per_atom'] = per
    res['WinOutQ_fails'] = [t for t in eatoms if per[t]['WinOutQ_in'] and not per[t]['HGQ']]
    res['HGQnxt_fails'] = [t for t in eatoms if per[t]['HGQnxt_in'] and not per[t]['HGQ']]
    res['HGQ_fails'] = [t for t in eatoms if not per[t]['HGQ']]
    res['QJ_fails'] = [t for t in eatoms if not per[t]['QJ']]
    res['RunJoinEq_fails'] = [t for t in eatoms if Jt[t] != J]
    res['PlaneCapQ_fails'] = [t for t in eatoms if Qt[t] != top and not per[t]['capped']]
    res['FJ_fails'] = [t for t in eatoms if not per[t]['FJ']]
    res['SomeNextOutQ'] = any(per[t]['NextOutQ'] for t in eatoms)
    res['SomeQJP'] = any(per[t]['QJP'] for t in eatoms)
    res['PlaneCapE'] = any(per[t]['capped'] for t in eatoms)
    res['OneHead_hyp'] = frame and wpc and len(clean_heads) >= 1
    return res


if __name__ == '__main__':
    for fn in sys.argv[1:]:
        m = json.load(open(fn))
        r = analyse(m, fn)
        print(f'== {fn}: n={r["n"]} H={r["H"]} J={r["J"]} top={r["top"]} frame={r["frame"]} edge atoms={r["edge_atoms"]} '
              f'W_PC={r["W_PC"]} clean carried={r["clean_carried"]} clean heads={r["clean_heads"]}')
        for t, d in r['per_atom'].items():
            print(f'   atom {t}: {d}')
        print(f'   WinOutQ fails at {r["WinOutQ_fails"]}; HGQnxt fails at {r["HGQnxt_fails"]}; HeadGapQ fails at '
              f'{r["HGQ_fails"]}; QJ fails at {r["QJ_fails"]}; SomeNextOutQ={r["SomeNextOutQ"]} SomeQJP={r["SomeQJP"]} '
              f'PlaneCapE={r["PlaneCapE"]} OneHead hypothesis model={r["OneHead_hyp"]}')
        print(f'   RunJoinEq fails at {r["RunJoinEq_fails"]}; PlaneCapQ fails at {r["PlaneCapQ_fails"]}; FJ fails at {r["FJ_fails"]}')
