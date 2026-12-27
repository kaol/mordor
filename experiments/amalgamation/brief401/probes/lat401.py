#!/usr/bin/env python3
"""brief401 lat401.py: independent brute-force checker for SomeFull(2) / QE(2) on a model JSON (keys sets, F, k, S).

Written from the statements of the brief (no import of lat395, tight_probe, cexcheck397 or any tester).
Order = subset order of the integer masks in `sets`.  Checks lattice + monotone F, then computes
  heights (longest chain from bottom), landings lam_q (first point of height <= k+1 on (F q)^i top),
  S-edges (e != c, e <= lam_c, lam_e != lam_c), min1, change-free, edge atoms, J, u = F(bot, top),
  trace-meet edges (c,e,t), carried / head, J_t (join of lines of S-rows above t), Q_t (least F_t-prefixed point >= J_t),
  hingeTop(t, L0, L1) (least F_t-prefixed point >= L0 v L1), region HT pins per trace-meet edge,
  the triangle labelling (next atom of t = atom of the S-edge leaving the target of t's carried edge),
and evaluates
  frame       : min1, change-free, <= 3 edge atoms, J != top, rows of height k with q < lam_q
  W_PC        : frame + region HT at every carried edge
  SomeFull    : some edge atom t has J_t = J
  QE(t)       : F(t, J_t) <= J_t
  HT sets     : which atoms' carried edges are clean (own / next / prev)
usage: lat401.py model.json [...]   (prints one block per model; exit code 0)
"""
import json
import sys


def analyse(m):
    sets, F, k, S = m['sets'], m['F'], m['k'], sorted(m['S'])
    if isinstance(F, str):
        F = json.loads(F)
    n = len(sets)
    le = [[(sets[i] & ~sets[j]) == 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            assert not (i != j and le[i][j] and le[j][i]), 'duplicate element'
    bot = [i for i in range(n) if all(le[i][j] for j in range(n))]
    top = [i for i in range(n) if all(le[j][i] for j in range(n))]
    assert len(bot) == 1 and len(top) == 1
    bot, top = bot[0], top[0]

    def lub(i, j):
        ub = [x for x in range(n) if le[i][x] and le[j][x]]
        least = [x for x in ub if all(le[x][y] for y in ub)]
        assert len(least) == 1, ('no join', i, j)
        return least[0]

    jn = [[lub(i, j) for j in range(n)] for i in range(n)]
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n):
                    assert le[F[x][y]][F[x2][y]], ('F not monotone in arg 1', x, x2, y)
                    assert le[F[y][x]][F[y][x2]], ('F not monotone in arg 2', y, x, x2)
    # heights by longest chain (recursive with memo)
    h = [None] * n

    def H(x):
        if h[x] is None:
            below = [y for y in range(n) if y != x and le[y][x]]
            h[x] = 0 if not below else 1 + max(H(y) for y in below)
        return h[x]
    for x in range(n):
        H(x)

    def J_(xs):
        r = bot
        for x in xs:
            r = jn[r][x]
        return r

    def lam(q):
        d, s = top, 0
        while h[d] > k + 1:
            d = F[q][d]
            s += 1
            if s > n + 2:
                return None
        return d
    L = {q: lam(q) for q in S}
    rows_ok = all(L[q] is not None and h[q] == k and le[q][L[q]] and L[q] != q for q in S)
    edges = [(c, e) for c in S for e in S if e != c and L[e] is not None and L[c] is not None
             and le[e][L[c]] and L[e] != L[c]]
    u = F[bot][top]
    atoms = [x for x in range(n) if h[x] == 1]

    def mt(a, b):
        lb = [x for x in range(n) if le[x][a] and le[x][b]]
        g = [x for x in lb if all(le[y][x] for y in lb)]
        return g[0]
    min1 = all(sum(1 for (c, e) in edges if c == q) == 1 and any(e == q for (c, e) in edges) for q in S)
    change = [(c, e) for (c, e) in edges if mt(mt(c, e), u) == bot]
    trace = [(c, e, t) for (c, e) in edges for t in atoms if le[t][c] and le[t][e] and le[t][u]]
    eatoms = sorted({t for (_, _, t) in trace})
    J = J_(L[q] for q in S)
    carried = [(c, e, t) for (c, e, t) in trace if any(e2 == c and le[t][p] for (p, e2) in edges)]
    heads = [x for x in trace if x not in carried]
    frame = rows_ok and min1 and not change and len(eatoms) <= 3 and J != top

    def pref(t, T):
        return le[F[t][T]][T]

    def lpb(t, B):
        P = [T for T in range(n) if le[B][T] and pref(t, T)]
        least = [x for x in P if all(le[x][y] for y in P)]
        assert len(least) == 1
        return least[0]

    def pins(c, e, t):
        U = lpb(t, jn[L[c]][L[e]])
        return [B for B in range(n) if h[B] >= k + 2 and le[L[c]][B] and le[B][U] and le[F[t][B]][t]]
    pin = {x: pins(*x) for x in trace}
    Jt = {t: J_(L[q] for q in S if le[t][q]) for t in eatoms}
    Qt = {t: lpb(t, Jt[t]) for t in eatoms}
    car_of = {t: [x for x in carried if x[2] == t] for t in eatoms}

    def nxt(t):
        return sorted({t2 for (c, e, _) in car_of[t] for (c2, e2, t2) in trace if c2 == e and t2 != t})
    nx = {t: nxt(t) for t in eatoms}
    pv = {t: sorted(s for s in eatoms if t in nx[s]) for t in eatoms}
    clean = {t: all(not pin[x] for x in car_of[t]) for t in eatoms}
    wpc = frame and all(clean[t] for t in eatoms)
    QE = {t: pref(t, Jt[t]) for t in eatoms}
    res = dict(n=n, Hmax=max(h), top=top, J=J, hJ=h[J], u=u, hu=h[u], frame=frame, rows_ok=rows_ok, min1=min1,
               change=change, edge_atoms=eatoms, W_PC=wpc, lines=L, carried=carried, heads=heads,
               pins={f'{c}->{e}@{t}': pin[(c, e, t)] for (c, e, t) in trace},
               Jt=Jt, hJt={t: h[Jt[t]] for t in eatoms}, Qt=Qt, next=nx, prev=pv, clean=clean, QE=QE,
               SomeFull=any(Jt[t] == J for t in eatoms), h=h, le=le, jn=jn, F=F, S=S)
    # QE variants: atoms t where QE fails though HT holds at own / next / prev / others' carried edges
    res['QE_fail'] = [t for t in eatoms if not QE[t]]
    res['QE_fail_ownclean'] = [t for t in eatoms if not QE[t] and clean[t]]
    res['QE_fail_nextclean'] = [t for t in eatoms if not QE[t] and all(clean[s] for s in nx[t])]
    res['QE_fail_prevclean'] = [t for t in eatoms if not QE[t] and all(clean[s] for s in pv[t])]
    res['QE_fail_othclean'] = [t for t in eatoms if not QE[t] and all(clean[s] for s in eatoms if s != t)]
    return res


def show(fn):
    m = json.load(open(fn))
    r = analyse(m)
    print(f"== {fn}: n={r['n']} H={r['Hmax']} J={r['J']} (h {r['hJ']}) top={r['top']} u={r['u']} (h {r['hu']}) "
          f"frame={r['frame']} W_PC={r['W_PC']} edge atoms={r['edge_atoms']}")
    print(f"   lines={r['lines']} carried={r['carried']} heads={r['heads']}")
    print(f"   pins={r['pins']}")
    print(f"   J_t={r['Jt']} h(J_t)={r['hJt']} Q_t={r['Qt']} next={r['next']} clean={r['clean']}")
    print(f"   SomeFull={r['SomeFull']} QE={r['QE']} QE_fail={r['QE_fail']} own-clean={r['QE_fail_ownclean']} "
          f"next-clean={r['QE_fail_nextclean']} prev-clean={r['QE_fail_prevclean']} oth-clean={r['QE_fail_othclean']}")
    return r


if __name__ == '__main__':
    for fn in sys.argv[1:]:
        show(fn)
