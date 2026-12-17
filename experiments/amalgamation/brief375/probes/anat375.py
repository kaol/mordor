"""brief375 anat375.py — brute-force stage anatomy and bank replay (SAMPLES ONLY, never evidence).

Written from the statements (frontier §1), independent of ej5/rstages:
  a x = gfp of row x (descent from top), b y = lfp of column y (ascent from bot),
  R_0 = {bot}, R_{j+1} = down(R_j u a(R_j) u b^-1(R_j));
  lam_q = first element of height <= k+1 on (F q)^i top;
  cycle rows (NCCr) = height-k q != top with q < lam_q; edge c -> e iff e != c, e <= lam_c, lam_e != lam_c;
  a cycle exists iff the greatest successor-closed subset of the rows is nonempty.
For each model it prints the stage of top, the generator that puts top into its stage, every hypothesis flag
used by the brief's candidates, and the stage position of the cycle material.
  python3 anat375.py FILE.json [FILE.json ...]
"""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss


def analyse(sets, F, k, name=''):
    L = ss.Lat(sets); n = L.n; le = L.le; h = L.rank; top = L.top; bot = L.bot
    for x in range(n):
        for y in range(n):
            for x2 in range(n):
                if le[x][x2]:
                    assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'monotone'

    def a(x):
        v = top
        while F[x][v] != v: v = F[x][v]
        return v

    def b(y):
        v = bot
        while F[v][y] != v: v = F[v][y]
        return v
    A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
    R = [{z for z in range(n) if le[z][bot]}]
    gens = []
    while True:
        D = R[-1]
        g = {'R': set(D), 'a': {A[x] for x in D}, 'b': {y for y in range(n) if B[y] in D}}
        gens.append(g)
        nxt = {w for w in range(n) if any(le[w][u] for u in g['R'] | g['a'] | g['b'])}
        if nxt == D: break
        R.append(nxt)
    st = [next(j for j in range(len(R)) if z in R[j]) for z in range(n)]
    Rj = lambda j: R[min(j, len(R) - 1)]
    hi = lambda y: h[y] >= k + 2
    pre = lambda x, y: le[F[x][y]][x]
    HTat = lambda s, up: all(not pre(s, y) for y in range(n) if hi(y) and (not up or le[s][y]))
    HU = lambda j: all(HTat(s, True) for s in range(n) if h[s] <= j)
    HTj = lambda j: all(HTat(s, False) for s in range(n) if h[s] <= j)
    TK = lambda j: all(HTat(x, False) for x in Rj(j))
    AH = lambda j: all(h[A[x]] <= k + 1 for x in Rj(j))
    tight = lambda j, bound: all(h[z] <= bound for z in Rj(j))
    TA = lambda j: not any(F[r][top] == top for r in Rj(j))
    TH = lambda j: not any(F[r][top] == top and h[r] >= k for r in Rj(j))
    DF = all(not (h[r] >= i and le[r][F[r][r]]) for i in range(1, k) for r in Rj(i))

    def lam(q):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[q][u]
        return None
    rows = [q for q in range(n) if h[q] == k and q != top and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    edge = lambda c, e: c != e and le[e][lam(c)] and lam(e) != lam(c)
    S = set(rows)
    while True:
        T = {c for c in S if any(edge(c, e) for e in S)}
        if T == S: break
        S = T
    Xs = [q for q in rows if q in Rj(k) and lam(q) not in Rj(k)]
    S2 = set(Xs)
    while True:
        T = {c for c in S2 if any(edge(c, e) for e in S2)}
        if T == S2: break
        S2 = T
    out = dict(name=name, n=n, H=L.height, st_top=st[top], nstages=len(R) - 1)
    out['Rsizes'] = [len(r) for r in R]
    out['maxh'] = [max(h[z] for z in r) for r in R]
    j = st[top] - 1
    if j >= 0:
        g = gens[j]
        out['top_entry'] = dict(
            via_a=[(r, h[r], st[r], F[bot][r]) for r in sorted(R[j]) if A[r] == top],
            via_b=(B[top] in R[j], B[top], h[B[top]]))
    # first high element in the stages and how it enters
    fh = min(st[z] for z in range(n) if hi(z))
    out['first_high_stage'] = fh
    if fh > 0:
        g = gens[fh - 1]
        newhi = sorted(z for z in R[fh] if hi(z) and st[z] == fh)
        maxnew = [z for z in newhi if not any(le[z][w] and w != z for w in newhi)]
        out['high_entry'] = [(z, h[z], 'a' if z in g['a'] else ('b' if z in g['b'] else 'down'),
                              [r for r in sorted(R[fh - 1]) if A[r] == z][:6], B[z]) for z in maxnew]
    out['flags'] = dict(HU1=HU(k - 1), HT1=HTj(k - 1), TK0=TK(0), TK1=TK(k - 1), TKk=TK(k), AHkm1=AH(k - 1), AHk=AH(k),
                        TA_km1=TA(k - 1), TH_km1=TH(k - 1), Rk_le_k1=tight(k, k + 1), Rk1_tight=tight(k + 1, k + 1),
                        Rk1_le_k2=tight(k + 1, k + 2), Rk_not_tight=not tight(k, k), DF=DF, abot=A[bot],
                        top_in_Rkm1=top in Rj(k - 1), top_in_Rk=top in Rj(k), top_in_Rk1=top in Rj(k + 1))
    out['cycle_rows'] = sorted(S); out['exit_cycle'] = sorted(S2)
    out['rows_stage'] = {q: (st[q], lam(q), h[lam(q)], st[lam(q)], A[q], h[A[q]], st[A[q]]) for q in sorted(S)}
    return out


if __name__ == '__main__':
    for fn in sys.argv[1:]:
        M = json.load(open(fn)); Ms = M if isinstance(M, list) else [M]
        for i, m in enumerate(Ms):
            r = analyse(m['sets'], m['F'], m['k'], fn.split('/')[-1] + (f'[{i}]' if len(Ms) > 1 else ''))
            for key, val in r.items(): print(f'  {key}: {val}')
            print(flush=True)


def cycle_detail(sets, F, k, Z):
    """Per-row detail of a given cycle Z (list of rows in edge order)."""
    L = ss.Lat(sets); n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join; mt = L.meet

    def lam(q):
        u = top
        for i in range(n + 2):
            if h[u] <= k + 1: return u, i
            u = F[q][u]
    m = len(Z); rows = []
    for i, c in enumerate(Z):
        l, idx = lam(c); e = Z[(i + 1) % m]; le_, ie = lam(e)
        rows.append(dict(c=c, lam=l, idx=idx, F_bot_lam=F[0][l], F_lam_top=F[l][top], F_c_top=F[c][top], F_bot_c=F[0][c],
                         em=mt[c][e], F_bot_em=F[0][mt[c][e]], J=jn[l][le_], hJ=h[jn[l][le_]]))
    return rows
