#!/usr/bin/env python3
"""brief401 jebank401.py: brute-force EdgeJoinStage_j(k) on stored models (bank/*.json and any given files).

Independent of the testers and of lat401: subset order on the masks, heights = longest chain from the bottom,
a x = gfp of F(x,-) from top, b y = lfp of F(-,y) from bottom, R_0 = {bot}, R_{j+1} = down(R_j u a(R_j) u b^-1(R_j)).
Rows of L: height-k q with landing lam_q (first point of height <= k+1 on (F q)^i top) and q < lam_q.
Edge c -> e: e != c, e <= lam_c, lam_e != lam_c.  A model is a CYCLE MODEL when the rows carry a nonempty
successor-closed set.  EdgeJoinStage_j: every nonempty successor-closed set V of rows has an internal edge c -> e
(c, e in V) with lam_c v lam_e in R_j.  It is decided exactly: the greatest successor-closed subset of the rows
whose internal edges all have joins outside R_j is computed by deleting the "good" pairs: V fails EdgeJoinStage_j iff
V is successor-closed and contains no good internal edge, i.e. V is an independent set of good pairs that is
successor-closed in the bad-edge graph; we enumerate subsets when there are <= 16 rows, else report 'skip'.
Also reports HU_0, HU_1, TK_2, top in R_3 and R_3 tight (the world W(2) first two clauses).
A model file may hold a dict or a list of dicts with keys sets, F, k (k defaults to 2).
usage: [FORCEK=2] jebank401.py FILE... | jebank401.py --bank   (FORCEK overrides the stored k)
"""
import glob
import json
import sys


def analyse(sets, F, k):
    n = len(sets)
    le = [[(sets[i] & sets[j]) == sets[i] for j in range(n)] for i in range(n)]
    order = sorted(range(n), key=lambda i: bin(sets[i]).count('1'))
    h = [0] * n
    for j in order:
        h[j] = max([h[i] + 1 for i in range(n) if le[i][j] and i != j] or [0])
    bot = next(i for i in range(n) if all(le[i][j] for j in range(n)))
    top = next(i for i in range(n) if all(le[j][i] for j in range(n)))

    def jn(x, y):
        ubs = [z for z in range(n) if le[x][z] and le[y][z]]
        return next(z for z in ubs if all(le[z][w] for w in ubs))

    def a(x):
        y = top
        for _ in range(n + 2):
            if F[x][y] == y:
                return y
            y = F[x][y]
        raise ValueError('a')

    def b(y):
        x = bot
        for _ in range(n + 2):
            if F[x][y] == x:
                return x
            x = F[x][y]
        raise ValueError('b')
    A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
    R = [{w for w in range(n) if le[w][bot]}]
    for _ in range(3):
        D = R[-1]; gen = D | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
        R.append({w for w in range(n) if any(le[w][g] for g in gen)})

    def lam(q):
        d = top
        for _ in range(n + 2):
            if h[d] <= k + 1:
                return d
            d = F[q][d]
        return None
    rows = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    L = {q: lam(q) for q in rows}
    E = {c: [e for e in rows if e != c and le[e][L[c]] and L[e] != L[c]] for c in rows}

    def core(V):
        V = set(V)
        while True:
            T = {c for c in V if any(e in V for e in E[c])}
            if T == V:
                return V
            V = T
    cyc = bool(core(rows))
    high = [y for y in range(n) if h[y] >= k + 2]
    HU = [all(not le[F[s][y]][s] for s in range(n) if h[s] <= j for y in high if le[s][y]) for j in (0, 1)]
    TK2 = all(not le[F[x][y]][x] for x in R[2] for y in high)
    res = dict(n=n, rows=len(rows), cycle=cyc, HU0=HU[0], HU1=HU[1], TK2=TK2, top_in_R3=top in R[3],
               R3_tight=all(h[w] <= 3 for w in R[3]))
    for j in (1, 2, 3):
        if not cyc:
            res[f'JE{j}'] = 'n/a'; continue
        if len(rows) > 16:
            res[f'JE{j}'] = 'skip'; continue
        bad = None
        for msk in range(1, 1 << len(rows)):
            V = [rows[i] for i in range(len(rows)) if msk >> i & 1]
            if not all(any(e in V for e in E[c]) for c in V):
                continue
            if not any(jn(L[c], L[e]) in R[j] for c in V for e in E[c] if e in V):
                bad = V; break
        res[f'JE{j}'] = 'holds' if bad is None else f'FAILS on {bad}'
    return res


def models(fn):
    m = json.load(open(fn))
    ms = m if isinstance(m, list) else [m]
    for x in ms:
        if isinstance(x, dict) and 'sets' in x and 'F' in x:
            yield x


if __name__ == '__main__':
    files = sorted(glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json')) if sys.argv[1:] == ['--bank'] else sys.argv[1:]
    tally = {}
    for fn in files:
        if fn.endswith('index.json'):
            continue
        for i, x in enumerate(models(fn)):
            try:
                r = analyse(x['sets'], x['F'], int(__import__('os').environ.get('FORCEK', x.get('k', 2))))
            except Exception as ex:
                print(fn, i, 'ERROR', ex); continue
            key = tuple((kk, r[kk] if not str(r[kk]).startswith('FAILS') else 'FAILS') for kk in ('cycle', 'HU1', 'JE1', 'JE2', 'JE3'))
            tally[key] = tally.get(key, 0) + 1
            if r['cycle'] or len(files) < 20:
                print(fn.split('/')[-1], i, r)
    print('TALLY')
    for kk, v in sorted(tally.items(), key=str):
        print('  ', v, dict(kk))
