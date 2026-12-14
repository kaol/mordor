"""Brief run 44 sample scan (samples only: stored models, not a search). Counts, over stored models, nonzero
b-fixed points u (b u = u) of height <= k-1, and checks DPStage (every diagonal-prefixed t whose b-chain ends at bot
lies in R_{h t}) and the b-chain identity (TK_j <=> no y of height >= k+2 has b(y) in R_j).
  python3 bfix44.py FILE.json ..."""
import sys, json, collections
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss
C = collections.Counter()
for fn in sys.argv[1:]:
    M = json.load(open(fn)); Ms = M if isinstance(M, list) else [M]
    for m in Ms:
        if 'F' not in m or 'sets' not in m: continue
        k = m.get('k')
        if k is None: continue
        L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top
        def a(x):
            v = top
            while F[x][v] != v: v = F[x][v]
            return v
        def b(y):
            v = 0
            while F[v][y] != v: v = F[v][y]
            return v
        A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
        R = [{0}]
        for j in range(L.height + 2):
            D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
            R.append({w for w in range(n) if any(le[w][g] for g in gen)})
        C['models'] += 1
        low_bfix = [u for u in range(n) if u != 0 and B[u] == u and h[u] <= k - 1]
        if low_bfix: C['models with low nonzero b-fixed'] += 1
        for t in range(n):
            if not le[F[t][t]][t]: continue
            c = [t]
            while B[c[-1]] != c[-1]: c.append(B[c[-1]])
            if c[-1] == 0:
                C['DP chains to bot'] += 1
                if t not in R[h[t]]: C['DPStage FAILS'] += 1
        for j in range(k + 1):
            tk = not any(le[F[x][y]][x] for x in R[j] for y in range(n) if h[y] >= k + 2)
            tk2 = all(h[y] <= k + 1 for y in range(n) if B[y] in R[j])
            if tk != tk2: C['TK identity FAILS'] += 1
print(dict(C))
