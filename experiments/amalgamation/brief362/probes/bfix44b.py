"""List stored models with a nonzero b-fixed point of height <= k-1, with world flags (top not in R_{k+1},
R_{k+1} of height <= k+1, R_k not tight, DiagFree(k)). Samples only."""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss
for fn in sys.argv[1:]:
    M = json.load(open(fn)); Ms = M if isinstance(M, list) else [M]
    for i, m in enumerate(Ms):
        if 'F' not in m or 'sets' not in m or m.get('k') is None: continue
        k = m['k']; L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top
        def a(x):
            v = top
            while F[x][v] != v: v = F[x][v]
            return v
        def b(y):
            v = 0
            while F[v][y] != v: v = F[v][y]
            return v
        A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
        u = [x for x in range(n) if x != 0 and B[x] == x and h[x] <= k - 1]
        if not u: continue
        R = [{0}]
        for j in range(k + 2):
            D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
            R.append({w for w in range(n) if any(le[w][g] for g in gen)})
        W = top not in R[k + 1] and all(h[z] <= k + 1 for z in R[k + 1]) and any(h[z] > k for z in R[k])
        DF = not any(h[r] >= j and le[r][F[r][r]] for j in range(1, k) for r in R[j])
        print(fn.split('/')[-1], i, m.get('col'), 'k', k, 'n', n, 'low b-fixed', [(x, h[x], next((j for j in range(len(R)) if x in R[j]), None)) for x in u], 'W', W, 'DF', DF)
