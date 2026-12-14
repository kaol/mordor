"""Brief run 44 anatomy part 3 (brute force on stored models): diagonal-prefixed elements t (F(t,t) <= t), their
b-chains t > b t > b^2 t > ... (to a b-fixed point), b-chain stage bound (t in R_m, m = chain length, when the chain
ends at bot), nonzero b-fixed points, and the check of DPStage: every DP t whose b-chain ends at bot lies in R_{h t}.
Also: for every x of height <= k-1 and high y >= x with F(x,y) <= x (an UPWARD HT violation), b(y) and its stage.
  python3 anat44c.py FILE.json ..."""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss
for fn in sys.argv[1:]:
    M = json.load(open(fn)); Ms = M if isinstance(M, list) else [M]
    for m in Ms:
        if 'F' not in m: continue
        L = ss.Lat(m['sets']); F = m['F']; k = m['k']; n = L.n; le = L.le; h = L.rank; top = L.top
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
        st = lambda x: next((j for j in range(len(R)) if x in R[j]), None)
        DP = [t for t in range(n) if le[F[t][t]][t]]
        bfix = [u for u in range(n) if u != 0 and B[u] == u]
        bad = []
        for t in DP:
            c = [t]
            while B[c[-1]] != c[-1]: c.append(B[c[-1]])
            if c[-1] == 0:
                assert st(t) is not None and st(t) <= len(c) - 1 and st(t) <= h[t], ('DPStage fails', t)
            else: bad.append((t, c))
        up = []
        for x in range(n):
            if h[x] > k - 1: continue
            for y in range(n):
                if h[y] >= k + 2 and le[x][y] and le[F[x][y]][x]: up.append((x, y, B[y], st(B[y])))
        print(fn.split('/')[-1], 'k', k, 'n', n, '#DP', len(DP), 'DP heights<=k-1', sorted((t, h[t], st(t)) for t in DP if h[t] <= k - 1),
              'nonzero b-fixed', [(u, h[u], st(u)) for u in bfix], 'DP chains ending off bot', [(t, c) for t, c in bad][:5],
              'upward HT violations (x,y,b y,stage)', up[:8])
