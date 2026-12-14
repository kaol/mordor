"""Brief run 44 bank replay for the lead (no search). Per stored model (sets, F, k), brute force:
  HU   = HT-up at every x of height <= k-1: no high y >= x with F(x,y) <= x     (what htUp_of_tk derives from TK_{k-1})
  NB   = b-fixed proviso: every nonzero u of height <= k-1 with b u = u lies in R_{h u}
  cyc  = a cycle of the exit-up relation among ANY height-k rows q < lambda_q
  HS   = HighStage conclusion: some x in R_{k-1} with h x >= k has F(x,y) <= x at a column of height >= k+2
  AS   = ASide conclusion: some x <= a(r), r in R_{k-2}, has F(x,y) <= x at a high column
A model is in the lead's hypothesis world iff HU and NB and cyc; it refutes HighStage iff moreover not HS.
  python3 replay44b.py FILE.json ..."""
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
        R = [{0}]
        for j in range(k + 2):
            D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
            R.append({w for w in range(n) if any(le[w][g] for g in gen)})
        high = [y for y in range(n) if h[y] >= k + 2]
        HU = not any(le[x][y] and le[F[x][y]][x] for x in range(n) if h[x] <= k - 1 for y in high)
        NB = all(u in R[h[u]] for u in range(1, n) if h[u] <= k - 1 and B[u] == u)
        def desc(g):
            out = [top]
            for _ in range(L.height + 2): out.append(F[g][out[-1]])
            return out
        def lam(q): return next((z for z in desc(q) if h[z] <= k + 1), top)
        on = [q for q in range(n) if h[q] == k and q != top]
        Sx = {q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q}
        edge = lambda c, e: c != e and le[e][lam(c)] and lam(e) != lam(c)
        while True:
            T = {c for c in Sx if any(edge(c, e) for e in Sx)}
            if T == Sx: break
            Sx = T
        viol = lambda x: any(le[F[x][y]][x] for y in high)
        HS = any(viol(x) for x in R[k - 1] if h[x] >= k)
        AS = k >= 2 and any(viol(x) for r in R[k - 2] for x in range(n) if le[x][A[r]])
        TK = not any(viol(x) for x in R[k - 1])
        tag = 'HYP' if (HU and NB and Sx) else '   '
        print(tag, fn.split('/')[-1], i, m.get('col', ''), 'k', k, 'n', n, 'HU', HU, 'NB', NB, 'cyc', bool(Sx), 'TK_{k-1}', TK, 'HS', HS, 'AS', AS,
              'REFUTES HighStage' if (HU and NB and Sx and not HS) else '', 'REFUTES ASide' if (HU and NB and Sx and not AS) else '')
