"""§34.3z³⁷⁰ worker's brute-force check, written from the statements (not from tg.py or the brief's bf370/verify370).
For a model (sets, F, k): exit-up rows q (h q = k, q < λ_q, λ_q = first (F q)^i ⊤ of height <= k+1), edges c -> e iff
e != c, e <= λ_c, λ_e != λ_c.  Enumerates CHORDLESS directed cycles (no edge between non-consecutive members) and, for
every t of height k-2 below all rows, reports HT-up (no y >= t with h y >= k+2 and F(t,y) <= t) at t, at the triples
(x = z_i ⊓ z_{i+1} = z_{i+1} ⊓ z_{i+2}) and at the other edge meets above t.
  TripleGap fails on (C,t) iff HT(t) ∧ HT(every triple >= t).
  M3 (mutant) holds on (C,t) iff HT(t) ∧ HT(every non-triple edge meet >= t)."""
import json, sys, itertools
import tight_probe as tp; ss = tp.ss
for fn in sys.argv[1:]:
    Ms = json.load(open(fn)); Ms = Ms if isinstance(Ms, list) else [Ms]
    for M in Ms:
        F = M['F']; k = M['k']; L = ss.Lat(M['sets']); n = L.n; le = L.le; h = L.rank; top = L.top
        for x, z in itertools.product(range(n), repeat=2):
            if le[x][z]:
                for y in range(n): assert le[F[x][y]][F[z][y]] and le[F[y][x]][F[y][z]]
        meet = lambda x, y: max((u for u in range(n) if le[u][x] and le[u][y]), key=lambda u: h[u])
        ht = lambda x: not any(le[x][y] and h[y] >= k + 2 and le[F[x][y]][x] for y in range(n))
        def lam(x):
            u = top
            for _ in range(n + 2):
                if h[u] <= k + 1: return u
                u = F[x][u]
        X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
        E = {c: {e for e in X if e != c and le[e][lam(c)] and lam(e) != lam(c)} for c in X}
        res = []
        def dfs(path):
            c = path[-1]
            for e in E[c]:
                if e == path[0] and len(path) >= 3:
                    m = len(path)
                    if all(path[j] not in E[path[i]] for i in range(m) for j in range(m) if j not in (i, (i + 1) % m)):
                        res.append(list(path))
                elif e > path[0] and e not in path and len(path) < 8:
                    dfs(path + [e])
        for s in X: dfs([s])
        tg_fail = m3 = 0; ex = None
        for C in res:
            m = len(C); em = [meet(C[i], C[(i + 1) % m]) for i in range(m)]
            trip = {em[i] for i in range(m) if em[i] == em[(i + 1) % m]}
            for t in range(n):
                if h[t] != k - 2 or not all(le[t][c] for c in C) or not ht(t): continue
                if all(ht(x) for x in trip if le[t][x]): tg_fail += 1
                if all(ht(x) for x in set(em) - trip if le[t][x]):
                    m3 += 1; ex = ex or dict(C=C, t=t, em=em, triples=sorted(trip), HT_fails_at=[x for x in trip if not ht(x)])
        print(fn.split('/')[-1][:50], M.get('col'), M.get('idx'), dict(n=n, chordless=len(res), TripleGap_failures=tg_fail, M3_models=m3, example=ex))
