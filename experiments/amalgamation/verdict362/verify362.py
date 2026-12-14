"""§34.3z³⁶² verdict: own brute-force check of brief run 44's counterexamples, written from the statements.
For {sets, F, k}: stages R_j by definition (Kleene a, b); TK_j (no x ∈ R_j with F(x,y) <= x at h y >= k+2);
HU_j (no x of height <= j with F(x,y) <= x at a column y >= x of height >= k+2); NB_j (every b-fixed u ≠ ⊥ of height
<= j lies in R_{h u}); cycles among ANY height-k rows q < λ_q in the exit-up relation (successor-closed core)."""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
import tight_probe as tp; ss = tp.ss
for fn in sys.argv[1:]:
    M = json.load(open(fn)); L = ss.Lat(M['sets']); F = M['F']; k = M['k']; n = L.n; le = L.le; h = L.rank; top = L.top
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n): assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'monotone'
    def a(x):
        v = top
        while F[x][v] != v: v = F[x][v]
        return v
    def b(y):
        v = 0
        while F[v][y] != v: v = F[v][y]
        return v
    R = [{t for t in range(n) if le[t][0]}]
    for _ in range(k + 1):
        D = R[-1]; gen = D | {a(x) for x in D} | {y for y in range(n) if b(y) in D}
        R.append({w for w in range(n) if any(le[w][g] for g in gen)})
    high = [y for y in range(n) if h[y] >= k + 2]
    TK = [all(not le[F[x][y]][x] for x in R[j] for y in high) for j in range(k + 1)]
    HU = [all(not le[F[x][y]][x] for x in range(n) if h[x] <= j for y in high if le[x][y]) for j in range(k + 1)]
    NB = [all(u in R[h[u]] for u in range(1, n) if h[u] <= j and b(u) == u) for j in range(k + 1)]
    def lam(q):
        u = top; seen = set()
        while h[u] > k + 1:
            if u in seen: return None
            seen.add(u); u = F[q][u]
        return u
    Xr = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    edge = lambda c, e: c != e and le[e][lam(c)] and lam(e) != lam(c)
    S = set(Xr)
    while True:
        T = {c for c in S if any(edge(c, e) for e in S)}
        if T == S: break
        S = T
    first = next((j for j in range(k + 2) if top in R[j]), None)
    print(fn.split('/')[-1], 'n', n, 'H', L.height, 'k', k, 'cycle core', sorted(S), 'TK', TK, 'HU', HU, 'NB', NB,
          'R heights', [max(h[z] for z in R[j]) for j in range(k + 2)], 'top first in R_', first)
