# §364 samples only: how ⊤ enters R_{k-1} in cycle models under HU_{k-1} (D1': cycle ∧ HU ⟹ ⊤ ∈ R_{k-1}?)
import json, sys
import tight_probe as tp; ss = tp.ss
for fn in sys.argv[1:]:
    D = json.load(open(fn)); D = D if isinstance(D, list) else [D]
    for M in D:
        k = M.get('k', 3); L = ss.Lat(M['sets']); F = M['F']; n = L.n; le = L.le; h = L.rank; top = L.top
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
        for _ in range(k + 1):
            Dd = R[-1]; gen = set(Dd) | {A[x] for x in Dd} | {y for y in range(n) if B[y] in Dd}
            R.append({w for w in range(n) if any(le[w][g] for g in gen)})
        st = lambda w: min(i for i in range(len(R)) if w in R[i])
        ts = st(top)
        via_a = [r for r in R[ts - 1] if A[r] == top]
        via_b = [y for y in range(n) if B[y] in R[ts - 1] and y == top]
        print(fn.split('/')[-1][:40], M.get('idx'), 'n', n, 'top stage', ts, 'via a: r', [(r, h[r], st(r), 'b(r)', B[r], 'F(⊥,r)', F[0][r]) for r in via_a][:6], 'via b', via_b, 'b(top)', B[top], st(B[top]) if any(B[top] in r for r in R) else None)
