# §363 samples only: how chain elements of b-fixed columns enter the stages
import json, sys, glob
import tight_probe as tp; ss = tp.ss
for fn in sys.argv[1:]:
    D = json.load(open(fn))
    for M in D:
        if M.get('col') not in ('CHh', 'CHi', 'CHs'): continue
        L = ss.Lat(M['sets']); F = M['F']; n = L.n; le = L.le; h = L.rank; top = L.top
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
        for _ in range(8):
            D0 = R[-1]; gen = set(D0) | {A[x] for x in D0} | {y for y in range(n) if B[y] in D0}
            R.append({w for w in range(n) if any(le[w][g] for g in gen)})
        st = lambda w: min(i for i in range(len(R)) if w in R[i]) if any(w in r for r in R) else None
        for u in range(n):
            if B[u] != u or h[u] < 3: continue
            ch = [0]
            while ch[-1] != u: ch.append(F[ch[-1]][u])
            print(M['col'], 'idx', M.get('idx'), 'u', u, 'h', h[u], 'chain', [(w, h[w], st(w), 'a<-' + str([x for x in range(n) if st(x) == st(w) - 1 and le[w][A[x]]][:3]) if st(w) else '', 'b', B[w], st(B[w])) for w in ch])
