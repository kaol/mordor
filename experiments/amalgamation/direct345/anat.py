# §345 samples only: which on-time rows r ∈ R_{k-1} certify some q (F(r, λ_k q) = q, r < q, h q = k)?
import sys, json, collections
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import separator_stages as ss
C = collections.Counter()
for fn in sys.argv[1:]:
    for M in json.load(open(fn)):
        if M['col'] not in ('vac', 'CKA', 'CKl'): continue
        k = M['k']; L = ss.Lat(M['sets']); F = M['F']; n = L.n; le = L.le; h = L.rank; top = L.top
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
            D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
            R.append({w for w in range(n) if any(le[w][g] for g in gen)})
        def desc(g):
            out = [top]
            for _ in range(L.height + 1): out.append(F[g][out[-1]])
            return out
        def lam(q):
            d = desc(q); return next((z for z in d if h[z] <= k + 1), None)
        on = [r for r in R[k - 1] if h[r] == k - 1]
        for r in on:
            cert = [q for q in R[k] if h[q] == k and le[r][q] and q != r and lam(q) is not None and F[r][lam(q)] == q]
            dg = r in desc(r); ag = le[r][A[r]]; pre = le[F[r][r]][r]; diag = le[r][F[r][r]]
            # rounded interval map G = F ⊔ r on [r, ⊤]: a_G(r) = r ?
            v = top
            for _ in range(L.height + 2): v = L.join[F[r][v]][r]
            aGr = v == r
            # does row r's own descent (rounded) pass an element of height k+1?
            C[('cert' if cert else 'nocert', 'descGood' if dg else '-', 'aGood' if ag else '-', 'pre' if pre else '-', 'diag' if diag else '-', 'aG(r)=r' if aGr else 'aG(r)>r')] += 1
for kk, vv in sorted(C.items(), key=str): print(vv, kk)
