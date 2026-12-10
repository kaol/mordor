# §345 samples only: for on-time r ∈ R_{k-1}, the rounded interval map G = F ⊔ r on [r, ⊤]. Level-1 world of G:
# a_G(r) = r, R^G_2 tight (interval heights ≤ 2), ⊤ ∉ R^G_2, R^G_1 non-tight. If it holds, CertAtom for G gives an
# atom q of [r,⊤] with G(r, λ_G q) = q; check whether that q certifies F (F(r, λ_k q) = q, q ∈ R_k).
import sys, json, collections
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import separator_stages as ss
C = collections.Counter()
def stagesOf(dom, le, top, bot, G, K, H):
    def a(x):
        v = top
        for _ in range(H + 2): v = G[x][v]
        return v
    def b(y):
        v = bot
        for _ in range(H + 2): v = G[v][y]
        return v
    A = {x: a(x) for x in dom}; B = {y: b(y) for y in dom}
    R = [{bot}]
    for _ in range(K):
        D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in dom if B[y] in D}
        R.append({w for w in dom if any(le[w][g] for g in gen)})
    return A, B, R
for fn in sys.argv[1:]:
    for M in json.load(open(fn)):
        k = M['k']; L = ss.Lat(M['sets']); F = M['F']; n = L.n; le = L.le; h = L.rank; top = L.top; H = L.height
        A, B, R = stagesOf(range(n), le, top, 0, F, k + 1, H)
        if not (top not in R[k + 1] and all(h[z] <= k + 1 for z in R[k + 1]) and any(h[z] > k for z in R[k])): continue
        def desc(G, g, s=top):
            out = [s]
            for _ in range(H + 1): out.append(G[g][out[-1]])
            return out
        found = []
        for r in R[k - 1]:
            if h[r] != k - 1: continue
            dom = [x for x in range(n) if le[r][x]]
            G = {x: {y: L.join[F[x][y]][r] for y in dom} for x in dom}
            hg = {}
            for x in sorted(dom, key=lambda x: h[x]):
                hg[x] = max([hg[w] + 1 for w in L.covers_dn[x] if w in hg] or [0])
            AG, BG, RG = stagesOf(dom, le, top, r, G, 2, H)
            fl = (AG[r] == r, top not in RG[2], all(hg[z] <= 2 for z in RG[2]), any(hg[z] > 1 for z in RG[1]))
            C[('flags aG=r, top∉R2, R2 tight, R1 nontight', fl)] += 1
            w0 = all(fl)
            if not w0: C['r not W0'] += 1; continue
            C['r W0'] += 1
            cert = []
            for q in RG[1]:
                if hg[q] != 1: continue
                dG = desc(G, q); lamG = next(z for z in dG if hg[z] <= 2)
                if G[r][lamG] == q and lamG not in RG[1]: cert.append(q)
            if not cert: C['W0 but no G-cert (CertAtom fails?!)'] += 1; continue
            def lamk(q):
                d = desc(F, q); return next((z for z in d if h[z] <= k + 1), None)
            tr = [q for q in cert if q in R[k] and lamk(q) is not None and F[r][lamk(q)] == q]
            C['G-cert transfers' if tr else 'G-cert does not transfer'] += 1
            found.append(r)
        C['model has W0 r' if found else 'model has no W0 r'] += 1
for kk, vv in sorted(C.items(), key=str): print(vv, kk)
