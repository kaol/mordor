"""§34.3z³⁷³ verdict: dom373.py — own brute force over stored models (samples only). For every chordless simple cycle
(length 3..7) of height-k exit-up rows with meet t of height k-2 and LH, report: hinge PEAKs and SINKs (brief run 47's
definitions), DOMINATION peaks (adjacent non-D rows dominating each other: z <= F(t,T) v z', the notion in Lean's
pointerForm), and PeakDominator: a closed c (A <= F(t,A) v c -> A <= c), t <= c <= T, c below some cycle line, dominating
every row of every hinge PEAK. usage: python3 dom373.py FILE.json ..."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss

def analyse(sets, F, k):
    L = ss.Lat(sets); n = L.n; le = L.le; h = L.rank; top = L.top; mt = L.meet; jn = L.join
    def lam(q):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[q][u]
        return None
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [e for e in X if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in X}
    out = []; seen = set()
    def dfs(p):
        if len(p) >= 3 and p[0] in E[p[-1]]:
            Z = p; m = len(Z)
            if not any(Z[j] in E[Z[i]] for i in range(m) for j in range(m) if i != j and j != (i + 1) % m):
                key = frozenset(Z)
                if key not in seen:
                    seen.add(key); r = one(Z)
                    if r: out.append(r)
        if len(p) == 7: return
        for e in E[p[-1]]:
            if e not in p and e > p[0]: dfs(p + [e])
    def one(Z):
        m = len(Z); t = Z[0]
        for q in Z: t = mt[t][q]
        if h[t] != k - 2: return None
        lm = [lam(c) for c in Z]; phi = lambda x: F[t][x]
        if any(le[phi(y)][t] for y in range(n) if h[y] >= k + 2 and any(le[l0][y] for l0 in lm)): return None
        def lpp(gs):
            g0 = 0
            for g in gs: g0 = jn[g0][g]
            x = g0
            while True:
                x2 = jn[g0][phi(x)]
                if x2 == x: return x
                x = x2
        T = lpp(lm); fT = phi(T); D = jn[fT][t]
        U = [lpp([lm[i], lm[(i + 1) % m]]) for i in range(m)]
        em = [mt[Z[i]][Z[(i + 1) % m]] for i in range(m)]
        dr = [le[Z[i]][D] for i in range(m)]
        om = lambda i, Ui: [w for w in range(n) if h[w] >= k + 2 and le[lm[i]][w] and le[w][Ui] and le[phi(w)][lm[i]]]
        omp = [om(i, U[i]) for i in range(m)]; omm = [om(i, U[(i - 1) % m]) for i in range(m)]
        peak = [i for i in range(m) if not dr[i] and not dr[(i + 1) % m] and not any(le[phi(w)][em[i]] for w in omp[i] + omm[i])]
        sink = [j for j in range(m) if not dr[j] and em[(j - 1) % m] == em[j] and any(le[phi(w)][em[j]] for w in omm[j])]
        dom = lambda a, b: le[a][jn[fT][b]]
        dpeak = [i for i in range(m) if not dr[i] and not dr[(i + 1) % m] and dom(Z[i], Z[(i + 1) % m]) and dom(Z[(i + 1) % m], Z[i])]
        closed = lambda c: all(le[A][c] for A in range(n) if le[A][jn[phi(A)][c]])
        tri = [j for j in range(m) if em[(j - 1) % m] == em[j]]
        prow = {Z[i] for i in peak} | {Z[(i + 1) % m] for i in peak}
        cands = [c for c in range(n) if le[t][c] and le[c][T] and any(le[c][l0] for l0 in lm) and closed(c)]
        pd = [c for c in cands if all(dom(z, c) for z in prow)]
        pdall = [c for c in cands if all(dom(z, c) for z in Z)]
        htup = lambda x: not any(le[x][y] and h[y] >= k + 2 and le[F[x][y]][x] for y in range(n))
        sw = [htup(em[j]) for j in sink]
        valley = [j for j in range(m) if not dr[j] and not dr[(j + 1) % m] and em[j] != em[(j - 1) % m] and em[j] != em[(j + 1) % m]
                  and any(le[phi(w)][em[j]] for w in omm[j]) and any(le[phi(w)][em[j]] for w in omp[j])]
        vw = [htup(em[j]) for j in valley]
        return dict(SWht=sw, valley=valley, VWht=vw, Z=Z, m=m, t=t, T=T, D=D, h_D=h[D], tri=tri, drow=[i for i in range(m) if dr[i]], peak=peak, sink=sink,
                    dpeak=dpeak, PeakSink=len(peak) <= len(sink) + 1, PD=pd, PDall=pdall)
    for z0 in X: dfs([z0])
    return out

for fn in sys.argv[1:]:
    M = json.load(open(fn)); Ms = M if isinstance(M, list) else [M]
    for M in Ms:
        for r in analyse(M['sets'], M['F'], M['k']):
            print(fn.split('/')[-1][:44], {kk: r[kk] for kk in ('m', 'tri', 'drow', 'peak', 'sink', 'dpeak', 'PeakSink', 'h_D', 'SWht', 'valley', 'VWht')}, 'PD', r['PD'][:6], 'PDall', r['PDall'][:4], flush=True)
