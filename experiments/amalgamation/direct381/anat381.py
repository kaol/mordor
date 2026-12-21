"""§34.3z³⁸¹ anat381.py (samples only): at each edge c->e of each all-bare simple cycle, the hinge columns
w (λ_e <= w <= J, h w >= k+2, ⊥ < F(⊥,w) <= e) and F(⊥,w): == e, or an atom a, pinned (F(a,w) <= a) or not."""
import json, sys, collections
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
st = collections.Counter()
for f in sys.argv[1:]:
    ms = json.load(open(f)); ms = ms if isinstance(ms, list) else [ms]
    for m in ms:
        k = m['k']; F = m['F']; L = ss.Lat(m['sets']); n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join; mt = L.meet
        bot = [x for x in range(n) if h[x] == 0][0]
        def lam(q):
            u = top
            for _ in range(n + 2):
                if h[u] <= k + 1: return u
                u = F[q][u]
        rows = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
        E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
        br = [r for r in range(n) if F[bot][r] == bot and F[r][top] == top]
        bare = lambda c, e: not any(le[r][jn[lam(c)][lam(e)]] for r in br)
        cyc = set()
        def dfs(p):
            for e in E[p[-1]]:
                if e == p[0] and len(p) >= 2: cyc.add(tuple(p))
                elif e not in p and e > p[0]: dfs(p + [e])
        for s in rows: dfs([s])
        for cy in cyc:
            ed = list(zip(cy, cy[1:] + cy[:1]))
            if not all(bare(c, e) for c, e in ed): continue
            mm = top
            for q in cy: mm = mt[mm][q]
            if h[mm] > 0: continue
            sig = []
            for c, e in ed:
                J = jn[lam(c)][lam(e)]
                W = [w for w in range(n) if le[lam(e)][w] and le[w][J] and h[w] >= k + 2 and F[bot][w] != bot and le[F[bot][w]][e]]
                kinds = sorted({('e' if F[bot][w] == e else ('pin' if le[F[F[bot][w]][w]][F[bot][w]] else 'atom-unpinned')) + ('@J' if w == J else '') for w in W})
                sig.append((h[J], tuple(kinds) or ('nohinge',)))
            st[(len(cy), tuple(sorted(sig)))] += 1
for k_, v in sorted(st.items(), key=str): print(v, k_)
