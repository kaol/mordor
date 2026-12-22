"""§34.3z³⁸³ vrf383.py: independent brute force for a stored model (k = 2). Checks monotonicity, HU_j, prints the
simple exit-up cycles, u = F(⊥,⊤), the ⊥-descent from ⊤, p = F(⊥,u), Q = F(p,⊤), the bridges, and the BandBridge,
HubBridge, FullU, TraceFull and trace-atom-HT verdicts."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
for fn in sys.argv[1:]:
    ms = json.load(open(fn)); ms = ms if isinstance(ms, list) else [ms]
    for m in ms:
        L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top; k = 2
        assert all(le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n))
        HT = lambda t: all(not le[F[t][B]][t] for B in range(n) if h[B] >= k + 2 and le[t][B])
        hu = max([j for j in (-1, 0, 1) if all(HT(t) for t in range(n) if h[t] <= j)])
        def lam(q):
            z = top
            for _ in range(n + 2):
                if h[z] <= k + 1: return z
                z = F[q][z]
        X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
        E = {c: [e for e in X if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in X}
        cyc = []
        def dfs(s0, path):
            for e in E[path[-1]]:
                if e == s0 and len(path) > 1: cyc.append(list(path))
                elif e > s0 and e not in path and len(cyc) < 4000: dfs(s0, path + [e])
        for s0 in X: dfs(s0, [s0])
        above_atom = lambda cy: any(all(le[t][c] for c in cy) for t in range(n) if h[t] == 1)
        u = F[0][top]; p = F[0][u]; Q = F[p][top]
        d = [top]
        while F[0][d[-1]] != d[-1]: d.append(F[0][d[-1]])
        br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
        print(fn.split('/')[-1][:50], 'idx', m.get('idx'), 'n', n, 'HU_j max j', hu, '#cycles', len(cyc), 'some cycle not above an atom', any(not above_atom(cy) for cy in cyc))
        print('  u', u, 'h', h[u], 'descent', d, 'p', p, 'Q=F(p,top)', Q, 'h', h[Q], 'FullU', F[u][top] == top)
        print('  bridges', br, 'BandBridge', any(le[p][r] and le[r][Q] for r in br), 'HubBridge', any(le[r][u] for r in br))
        for cy in cyc[:3]:
            tr = 0
            for c in cy: tr = L.join[tr][L.meet[c][u]]
            ta = sorted({t for c in cy for t in range(n) if h[t] == 1 and le[t][c] and le[t][u]})
            print('  cycle', cy, 'lines', [lam(c) for c in cy], 'trace hull', tr, 'spans u', tr == u, 'trace atoms', ta, 'HT there', all(HT(t) for t in ta))
