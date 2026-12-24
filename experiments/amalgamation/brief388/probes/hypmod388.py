"""brief388: hypothesis-model check (brute force). For a stored model: is HU_1 true (HT at bot and at every atom, at every
high column B >= it), does a cycle of rows exist, and do the lines of each simple cycle join to top? HU_1 implies the
JTMU / JTM / JTMUB / JDO hypotheses for every row set (region, line and descent pins all sit at B >= t; HU_0 => HB by
hubHinge_region; HO by hingeK). usage: python3 -I hypmod388.py model.json ..."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
for fn in sys.argv[1:]:
    m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
    L = ss.Lat(m['sets']); F = m['F']; k = int(m.get('k', 2)); n = L.n; le = L.le; h = L.rank; top = L.top
    high = [B for B in range(n) if h[B] >= k + 2]
    hu1 = all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in high if le[s][B])
    def lam(q):
        z = top
        for _ in range(n + 2):
            if h[z] <= k + 1: return z
            z = F[q][z]
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [x for x in X if x != c and le[x][lam(c)] and lam(x) != lam(c)] for c in X}
    cyc = []
    def dfs(p):
        for x in E[p[-1]]:
            if x == p[0] and len(p) > 1: cyc.append(list(p))
            elif x > p[0] and x not in p and len(cyc) < 5000: dfs(p + [x])
    for s0 in X: dfs([s0])
    def J(V):
        j = 0
        for c in V: j = L.join[j][lam(c)]
        return j
    print(fn.split('/')[-1], 'n', n, 'HU1', hu1, 'simple cycles', len(cyc), 'all join to top', all(J(V) == top for V in cyc), 'example', cyc[:1])
