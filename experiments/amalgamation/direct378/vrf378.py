"""§34.3z³⁷⁸ vrf378.py: brute-force check of EdgeJoinBridge / single-line models (independent of cc17 / ej377e).
For each model: HU_1, the height-2 rows q < λ_q, edges, bridges; the greatest successor-closed set under (a) all edges
with rows having no bridge below their line (single-line mutant), (b) edges whose join has no bridge below (EJB)."""
import json, sys
sys.path.insert(0, '../verdict375'); import vrf375
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
def check(m):
    k = m['k']; d = vrf375.run(m['sets'], m['F'], k)
    L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join
    def lam(x):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[x][u]
    Xs = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in Xs if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in Xs}
    br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
    def core(V, ok):
        V = set(V)
        while True:
            T = {c for c in V if any(e in V and ok(c, e) for e in E[c])}
            if T == V: return sorted(V)
            V = T
    a = core([q for q in Xs if not any(le[r][lam(q)] for r in br)], lambda c, e: True)
    b = core(Xs, lambda c, e: not any(le[r][jn[lam(c)][lam(e)]] for r in br))
    return dict(n=n, HU=d['HU'], bridges=len(br), core=d['core'] if 'core' in d else None, lineless=a, ejbfree=b)
for f in sys.argv[1:]:
    ms = json.load(open(f)); ms = ms if isinstance(ms, list) else [ms]
    for m in ms:
        if isinstance(m, dict) and 'F' in m: print(f, m.get('col'), check(m))
