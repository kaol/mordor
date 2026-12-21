"""§34.3z³⁸⁰ vrf380w.py: worker's brute-force check of the brief run 50 models (no code shared with brief380/probes;
reuses only verdict375/vrf375.run for monotonicity, stages, HU_j). Recomputes rows, edges, every simple cycle, bridges,
bare edges (no bridge below λ_c ⊔ λ_e), and per statement:
  BI  : some simple cycle has two consecutive bare edges          (refutes BareIsolation(2))
  TJ  : some simple-cycle edge is bare with h(join) >= k+3        (refutes TallJoinBridge(2))
  HF  : some x < ⊤ with h x >= k+2 is not full, and a cycle exists (refutes HighFull(2))
  EJB : some simple cycle has every edge bare                     (refutes EdgeJoinBridge(2))
  AP  : for each all-bare simple cycle, the edges with an atom a <= J, F(a,J) <= a  (AtomPin replay)
usage: python3 vrf380w.py FILE.json ..."""
import json, sys
sys.path.insert(0, '../verdict375'); import vrf375
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
def check(m):
    k = m['k']; F = m['F']; d = vrf375.run(m['sets'], F, k)
    L = ss.Lat(m['sets']); n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join
    def lam(q):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[q][u]
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [e for e in X if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in X}
    br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
    J = lambda c, e: jn[lam(c)][lam(e)]
    bare = lambda c, e: not any(le[r][J(c, e)] for r in br)
    cycles = []  # simple cycles, canonical start = min row
    def dfs(s, path, seen):
        for e in E[path[-1]]:
            if e == s: cycles.append(list(path))
            elif e > s and e not in seen:
                seen.add(e); path.append(e); dfs(s, path, seen); path.pop(); seen.discard(e)
    for s in X: dfs(s, [s], {s})
    edges = lambda cy: [(cy[i], cy[(i + 1) % len(cy)]) for i in range(len(cy))]
    BI = [cy for cy in cycles if any(bare(*p) and bare(*q) for p, q in zip(edges(cy), edges(cy)[1:] + edges(cy)[:1]))]
    TJ = [(cy, p) for cy in cycles for p in edges(cy) if bare(*p) and h[J(*p)] >= k + 3]
    HF = [x for x in range(n) if x != top and h[x] >= k + 2 and F[x][top] != top] if cycles else []
    allbare = [cy for cy in cycles if all(bare(*p) for p in edges(cy))]
    AP = [(cy, [(p, [a for a in range(n) if h[a] == 1 and le[a][J(*p)] and le[F[a][J(*p)]][a]]) for p in edges(cy)])
          for cy in allbare]
    return dict(HU=d['HU'], st_top=d['st_top'], aBot=all(F[0][u] != u for u in range(1, n)) or None,
                ncyc=len(cycles), lens=sorted({len(c) for c in cycles}), bridges=len(br),
                BI=BI[:2], TJ=[(cy, p, h[J(*p)]) for cy, p in TJ[:2]], HF=[(x, h[x], F[x][top]) for x in HF],
                EJBfail=len(allbare), AP=AP[:6])
if __name__ == '__main__':
    for fn in sys.argv[1:]:
        M = json.load(open(fn)); Ms = M if isinstance(M, list) else [M]
        for m in Ms:
            if isinstance(m, dict) and 'F' in m: print(fn.split('/')[-1], check(m))
