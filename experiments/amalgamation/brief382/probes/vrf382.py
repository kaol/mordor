"""brief382 vrf382.py: independent brute-force checker, written from the statements (no code shared with cc382 or
separator_stages). Lattice from the bitmask list 'sets' (order = inclusion; join = least set containing the union).
Per model (k = 2): monotonicity, HU_0, HU_1, u = F(⊥,⊤), bridges, rows (height-k q < λ_q), edges, all simple cycles
(DFS), "no cycle above an atom" (no cycle among the rows above any atom: Kahn's algorithm on the induced digraph),
and for every simple cycle:
  HubMeet   every row of the cycle meets u above ⊥                      (theorem under HU_0: hub_meet)
  UJoin     some edge c -> e has u ≤ λ_c ⊔ λ_e
  ULine     some row c has u ≤ λ_c
  bare      per edge: no bridge below λ_c ⊔ λ_e
  UJB       some edge c -> e with both ends in the cycle has u ≤ J and a bridge below J
and globally HubBridge (some bridge r ≤ u), u-bridge, u-full, u-flat, row-⊥ descent, column-⊤ ascent.
usage: python3 vrf382.py FILE.json ...   (files hold a model dict or a list of them, keys sets, F, k)"""
import json, sys

def check(m):
    S = m['sets']; F = m['F']; k = m['k']; n = len(S)
    le = [[(S[i] & ~S[j]) == 0 for j in range(n)] for i in range(n)]
    bot = min(range(n), key=lambda i: bin(S[i]).count('1')); top = max(range(n), key=lambda i: bin(S[i]).count('1'))
    assert all(le[bot][i] and le[i][top] for i in range(n))
    def join(i, j):
        c = [t for t in range(n) if le[i][t] and le[j][t]]
        return [t for t in c if all(le[t][s] for s in c)][0]
    def meet(i, j):
        c = [t for t in range(n) if le[t][i] and le[t][j]]
        return [t for t in c if all(le[s][t] for s in c)][0]
    # height = length of the longest chain from bot
    order = sorted(range(n), key=lambda i: bin(S[i]).count('1'))
    h = {}
    for i in order: h[i] = max([h[j] + 1 for j in range(n) if j in h and le[j][i] and j != i] or [0])
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n): assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'not monotone'
    hu = lambda j: all(not le[F[x][y]][x] for x in range(n) if h[x] <= j for y in range(n) if h[y] >= k + 2 and le[x][y])
    full = lambda r: F[r][top] == top; flat = lambda r: F[bot][r] == bot
    bridges = [r for r in range(n) if full(r) and flat(r)]
    u = F[bot][top]
    def lam(q):
        z = top
        for _ in range(n + 1):
            if h[z] <= k + 1: return z
            z = F[q][z]
        return None
    rows = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    def acyclic(V):
        V = set(V); indeg = {v: 0 for v in V}
        for c in V:
            for e in E[c]:
                if e in V: indeg[e] += 1
        st = [v for v in V if indeg[v] == 0]; seen = 0
        while st:
            c = st.pop(); seen += 1
            for e in E[c]:
                if e in V:
                    indeg[e] -= 1
                    if indeg[e] == 0: st.append(e)
        return seen == len(V)
    no_above_atom = all(acyclic([q for q in rows if le[t][q]]) for t in range(n) if h[t] == 1)
    cycles = []
    def dfs(p):
        if len(cycles) > 20000: return
        for e in E[p[-1]]:
            if e == p[0]: cycles.append(tuple(p))
            elif e not in p and e > p[0]: dfs(p + [e])
    for s in rows: dfs([s])
    desc = [top]
    while F[bot][desc[-1]] != desc[-1]: desc.append(F[bot][desc[-1]])
    asc = [bot]
    while F[asc[-1]][top] != asc[-1]: asc.append(F[asc[-1]][top])
    res = dict(n=n, HU0=hu(0), HU1=hu(1), no_cycle_above_atom=no_above_atom, u=u, h_u=h[u], u_full=full(u),
               u_flat=flat(u), u_bridge=u in bridges, HubBridge=any(le[r][u] for r in bridges),
               bridges_below_u=[r for r in bridges if le[r][u]], row_bot_descent=desc, col_top_ascent=asc,
               nrows=len(rows), ncycles=len(cycles))
    cyc = []
    for cy in cycles:
        ed = list(zip(cy, cy[1:] + cy[:1])); J = [join(lam(c), lam(e)) for c, e in ed]
        cyc.append(dict(cycle=cy, length=len(cy), hubmeet=all(meet(c, u) != bot for c in cy),
                        ujoin=any(le[u][j] for j in J), uline=any(le[u][lam(c)] for c in cy),
                        allbare=all(not any(le[r][j] for r in bridges) for j in J),
                        # UJB over every edge with both ends in the cycle (chords included, as in the S-form):
                        ujb=any(le[u][join(lam(c), lam(e))] and any(le[r][join(lam(c), lam(e))] for r in bridges)
                                for c in cy for e in E[c] if e in cy)))
    res['all_cycles_hubmeet'] = all(c['hubmeet'] for c in cyc)
    res['UJoin_fail'] = [c['cycle'] for c in cyc if not c['ujoin']][:5]
    res['ULine_fail'] = [c['cycle'] for c in cyc if not c['uline']][:5]
    res['allbare_cycles'] = [c['cycle'] for c in cyc if c['allbare']][:5]
    res['UJB_fail'] = [c['cycle'] for c in cyc if not c['ujb']][:5]
    return res

if __name__ == '__main__':
    for fn in sys.argv[1:]:
        ms = json.load(open(fn)); ms = ms if isinstance(ms, list) else [ms]
        for i, m in enumerate(ms):
            r = check(m)
            print(fn.split('/')[-1], i, m.get('col', ''), json.dumps(r), flush=True)
