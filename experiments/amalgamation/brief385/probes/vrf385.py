"""brief385 vrf385.py: independent brute force (own lattice code, no tester code) for k = 2 models, written from the
statements of brief run 52. Per simple cycle C of the exit-up digraph (rows: height-2 q < λ_q; edge c -> e iff e ≠ c,
e ≤ λ_c, λ_e ≠ λ_c), with u = F(⊥,⊤), W = F(u,⊤), trace atoms of C = atoms t ≤ u below a row of C:
  relaxed   : HU_0 and no cycle among the rows above any atom (Kahn per atom)
  traceHT   : HT-up (no high B ≥ t with F(t,B) ≤ t) at every trace atom of C
  TJT fails : traceHT and ⋁ lines of C ≠ ⊤                                  (TraceJoinTop)
  HPT fails : traceHT and some z ≠ ⊤ above the lines of C with F(u,z) ≤ z      (HubPrefixTop)
  UFW fails : W ≠ ⊤ and HT at the trace atoms at every high B with λ_c ≤ B ≤ W (c ∈ C)   (TraceFullU↓W)
  UFX fails : W ≠ ⊤ and HT at the trace atoms at column W (if high)              (mutant of UFW)
  UFT fails : W ≠ ⊤ and traceHT                                                  (TraceFullU)
  TRC fails : traceHT, u not flat, and no change edge (c ⊓ e ⊓ u = ⊥) of C has λ_c full   (TraceResChange)
  RLT fails : traceHT, u not flat, no line of C is a bridge                     (TraceResLine)
  RowsW     : every row of C lies below W
  m:...     : the mutants (a hypothesis dropped); failing there is what gives a probe power
A candidate fails on the model iff some simple cycle fails it (a successor-closed S refuting it contains such a cycle).
usage: python3 -I vrf385.py model.json ..."""
import json, sys
def run(m, name):
    sets = m['sets']; F = m['F']; n = len(sets); k = 2
    le = [[(sets[i] & ~sets[j]) == 0 for j in range(n)] for i in range(n)]
    cnt = [sum(le[x][i] for x in range(n)) for i in range(n)]
    order = sorted(range(n), key=lambda i: cnt[i])
    h = [0] * n
    for j in order: h[j] = max([h[i] + 1 for i in range(n) if i != j and le[i][j]] or [0])
    top = order[-1]; bot = order[0]
    def meet(a, b):
        c = [x for x in range(n) if le[x][a] and le[x][b]]; return max(c, key=lambda x: cnt[x])
    def join(a, b):
        c = [x for x in range(n) if le[a][x] and le[b][x]]; return min(c, key=lambda x: cnt[x])
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n): assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'monotone'
    high = [B for B in range(n) if h[B] >= k + 2]
    HT = lambda t, cols: all(not le[F[t][B]][t] for B in cols if le[t][B])
    atoms = [t for t in range(n) if h[t] == 1]
    def lam(q):
        z = top
        for _ in range(n + 2):
            if h[z] <= k + 1: return z
            z = F[q][z]
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in X if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in X}
    def acyclic(V):
        V = set(V); indeg = {v: sum(1 for c in V if v in E[c]) for v in V}; Q = [v for v in V if indeg[v] == 0]; seen = 0
        while Q:
            v = Q.pop(); seen += 1
            for e in E[v]:
                if e in V:
                    indeg[e] -= 1
                    if indeg[e] == 0: Q.append(e)
        return seen == len(V)
    hu0 = HT(bot, high); relaxed = hu0 and all(acyclic([q for q in X if le[t][q]]) for t in atoms)
    u = F[bot][top]; W = F[u][top]; uflat = F[bot][u] == bot
    full = lambda r: F[r][top] == top; flat = lambda r: F[bot][r] == bot
    cyc = []
    def dfs(s0, path, on):
        for e in E[path[-1]]:
            if e == s0 and len(path) > 1: cyc.append(list(path))
            elif e > s0 and e not in on and len(cyc) < 20000:
                on.add(e); path.append(e); dfs(s0, path, on); path.pop(); on.discard(e)
    for s0 in X: dfs(s0, [s0], {s0})
    fails = {c: [] for c in ('TJT', 'HPT', 'UFW', 'UFX', 'UFT', 'TRC', 'RLT', 'm:JoinTop(no traceHT)', 'm:HPT(no traceHT)', 'm:FullU(no traceHT)', 'm:TRC(no traceHT)', 'm:TRC(u flat allowed)')}; rowsW = []
    for C in cyc:
        tas = [t for t in atoms if le[t][u] and any(le[t][c] for c in C)]
        lines = [lam(c) for c in C]
        tht = all(HT(t, high) for t in tas)
        J = bot
        for z in lines: J = join(J, z)
        ed = [(C[i], C[(i + 1) % len(C)]) for i in range(len(C))]
        if tht and J != top: fails['TJT'].append(C)
        if tht and any(z != top and all(le[l][z] for l in lines) and le[F[u][z]][z] for z in range(n)): fails['HPT'].append(C)
        if W != top:
            colsW = [B for B in high if le[B][W] and any(le[l][B] for l in lines)]
            if all(HT(t, colsW) for t in tas): fails['UFW'].append(C)
            if all(HT(t, [W] if h[W] >= k + 2 else []) for t in tas): fails['UFX'].append(C)
            if tht: fails['UFT'].append(C)
        if tht and not uflat:
            ch = [(c, e) for c, e in ed if meet(meet(c, e), u) == bot]
            if not any(full(lam(c)) for c, e in ch): fails['TRC'].append(C)
            if not any(full(l) and flat(l) for l in lines): fails['RLT'].append(C)
        if J != top: fails['m:JoinTop(no traceHT)'].append(C)
        if any(z != top and all(le[l][z] for l in lines) and le[F[u][z]][z] for z in range(n)): fails['m:HPT(no traceHT)'].append(C)
        if W != top: fails['m:FullU(no traceHT)'].append(C)
        chs = [(c, e) for c, e in ed if meet(meet(c, e), u) == bot]
        if not uflat and not any(full(lam(c)) for c, e in chs): fails['m:TRC(no traceHT)'].append(C)
        if tht and not any(full(lam(c)) for c, e in chs): fails['m:TRC(u flat allowed)'].append(C)
        rowsW.append(all(le[c][W] for c in C))
    print(f'{name}: n={n} HU0={hu0} relaxed={relaxed} u={u} h(u)={h[u]} u flat={uflat} p=F(⊥,u)={F[bot][u]} W={W} h(W)={h[W]} '
          f'#simple cycles={len(cyc)} RowsW on all={all(rowsW)}')
    for c, L in fails.items():
        print(f'   {c} fails on {len(L)} cycles' + (f', e.g. {L[0]} lines {[lam(x) for x in L[0]]}' if L else ''))
    return fails
if __name__ == '__main__':
    for fn in sys.argv[1:]:
        ms = json.load(open(fn)); ms = ms if isinstance(ms, list) else [ms]
        for i, m in enumerate(ms):
            run(m, fn.split('/')[-1] + (f'[{i}:{m.get("col")}]' if len(ms) > 1 else ''))
