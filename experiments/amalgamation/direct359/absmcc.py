"""§34.3z³⁵⁹ (direct round): absmcc.py — the SINGLE-MAP abstraction of chordless MeetCycle (AbsMCc).
Every step of the relativised hinge (TightCycle.hingeK_gen, MeetCycle.lineStep, tallCap) uses only ONE monotone map
φ = F s and the facts: each line λ_i is φ-CLOSED (A ≤ φ A ⊔ λ_i ⟹ A ≤ λ_i; land_capture_row) and φ-PREFIXED
(φ λ_i ≤ λ_i: descents decrease and F s ≤ F c_i), and HT at s (φ B ≰ s for h B ≥ k+2).
  AbsMCc  for every chordless cycle of points c_0..c_{m-1} (h = k, m >= 3) with lines λ_i = c_i ⊔ c_{i+1} of height
          k+1 (chordless: c_j ≰ λ_i for j ∉ {i, i+1}) and s = ⨅ c_i: NO monotone φ : L → L makes every λ_i φ-closed and
          φ-prefixed with HT at s.        SAT (per configuration) refutes AbsMCc
  ABSm    mutant: HT at s dropped.        SAT = the closedness/prefixed part alone has models
At k = 1 (s = ⊥, points atoms) AbsMCc is the level-1 WalkHinge.noClosedCycle shape (proved): sanity check.
Configurations are enumerated combinatorially (order data only); for each, one SAT call over φ (one-hot with down-set
shadow, monotone on true covers). Every SAT model replayed by brute force.
usage: python3 absmcc.py k COLS MAXM CORPUS... [part i n]"""
import sys, json, time, collections, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from pysat.solvers import Cadical153
from tight_probe import lattices
argv = sys.argv[1:]; k = int(argv[0]); COLS = argv[1].split(','); MAXM = int(argv[2]); rest = argv[3:]
part = None
if 'part' in rest:
    j = rest.index('part'); part = (int(rest[j + 1]), int(rest[j + 2])); rest = rest[:j] + rest[j + 3:]
print('k', k, 'cols', COLS, 'maxm', MAXM, 'corpus', rest, 'part', part, '| SAT of AbsMCc refutes AbsMCc', flush=True)

def cycles(L):
    n = L.n; le = L.le; h = L.rank; jn = L.join
    P = [p for p in range(n) if h[p] == k]
    adj = {p: [q for q in P if q != p and h[jn[p][q]] == k + 1] for p in P}
    out = []
    def chordless(cyc):
        m = len(cyc)
        for i in range(m):
            lam = jn[cyc[i]][cyc[(i + 1) % m]]
            for j in range(m):
                if j not in (i, (i + 1) % m) and le[cyc[j]][lam]: return False
        return True
    def dfs(path):
        if len(path) >= 3 and path[0] in adj[path[-1]] and path[1] < path[-1] and chordless(path): out.append(list(path))
        if len(path) == MAXM: return
        for q in adj[path[-1]]:
            if q > path[0] and q not in path:
                # prune: the new point must not lie on an earlier line except the last one
                ok = all(not le[q][jn[path[i]][path[i + 1]]] for i in range(len(path) - 1))
                if ok: dfs(path + [q])
    for p in P: dfs([p])
    return out

def solve(L, lines, s, ht):
    n = L.n; le = L.le; h = L.rank; jn = L.join
    ids = {}; S = Cadical153(); add = S.add_clause
    def v(*key):
        if key not in ids: ids[key] = len(ids) + 1
        return ids[key]
    g = lambda A, w: v('g', A, w); U = lambda A, u: v('U', A, u)
    for A in range(n):
        add([g(A, w) for w in range(n)])
        for w in range(n):
            for w2 in range(w + 1, n): add([-g(A, w), -g(A, w2)])
        for u in range(n):
            ls = [g(A, w) for w in range(n) if le[u][w]]
            add([-U(A, u)] + ls); [add([U(A, u), -l]) for l in ls]
    for A in range(n):
        for A2 in L.covers_up[A]:
            for u in range(n): add([-U(A, u), U(A2, u)])
    for lam in lines:
        for w in range(n):
            if not le[w][lam]: add([-g(lam, w)])
        for A in range(n):
            if le[A][lam]: continue
            for w in range(n):
                if le[A][jn[w][lam]]: add([-g(A, w)])
    if ht:
        for B in range(n):
            if h[B] >= k + 2:
                for w in range(n):
                    if le[w][s]: add([-g(B, w)])
    if not S.solve(): return None
    m = set(l for l in S.get_model() if l > 0)
    return [next(w for w in range(n) if ids[('g', A, w)] in m) for A in range(n)]

def replay(L, phi, lines, s, ht):
    n = L.n; le = L.le; h = L.rank; jn = L.join
    for A in range(n):
        for A2 in range(n):
            if le[A][A2]: assert le[phi[A]][phi[A2]], 'monotone'
    for lam in lines:
        assert le[phi[lam]][lam], 'prefixed'
        for A in range(n):
            if le[A][jn[phi[A]][lam]]: assert le[A][lam], 'closed'
    if ht: assert all(not le[phi[B]][s] for B in range(n) if h[B] >= k + 2), 'HT'

T = collections.Counter(); models = []
for idx, L in enumerate(lattices(rest)):
    if part and idx % part[1] != part[0]: continue
    if L.height < k + 2: continue
    t0 = time.time(); cs = cycles(L); line = [f'cycles={len(cs)}']
    for col in COLS:
        ht = col == 'AbsMCc'; hits = []
        for cyc in cs:
            m = len(cyc); lines = [L.join[cyc[i]][cyc[(i + 1) % m]] for i in range(m)]
            s = cyc[0]
            for q in cyc: s = L.meet[s][q]
            phi = solve(L, lines, s, ht)
            if phi is not None:
                replay(L, phi, lines, s, ht); hits.append((cyc, L.rank[s]))
                if len(hits) == 1: models.append(dict(col=col, idx=idx, sets=L.S, phi=phi, cycle=cyc, lines=lines, s=s, k=k))
        T[col, 'SAT' if hits else 'unsat'] += 1
        line.append(f'{col}:{len(hits)}/{len(cs)}' + (f' e.g.{hits[0]}' if hits else ''))
    print(f'  #{idx} n={L.n} H={L.height} ' + ' '.join(line) + f' {time.time() - t0:.0f}s', flush=True)
print('TOTAL', dict(T), flush=True)
if models: json.dump(models, open('abs_' + '_'.join(COLS) + f'_{k}_' + '_'.join(rest[:5]) + (f'_p{part[0]}' if part else '') + '.json', 'w'))
