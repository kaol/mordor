"""brief385 anat385.py: brute-force anatomy of stored k = 2 models (independent of the SAT testers; own lattice code).
For each model: worlds (HU_0, HU_1, cycle above an atom), u = F(⊥,⊤), W = F(u,⊤), u flat; trace-HT cycle set
S = largest successor-closed set of rows whose trace atoms (atoms ≤ c ⊓ u) all satisfy HT-up; for S and for each
simple cycle inside the rows: lines, join of lines (JoinTop), rows ≤ W, rows certified by edge_le_hubImage (an
in-edge p -> c, from ANY row p, with an atom t ≤ p ⊓ c ⊓ u), bridge lines. A failing line on a fixed model is exact
for that model; a holding line is not evidence."""
import json, sys, itertools
def lat(sets):
    n = len(sets); le = [[(sets[i] & ~sets[j]) == 0 for j in range(n)] for i in range(n)]
    idx = {s: i for i, s in enumerate(sets)}
    meet = [[idx[sets[i] & sets[j]] for j in range(n)] for i in range(n)]
    def jn(i, j):
        c = [t for t in range(n) if le[i][t] and le[j][t]]
        return min(c, key=lambda t: sum(le[x][t] for x in range(n)))
    join = [[jn(i, j) for j in range(n)] for i in range(n)]
    h = [0] * n
    order = sorted(range(n), key=lambda i: sum(le[x][i] for x in range(n)))
    for j in order:
        h[j] = max([h[i] + 1 for i in range(n) if i != j and le[i][j]] or [0])
    top = max(range(n), key=lambda i: sum(le[x][i] for x in range(n)))
    return n, le, meet, join, h, top
def analyse(m, name, k=2, verbose=True):
    n, le, meet, join, h, top = lat(m['sets']); F = m['F']
    assert all(le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n))
    HTup = lambda t: all(not le[F[t][B]][t] for B in range(n) if h[B] >= k + 2 and le[t][B])
    hu0 = HTup(0); hu1 = all(HTup(t) for t in range(n) if h[t] <= 1)
    def lam(q):
        z = top
        for _ in range(n + 2):
            if h[z] <= k + 1: return z
            z = F[q][z]
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [e for e in X if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in X}
    def core(V):
        V = set(V)
        while True:
            T = {c for c in V if any(e in V for e in E[c])}
            if T == V: return V
            V = T
    atoms = [t for t in range(n) if h[t] == 1]
    above_atom = any(core([q for q in X if le[t][q]]) for t in atoms)
    u = F[0][top]; W = F[u][top]; flat = lambda r: F[0][r] == 0; full = lambda r: F[r][top] == top
    tr = lambda c: [t for t in atoms if le[t][c] and le[t][u]]
    good = [c for c in X if all(HTup(t) for t in tr(c))]
    S = sorted(core(good)); Sall = sorted(core(X))
    def cert(c):  # edge_le_hubImage: some row p (any) with edge p -> c and an atom t <= p ⊓ c ⊓ u (HT at t holds: t trace atom of c)
        return [p for p in X if c in E[p] and any(le[t][p] for t in tr(c))]
    def jl(V):
        z = 0
        for c in V: z = join[z][lam(c)]
        return z
    out = dict(name=name, n=n, HU0=hu0, HU1=hu1, cyc_above_atom=above_atom, u=u, hu=h[u], u_flat=flat(u), W=W, hW=h[W],
               FullU=W == top, S=S, Sall=Sall)
    if S:
        out.update(S_join=jl(S), S_joinTop=jl(S) == top, rows_le_W=all(le[c][W] for c in S), lines_le_W=all(le[lam(c)][W] for c in S),
                   uncert=[c for c in S if not le[c][u] and not cert(c)], uncertS=[c for c in S if not le[c][u] and not [p for p in cert(c) if p in S]],
                   bridge_lines=[c for c in S if flat(lam(c)) and full(lam(c))])
    if verbose:
        print(name, {kk: vv for kk, vv in out.items() if kk not in ('name',)})
    return out, (n, le, meet, join, h, top, F, X, E, lam, u, W, tr, HTup)
if __name__ == '__main__':
    for fn in sys.argv[1:]:
        ms = json.load(open(fn)); ms = ms if isinstance(ms, list) else [ms]
        for i, m in enumerate(ms):
            if m.get('k', 2) != 2: continue
            try: analyse(m, fn.split('/')[-1] + (f'[{i}]' if len(ms) > 1 else ''))
            except AssertionError as ex: print(fn, 'ASSERT', ex)
