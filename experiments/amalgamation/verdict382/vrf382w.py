"""§34.3z³⁸² vrf382w.py (worker): brute-force replay, written from the statements, independent of cc382/ej382/vrf382.
Per model: monotone?, HU_0, HU_1, u = F(⊥,⊤) and h u, bridges below u (HubBridge), row-⊥ descent.
Per simple cycle C (edges c->e: e != c, e <= λ_c, λ_e != λ_c; chords = such edges between members of C):
  above_atom (all rows above one atom), traces c ⊓ u, v_C = ⋁ traces and h v_C, TraceFull (v_C = u),
  UJoin (some edge or chord join >= u), VJoin (>= v_C), UJB (some edge/chord with u <= J and a bridge <= J),
  EJB (some edge/chord with a bridge <= J), allbare_edges (every cycle edge bare).
usage: python3 vrf382w.py FILE.json ..."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
def check(m):
    k = m['k']; F = m['F']; L = ss.Lat(m['sets']); n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join; mt = L.meet
    bot = [x for x in range(n) if h[x] == 0][0]
    mono = all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n) for y2 in range(n) if le[y][y2])
    HT = lambda s: not any(h[B] >= k + 2 and le[s][B] and le[F[s][B]][s] for B in range(n))
    hu0 = HT(bot); hu1 = all(HT(s) for s in range(n) if h[s] <= 1)
    u = F[bot][top]
    def lam(q):
        z = top
        for _ in range(n + 2):
            if h[z] <= k + 1: return z
            z = F[q][z]
    rows = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    edge = lambda c, e: e != c and le[e][lam(c)] and lam(e) != lam(c)
    bridge = [r for r in range(n) if F[bot][r] == bot and F[r][top] == top]
    desc = [top]
    while F[bot][desc[-1]] != desc[-1] and len(desc) < n + 2: desc.append(F[bot][desc[-1]])
    atoms = [a for a in range(n) if h[a] == 1]
    cyc = set()
    def dfs(p):
        for e in rows:
            if not edge(p[-1], e): continue
            if e == p[0] and len(p) >= 2: cyc.add(tuple(p))
            elif e not in p and e > p[0]: dfs(p + [e])
    for s in rows: dfs([s])
    glob = dict(mono=mono, HU0=hu0, HU1=hu1, u=u, h_u=h[u], bridges_le_u=[r for r in bridge if le[r][u]], botdesc=desc,
                ncyc=len(cyc))
    out = []
    for cy in sorted(cyc):
        pairs = [(c, e) for c in cy for e in cy if edge(c, e)]
        ed = list(zip(cy, cy[1:] + cy[:1]))
        tr = [mt[c][u] for c in cy]; v = bot
        for t in tr: v = jn[v][t]
        J = lambda c, e: jn[lam(c)][lam(e)]
        out.append(dict(cycle=cy, above_atom=any(all(le[a][c] for c in cy) for a in atoms), traces=tr, v=v, h_v=h[v],
                        TraceFull=(v == u), UJoin=any(le[u][J(c, e)] for c, e in pairs), VJoin=any(le[v][J(c, e)] for c, e in pairs),
                        UJB=any(le[u][J(c, e)] and any(le[r][J(c, e)] for r in bridge) for c, e in pairs),
                        EJB=any(any(le[r][J(c, e)] for r in bridge) for c, e in pairs),
                        allbare_edges=all(not any(le[r][J(c, e)] for r in bridge) for c, e in ed)))
    return glob, out
for f in sys.argv[1:]:
    ms = json.load(open(f)); ms = ms if isinstance(ms, list) else [ms]
    for m in ms:
        g, cs = check(m); print(f.split('/')[-1][:60], g)
        for r in cs: print('   ', r)
