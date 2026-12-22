"""brief382 bankreplay382.py -- exact replay on FIXED stored models (bank + given files). A failing line refutes a
statement exactly; a holding line is NOT support (bank only).
Per k = 2 model: HU_0, HU_1, a cycle?, cycle above an atom?, all-bare simple cycle?, u = F(⊥,⊤), u full?, u flat?,
row-⊥ descent length, pins (atom p = b(B), high B ≥ p), and the global statements of brief382:
  FullU     : a cycle exists ⟹ F(u,⊤) = ⊤                         (lead's HU_1 form)
  BareU     : an all-bare simple cycle exists ⟹ F(u,⊤) ≠ ⊤         (lead's relaxed form; contrapositive of UFullBridge)
  UBelowJ   : some edge of every simple cycle has u ≤ J
  PinBelowU : every pin atom lies below u (theorem under HU_0: p = F(⊥,B) ≤ F(⊥,⊤))
usage: python3 bankreplay382.py FILE.json ...   (default: every bank entry)"""
import json, sys, os
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
BANK = '/home/user/mordor/experiments/amalgamation/bank'

def stats(m):
    k = m['k']
    if k != 2: return None
    F = m['F']; L = ss.Lat(m['sets']); n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join; mt = L.meet; bot = 0
    def a(x):
        u = top
        for _ in range(4 * n):
            if F[x][u] == u: return u
            u = F[x][u]
    def b(y):
        u = bot
        for _ in range(4 * n):
            if F[u][y] == u: return u
            u = F[u][y]
    A = [a(x) for x in range(n)]; Bv = [b(y) for y in range(n)]
    def lam(q):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[q][u]
    rows = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    def core(V):
        V = set(V)
        while True:
            T = {c for c in V if any(e in V for e in E[c])}
            if T == V: return V
            V = T
    cyc_any = bool(core(rows))
    above_atom = any(core([q for q in rows if le[t][q]]) for t in range(n) if h[t] == 1)
    hu0 = all(Bv[B] != bot for B in range(n) if h[B] >= k + 2)
    hu1 = all(not le[F[x][y]][x] for x in range(n) if h[x] <= 1 for y in range(n) if h[y] >= k + 2 and le[x][y])
    u = F[bot][top]; ufull = A[u] == top; uflat = Bv[u] == bot
    desc = [top]
    while F[bot][desc[-1]] != desc[-1] and len(desc) < n + 2: desc.append(F[bot][desc[-1]])
    bridge = [r for r in range(n) if Bv[r] == bot and A[r] == top]
    pins = [(Bv[B], B) for B in range(n) if h[B] >= k + 2 and h[Bv[B]] == 1 and le[Bv[B]][B]]
    cyc = []
    if cyc_any and len(rows) <= 40:
        def dfs(p):
            if len(cyc) > 4000: return
            for e in E[p[-1]]:
                if e == p[0] and len(p) >= 2: cyc.append(tuple(p))
                elif e not in p and e > p[0]: dfs(p + [e])
        for s in rows: dfs([s])
    J = lambda c, e: jn[lam(c)][lam(e)]
    bare = lambda c, e: not any(le[r][J(c, e)] for r in bridge)
    eds = lambda cy: list(zip(cy, cy[1:] + cy[:1]))
    allbare = [cy for cy in cyc if all(bare(*p) for p in eds(cy))]
    ubelow = all(any(le[u][J(*p)] for p in eds(cy)) for cy in cyc) if cyc else None
    return dict(n=n, hu0=hu0, hu1=hu1, cycle=cyc_any, above_atom=above_atom, nsimple=len(cyc), allbare=len(allbare),
                u=u, hu=h[u], ufull=ufull, uflat=uflat, desclen=len(desc) - 1, nbridge=len(bridge),
                pins=len(pins), pin_below_u=all(le[p][u] for p, _ in pins), ubelowJ=ubelow)

files = sys.argv[1:] or [os.path.join(BANK, e['file']) for e in json.load(open(os.path.join(BANK, 'index.json')))]
for f in files:
    try:
        ms = json.load(open(f))
    except Exception as ex:
        continue
    ms = ms if isinstance(ms, list) else [ms]
    for i, m in enumerate(ms):
        if not isinstance(m, dict) or 'F' not in m or m.get('k') != 2: continue
        s = stats(m)
        if s is None or not s['cycle']: continue
        flags = []
        if s['cycle'] and s['hu1'] and not s['ufull']: flags.append('FullU-FAIL')
        if s['allbare'] and s['ufull']: flags.append('BareU-FAIL')
        if s['ubelowJ'] is False: flags.append('UBelowJ-FAIL')
        if not s['pin_below_u'] and s['hu0']: flags.append('PinBelowU-FAIL')
        print(os.path.basename(f)[:46].ljust(46), i, ' '.join(f'{k}={v}' for k, v in s.items()), '|', ' '.join(flags) or '-', flush=True)
