"""§34.3z³⁷⁸ anat378.py (samples only): on banked k = 2 models with HU_1 and a cycle, the flat set Φ = {r : F(⊥,r) = ⊥}
(a down-set), its maximal elements M and which are full (F(r,⊤) = ⊤); bridges; the lines of the core and of the shortest
cycle; whether a bridge lies below the join of an edge's two lines, of any two lines; heights of those joins."""
import json, sys
sys.path.insert(0, '../verdict375'); import vrf375
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
I = json.load(open('../bank/index.json'))
for ent in I:
    m = json.load(open('../bank/' + ent['file']))
    if isinstance(m, list): m = next((x for x in m if isinstance(x, dict) and 'F' in x), None)
    if not isinstance(m, dict) or m.get('k') != 2 or 'F' not in m: continue
    try: d = vrf375.run(m['sets'], m['F'], 2)
    except Exception as ex: continue
    if not d['HU'][1] or d['shortest'] is None: continue
    L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join if hasattr(L, 'join') else L.jn
    def lam(x):
        u = top
        for _ in range(n + 2):
            if h[u] <= 3: return u
            u = F[x][u]
    Phi = [r for r in range(n) if F[0][r] == 0]
    M = [r for r in Phi if not any(r != s and le[r][s] for s in Phi)]
    full = lambda r: F[r][top] == top
    B = [r for r in Phi if full(r)]
    cyc = d['shortest']; lines = [lam(c) for c in cyc]
    E = [(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))]
    ej = [jn[lam(c)][lam(e)] for c, e in E]
    allj = [jn[lines[i]][lines[j]] for i in range(len(lines)) for j in range(i + 1, len(lines))]
    bot_desc = []; u = top
    for _ in range(n + 2):
        bot_desc.append(u)
        if F[0][u] == u: break
        u = F[0][u]
    print(ent['file'][:38].ljust(38), 'n', n, '|M|', len(M), 'M full', sum(full(r) for r in M), 'M h', sorted(h[r] for r in M),
          '|B|', len(B), 'Bmax h', max((h[r] for r in B), default=None),
          '| edge joins h', sorted(h[z] for z in ej), 'B≤edgejoin', any(le[b][z] for b in B for z in ej if z != top),
          'B≤pairjoin<⊤', any(le[b][z] for b in B for z in allj if z != top), '| botdesc h', [h[x] for x in bot_desc])

print('--- per-edge')
for ent in I:
    m = json.load(open('../bank/' + ent['file']))
    if isinstance(m, list): m = next((x for x in m if isinstance(x, dict) and 'F' in x), None)
    if not isinstance(m, dict) or m.get('k') != 2 or 'F' not in m: continue
    try: d = vrf375.run(m['sets'], m['F'], 2)
    except Exception: continue
    if not d['HU'][1] or d['shortest'] is None: continue
    L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join
    def lam(x):
        u = top
        for _ in range(n + 2):
            if h[u] <= 3: return u
            u = F[x][u]
    B = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
    # all cycles' edges: use the core's edge relation
    Xs = [q for q in range(n) if h[q] == 2 and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    Ed = {c: [e for e in Xs if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in Xs}
    V = set(Xs)
    while True:
        T = {c for c in V if any(e in V for e in Ed[c])}
        if T == V: break
        V = T
    edges = [(c, e) for c in V for e in Ed[c] if e in V]
    cyc = d['shortest']; ce = [(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))]
    def kind(c, e):
        z = jn[lam(c)][lam(e)]
        bs = [b for b in B if le[b][z]]
        new = [b for b in bs if not le[b][lam(c)] and not le[b][lam(e)]]
        return bool(bs), bool(new)
    kc = [kind(c, e) for c, e in ce]; ka = [kind(c, e) for c, e in edges]
    lineB = [any(le[b][lam(c)] for b in B) for c in cyc]
    print(ent['file'][:34].ljust(34), 'cyc edges with B below join', sum(a for a, _ in kc), '/', len(kc), 'needing both', sum(b for _, b in kc),
          '| core edges', sum(a for a, _ in ka), '/', len(ka), '| lines with B below', sum(lineB), '/', len(cyc))
