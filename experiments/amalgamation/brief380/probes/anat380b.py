"""brief380 anat380b.py (SAMPLES ONLY, design aid): which operator-produced points are bridges, per core edge c -> e of
the banked k = 2 HU_1 cycle models. Candidates: b J, F(c,J), F(e,J), F(J,⊥)... and, globally, u1 = F(⊥,⊤) and the
column-⊤ ascent; plus HighFull (every h >= 4 element full) and whether R_2 contains every line."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/verdict375'); import vrf375
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
B = '/home/user/mordor/experiments/amalgamation/bank/'
ALL = 'all' in sys.argv
for ent in json.load(open(B + 'index.json')):
    m = json.load(open(B + ent['file'])); m = m if isinstance(m, dict) else next((x for x in m if isinstance(x, dict) and 'F' in x), None)
    if not m or m.get('k') != 2: continue
    try: d = vrf375.run(m['sets'], m['F'], 2)
    except Exception: continue
    if d['shortest'] is None or (not ALL and not d['HU'][1]): continue
    L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join; mt = L.meet
    def lam(x):
        u = top
        for _ in range(n + 2):
            if h[u] <= 3: return u
            u = F[x][u]
    def a(x):
        u = top
        while F[x][u] != u: u = F[x][u]
        return u
    def b(y):
        u = 0
        while F[u][y] != u: u = F[u][y]
        return u
    flat = lambda r: F[0][r] == 0; full = lambda r: F[r][top] == top; br = lambda r: flat(r) and full(r)
    Xs = [q for q in range(n) if h[q] == 2 and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in Xs if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in Xs}
    V = set(Xs)
    while True:
        T = {c for c in V if any(e in V for e in E[c])}
        if T == V: break
        V = T
    edges = [(c, e) for c in sorted(V) for e in E[c] if e in V]
    R1 = {w for w in range(n) if flat(w)}
    R2 = {w for w in range(n) if any(le[w][z] for z in (R1 | {a(x) for x in R1} | {y for y in range(n) if b(y) in R1}))}
    cnt = {}
    for c, e in edges:
        J = jn[lam(c)][lam(e)]
        cand = dict(bJ=b(J), FcJ=F[c][J], FeJ=F[e][J], FJlc=F[J][lam(c)], FlcJ=F[lam(c)][J], FleJ=F[lam(e)][J],
                    Jm_u1=mt[J][F[0][top]], bLc=b(lam(c)), FJe=F[J][e])
        for kk, z in cand.items(): cnt.setdefault(kk, []).append(int(br(z)))
    u1 = F[0][top]
    print(f'{ent["file"][:36]:36} HighFull={int(all(full(x) for x in range(n) if h[x] >= 4))} u1 bridge={int(br(u1))} '
          f'lines⊆R2={int(all(lam(c) in R2 for c in V))} rows⊆R2={int(all(c in R2 for c in V))} '
          + ' '.join(f'{kk}:{sum(v)}/{len(v)}' for kk, v in cnt.items()))
