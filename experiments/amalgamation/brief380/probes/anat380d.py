"""brief380 anat380d.py (exact bank replay on fixed models; a refutation of a for-all statement in a banked model is
exact): over every simple cycle of the core of each banked k = 2 HU_1 cycle model, the bare edges (no bridge below
λ_c ⊔ λ_e): the longest run of consecutive bare edges and the largest number of bare edges on one cycle."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/verdict375'); import vrf375
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
B = '/home/user/mordor/experiments/amalgamation/bank/'
WORLD = sys.argv[1] if len(sys.argv) > 1 else 'HU1'
for ent in json.load(open(B + 'index.json')):
    m = json.load(open(B + ent['file'])); m = m if isinstance(m, dict) else next((x for x in m if isinstance(x, dict) and 'F' in x), None)
    if not m or m.get('k') != 2: continue
    try: d = vrf375.run(m['sets'], m['F'], 2)
    except Exception: continue
    if d['shortest'] is None: continue
    if WORLD == 'HU1' and not d['HU'][1]: continue
    L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join
    def lam(x):
        u = top
        for _ in range(n + 2):
            if h[u] <= 3: return u
            u = F[x][u]
    br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
    Xs = [q for q in range(n) if h[q] == 2 and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in Xs if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in Xs}
    bare = lambda c, e: not any(le[r][jn[lam(c)][lam(e)]] for r in br)
    cycles = []
    def dfs(start, path, seen):
        for e in E[path[-1]]:
            if e == start: cycles.append(list(path))
            elif e > start and e not in seen: seen.add(e); path.append(e); dfs(start, path, seen); path.pop(); seen.discard(e)
    for s in Xs: dfs(s, [s], {s})
    best_run, best_cnt, ex = 0, 0, None
    for cy in cycles:
        bs = [bare(cy[i], cy[(i + 1) % len(cy)]) for i in range(len(cy))]
        cnt = sum(bs); run = 0; cur = 0
        for b in bs + bs:
            cur = cur + 1 if b else 0; run = max(run, min(cur, len(cy)))
        if (run, cnt) > (best_run, best_cnt): best_run, best_cnt, ex = run, cnt, (cy, bs)
    print(f'{ent["file"][:38]:38} cycles={len(cycles):4} max consecutive bare={best_run} max bare on a cycle={best_cnt}' + (f' e.g. {ex[0]} bare={[int(b) for b in ex[1]]}' if ex else ''))
