"""samples only: witness digraph cycles over every distinct stored model satisfying a(bot)=bot and ZT (any other world).
node = colour c with c <= lam(c) = m in Z;  c => t iff t is a node, t <= m, t high-column, lam(t) != m, no S(m) member <= lam(t)."""
import sys, json, glob, hashlib, collections, mdl
files = []
for pat in sys.argv[1:]: files += glob.glob(pat, recursive=True)
seen = set(); cnt = collections.Counter(); cyc_ex = []
for fn in sorted(set(files)):
    try: data = json.load(open(fn))
    except Exception: continue
    if isinstance(data, dict): data = [data]
    if not isinstance(data, list): continue
    for d in data:
        if not isinstance(d, dict) or 'F' not in d or 'sets' not in d: continue
        try:
            F = d['F'] if isinstance(d['F'], list) else json.loads(d['F'])
            key = hashlib.md5(json.dumps([d['sets'], F]).encode()).hexdigest()
            if key in seen: continue
            seen.add(key); M = mdl.Mdl(d['sets'], F)
        except Exception: continue
        n, le, h, bot, phi = M.n, M.le, M.h, M.bot, M.phi
        if h[M.top] < 3 or any(y != bot and le[y][phi[y]] for y in range(n)) or any(h[y] > 2 for y in M.Z): continue
        try:
            nodes = [c for c in M.cols if M.lam(c) is not None and le[c][M.lam(c)] and M.lam(c) in M.Z]
        except Exception: continue
        E = {}
        for c in nodes:
            m = M.lam(c); S_ = M.S(m)
            E[c] = [t for t in nodes if le[t][m] and t in M.hcs and M.lam(t) != m and not any(le[q][M.lam(t)] for q in S_)]
        cnt["models"] += 1; cnt["withedge"] += any(E.values())
        memo = {}
        def lp(u, st=()):
            if u in st: return 0
            return max([1 + lp(v, st + (u,)) for v in E[u]] or [0])
        if E: cnt[("maxpath", max(lp(u) for u in nodes))] += 1
        col = {}; found = []
        def dfs(u, path):
            col[u] = 1
            for v in E[u]:
                if col.get(v) == 1: found.append(path[path.index(v):] + [v] if v in path else [u, v])
                elif v not in col: dfs(v, path + [v])
            col[u] = 2
        for u in nodes:
            if u not in col: dfs(u, [u])
        if found:
            cnt['cyc'] += 1; cnt[('len', min(len(f) - 1 for f in found))] += 1
            cyc_ex.append(dict(sets=d['sets'], F=F, src=fn, cyc=found[0]))
print(cnt); json.dump(cyc_ex, open('cycall.json', 'w'))
