"""brief380 anat380f.py (anatomy of fixed models; no search; NOT evidence): line types on cycles.
type(x) = 'B' bridge (flat & full), 'L' flat only (F(bot,x)=bot), 'U' full only (F(x,top)=top), 'N' neither.
Per k=2 model with HU_1 and a cycle: the line types of all cycle rows, the (source,target) line types of every bare
edge, whether every line is flat or full (LineDichotomy), and for each line lam_e with e -> f: F(bot,lam_e) <= e meet f."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief380/probes')
from vrf380 import lattice
B = '/home/user/mordor/experiments/amalgamation/bank/'
files = [B + e['file'] for e in json.load(open(B + 'index.json'))] + sys.argv[1:]
from collections import Counter
tot = Counter()
for fn in files:
    m = json.load(open(fn)); m = m if isinstance(m, dict) else next((x for x in m if isinstance(x, dict) and 'F' in x), None)
    if not m or 'F' not in m or 'k' not in m or int(m['k']) != 2: continue
    sets, F, k = m['sets'], m['F'], 2
    n, le, J, bot, top, h = lattice(sets)
    if not all(not le[F[s][Bc]][s] for s in range(n) if h[s] <= 1 for Bc in range(n) if h[Bc] >= 4 and le[s][Bc]): continue
    def lam(q):
        u = top
        for _ in range(4 * n):
            if h[u] <= 3: return u
            u = F[q][u]
    rows = [q for q in range(n) if h[q] == 2 and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    cyc = []
    def dfs(s0, p, seen):
        for e in E[p[-1]]:
            if e == s0: cyc.append(list(p))
            elif e > s0 and e not in seen: seen.add(e); p.append(e); dfs(s0, p, seen); p.pop(); seen.discard(e)
    for s0 in rows: dfs(s0, [s0], {s0})
    if not cyc: continue
    T = lambda x: {(1, 1): 'B', (1, 0): 'L', (0, 1): 'U', (0, 0): 'N'}[(int(F[bot][x] == bot), int(F[x][top] == top))]
    brs = [r for r in range(n) if F[bot][r] == bot and F[r][top] == top]
    onc = sorted({c for cy in cyc for c in cy})
    lt = ''.join(T(lam(c)) for c in onc)
    bare = Counter()
    for cy in cyc:
        for i, c in enumerate(cy):
            e = cy[(i + 1) % len(cy)]
            if not any(le[r][J[lam(c)][lam(e)]] for r in brs): bare[T(lam(c)) + T(lam(e))] += 1
    tot.update(bare)
    print(f"{fn.split('/')[-1][:44]:44} cycrows={len(onc):2} linetypes={lt} dichotomy={'N' not in lt} bare(src,tgt)={dict(bare)}")
print('TOTAL bare edge line-type pairs (edge counted once per simple cycle):', dict(tot))
