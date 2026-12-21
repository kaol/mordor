"""brief380 vrf380.py: independent brute-force checker written from the statements (no code shared with cc380 or
vrf375/vrf378; the lattice is rebuilt from the bitmask sets here).
For each model (sets, F, k): monotonicity of F in both arguments; a x = gfp of row x (Kleene from ⊤), b y = lfp of
column y (Kleene from ⊥); stages R_0 = ↓⊥, R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j)); HU_j (HT at s with h s <= j at
columns B >= s, h B >= k+2); λ_q (first point of height <= k+1 on row q's descent from ⊤); rows (h q = k, q < λ_q);
edges c -> e (e != c, e <= λ_c, λ_e != λ_c); every simple cycle; for k = 2: bridges (F(⊥,r) = ⊥, F(r,⊤) = ⊤), bare
edges (no bridge below λ_c ⊔ λ_e), TallJoinBridge(2) (a bare edge whose join has height >= k+3 fails it), the longest run of consecutive bare edges on a simple cycle (BareIsolation(2) fails
iff >= 2), whether some cycle is all bare (EdgeJoinBridge(2) fails iff so); HighFull (non-full x < ⊤ of height
>= k+2, and of height >= k+1); a ⊥, b ⊤; full rows of R_{k-1} below lines / edge joins (EJF, EJFl at any k).
usage: python3 vrf380.py FILE.json ...   (a list of models or one model)"""
import json, sys

def lattice(sets):
    n = len(sets)
    le = [[(sets[i] & ~sets[j]) == 0 for j in range(n)] for i in range(n)]
    def join(i, j):
        ub = [t for t in range(n) if le[i][t] and le[j][t]]
        m = [t for t in ub if all(le[t][u] for u in ub)]
        assert len(m) == 1; return m[0]
    J = [[join(i, j) for j in range(n)] for i in range(n)]
    bot = [i for i in range(n) if all(le[i][j] for j in range(n))][0]
    top = [i for i in range(n) if all(le[j][i] for j in range(n))][0]
    # height = length of the longest chain from ⊥ (edge-height rank)
    order = sorted(range(n), key=lambda i: bin(sets[i]).count('1'))
    h = [0] * n
    for j in order:
        h[j] = max([h[i] + 1 for i in range(n) if i != j and le[i][j]] or [0])
    return n, le, J, bot, top, h

def check(m):
    sets, F, k = m['sets'], m['F'], m['k']
    n, le, J, bot, top, h = lattice(sets)
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n):
                    assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'F not monotone'
    def a(x):
        u = top
        while F[x][u] != u: u = F[x][u]
        return u
    def b(y):
        u = bot
        while F[u][y] != u: u = F[u][y]
        return u
    down = lambda G: {w for w in range(n) if any(le[w][g] for g in G)}
    R = [down({bot})]
    for _ in range(k + 1):
        D = R[-1]; R.append(down(D | {a(x) for x in D} | {y for y in range(n) if b(y) in D}))
    HU = [all(not le[F[s][B]][s] for s in range(n) if h[s] <= j for B in range(n) if h[B] >= k + 2 and le[s][B])
          for j in range(k)]
    def lam(q):
        u = top
        for _ in range(4 * n):
            if h[u] <= k + 1: return u
            u = F[q][u]
        return None
    rows = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    cycles = []
    def dfs(s0, path, seen):
        for e in E[path[-1]]:
            if e == s0: cycles.append(list(path))
            elif e > s0 and e not in seen:
                seen.add(e); path.append(e); dfs(s0, path, seen); path.pop(); seen.discard(e)
    for s0 in rows: dfs(s0, [s0], {s0})
    out = dict(n=n, k=k, H=h[top], HU=HU, aBot=a(bot), bTop_is_top=(b(top) == top), top_stage=next((j for j in range(len(R)) if top in R[j]), None),
               ncycles=len(cycles), shortest=min((len(c) for c in cycles), default=None))
    fullrows = [r for r in R[k - 1] if F[r][top] == top]
    bad_edge = lambda c, e: not any(le[r][J[lam(c)][lam(e)]] for r in fullrows)
    bad_line = lambda c: not any(le[r][lam(c)] for r in fullrows)
    out['EJF_fails'] = any(all(bad_edge(cy[i], cy[(i + 1) % len(cy)]) for i in range(len(cy))) for cy in cycles)
    out['EJFl_fails'] = any(all(bad_line(c) for c in cy) for cy in cycles)
    if k == 2:
        brs = [r for r in range(n) if F[bot][r] == bot and F[r][top] == top]
        bare = lambda c, e: not any(le[r][J[lam(c)][lam(e)]] for r in brs)
        run = 0; ex = None; allbare = False; onebare = False
        for cy in cycles:
            bs = [bare(cy[i], cy[(i + 1) % len(cy)]) for i in range(len(cy))]
            onebare |= any(bs); allbare |= all(bs)
            cur = 0
            for bb in bs + bs:
                cur = cur + 1 if bb else 0
                if min(cur, len(cy)) > run: run = min(cur, len(cy)); ex = (cy, [int(t) for t in bs])
        tall = any(bare(cy[i], cy[(i + 1) % len(cy)]) and h[J[lam(cy[i])][lam(cy[(i + 1) % len(cy)])]] >= k + 3
                   for cy in cycles for i in range(len(cy)))
        out.update(TallJoinBridge_fails=tall, nbridges=len(brs), max_consecutive_bare=run, BareIsolation_fails=(run >= 2), EJB_fails=allbare,
                   everyedge_fails=onebare, example=ex)
    out['nonfull_ge_k2'] = [x for x in range(n) if x != top and h[x] >= k + 2 and F[x][top] != top]
    out['nonfull_ge_k1'] = len([x for x in range(n) if x != top and h[x] >= k + 1 and F[x][top] != top])
    return out

if __name__ == '__main__':
    for fn in sys.argv[1:]:
        M = json.load(open(fn)); Ms = M if isinstance(M, list) else [M]
        for m in Ms:
            if isinstance(m, dict) and 'F' in m:
                print(fn.split('/')[-1], m.get('col'), m.get('idx'), check(m), flush=True)
