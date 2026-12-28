"""SAMPLES ONLY. Stored HU_1 models: u = F(⊥,⊤); a(⊥); which y ∈ R_1 have u ≤ a(y), split by kind:
flat y with u ≤ F(y,u) (u post-fixed in row y); flat y with a(y) = ⊤ (bridge); y ≤ a(⊥)."""
import json, sys
for path in sys.argv[1:]:
    m = json.load(open(path)); m = m[0] if isinstance(m, list) else m
    sets = m['sets']; F = m['F']; n = len(sets)
    le = [[(sets[i] & sets[j]) == sets[i] for j in range(n)] for i in range(n)]
    h = [None] * n
    for i in sorted(range(n), key=lambda i: bin(sets[i]).count('1')):
        bl = [j for j in range(n) if le[j][i] and j != i]; h[i] = 0 if not bl else 1 + max(h[j] for j in bl)
    top = max(range(n), key=lambda i: h[i])
    if not all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n) if h[B] >= 4 and le[s][B]): continue
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    u = F[0][top]; a0 = a(0)
    flat = [y for y in range(n) if F[0][y] == 0]
    R1 = [y for y in range(n) if y in flat or le[y][a0] or any(le[y][g] for g in flat)]
    W = [y for y in R1 if le[u][a(y)]]
    post = [y for y in flat if le[u][F[y][u]]]; br = [y for y in flat if a(y) == top]; bel = [y for y in W if le[y][a0]]
    print(path.split('/')[-1][:36], 'u', u, 'h', h[u], 'a(⊥)', a0, h[a0], '| W', len(W), 'post-u', post[:5], 'bridges', len(br), 'W∩↓a(⊥)', bel[:4], 'atoms in W', [y for y in W if h[y] == 1])
