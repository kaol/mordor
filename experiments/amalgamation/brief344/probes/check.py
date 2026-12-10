"""Independent definitional checker (brief run 37). Reads {sets, F} JSON; recomputes everything from the definitions:
L = the given family of bitmask sets ordered by inclusion (must be a lattice with bottom sets[0], top sets[-1]);
F monotone in both arguments; a(x) = gfp F(x, .) (descent from top), b(y) = lfp F(., y) (ascent from bottom);
R_0 = {z <= bot}, R_{k+1} = down(R_k ∪ a(R_k) ∪ {y : b(y) ∈ R_k}); h = longest chain from bottom;
good(g) = g <= a(g) or the row-g descent from top passes through g; diag(r) = r <= F(r, r).
Prints the stage pattern and evaluates: BackGood1(k), BackGood(j,m), DiagFree(k), RestartGood(k).
  python3 -I check.py MODEL.json"""
import sys, json
M = json.load(open(sys.argv[1])); S = M['sets']; F = M['F']; n = len(S)
le = [[(S[i] & ~S[j]) == 0 for j in range(n)] for i in range(n)]
bot = min(range(n), key=lambda i: bin(S[i]).count('1')); top = max(range(n), key=lambda i: bin(S[i]).count('1'))
assert all(le[bot][i] and le[i][top] for i in range(n)), 'not bounded'
for i in range(n):
    for j in range(n):
        ub = [t for t in range(n) if le[i][t] and le[j][t]]; mins = [t for t in ub if all(le[t][u] for u in ub)]
        assert len(mins) == 1, 'no join'
for x in range(n):
    for x2 in range(n):
        if le[x][x2]:
            for y in range(n):
                for y2 in range(n):
                    if le[y][y2]: assert le[F[x][y]][F[x2][y2]], 'F not monotone'
h = [0] * n
for i in sorted(range(n), key=lambda i: bin(S[i]).count('1')):
    h[i] = max([h[j] + 1 for j in range(n) if le[j][i] and j != i] or [0])
def a(x):
    y = top
    while F[x][y] != y: y = F[x][y]
    return y
def b(y):
    x = bot
    while F[x][y] != x: x = F[x][y]
    return x
def desc(p):
    v = top; seen = []
    while v not in seen: seen.append(v); v = F[p][v]
    return seen
good = lambda g: le[g][a(g)] or g in desc(g)
R = [{z for z in range(n) if le[z][bot]}]
for _ in range(n + 2):
    D = R[-1]; gen = D | {a(x) for x in D} | {y for y in range(n) if b(y) in D}
    R.append({z for z in range(n) if any(le[z][g] for g in gen)})
tight = lambda k: all(h[z] <= k for z in R[k])
K = next(k for k in range(len(R)) if top in R[k])
print(f'|L|={n} H={h[top]} top enters at stage {K}; pattern R_0..R_{K}:', ''.join('T' if tight(k) else 'n' for k in range(K + 1)))
print('a(bot) =', a(bot), '(bot)' if a(bot) == bot else '')
def backgood(j, m):
    if top in R[j + m] or not tight(j + m): return None
    return [g for g in R[j] if g != top and h[g] >= j and good(g)]
for k in range(1, K):
    bg = backgood(k, 1)
    if bg is not None: print(f'BackGood1({k}) hypotheses hold; good g in R_{k}, h>={k}:', bg)
for j in range(1, K):
    for m in range(2, K - j + 1):
        bg = backgood(j, m)
        if bg is not None: print(f'BackGood({j},{m}) hypotheses hold; good g in R_{j}, h>={j}:', bg, '<-- FAILS' if not bg else '')
for k in range(2, K):
    df = not any(z in R[i] and h[z] >= i and z != top and le[z][F[z][z]] for i in range(1, k) for z in range(n))
    print(f'DiagFree({k}):', df)
for k in range(0, K):
    if top not in R[k + 2] and tight(k + 1) and not tight(k):
        gs = [p for p in R[k + 1] if h[p] == k + 1 and good(p)]
        print(f'RestartGood({k}) hypotheses hold; good tops of R_{k+1}:', gs, '<-- FAILS' if not gs else '')
print('stages:', [min(k for k in range(len(R)) if z in R[k]) for z in range(n)])
print('heights:', h)
