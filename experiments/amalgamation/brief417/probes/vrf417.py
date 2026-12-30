"""brief417 vrf417.py -- independent brute-force checker, written from the statements (not from bk417's clauses).

Reads a model JSON {sets, F, S?} (F[x][y] = index into sets).  Order = subset order on the sets; the script checks that
the sets form a lattice (every pair has a least upper bound and a greatest lower bound among the sets) and that F is
monotone in both arguments.  Height = length of the longest chain from bottom (computed from the order, not popcount).
a(x) = gfp of F(x,.) by Kleene descent from top; b(y) = lfp of F(.,y) by Kleene ascent from bottom.
R_0 = {bot}, R_{j+1} = down-closure of R_j u a(R_j) u b^{-1}(R_j).  k = 2.
Rows: height-2 q; descent d_0 = top, d_{i+1} = F(q, d_i); lam_q = first d_i with height <= 3; X = {q : q < lam_q}.
Edge c -> e: c, e in X, e != c, e <= lam_c, lam_e != lam_c.  Cycle set: nonempty S within X, every member with an
out-edge into S.  Prints every world clause used in brief417 and the witnesses of the brief's candidate statements.
Usage: python3 vrf417.py MODEL.json [S as comma list to override]
"""
import sys, json, itertools
K = int(__import__('os').environ.get('K', '2'))
d = json.load(open(sys.argv[1])); sets = d['sets']; F = d['F']; n = len(sets)
le = [[(sets[a] | sets[b]) == sets[b] for b in range(n)] for a in range(n)]
bot = [a for a in range(n) if all(le[a][b] for b in range(n))]; top = [a for a in range(n) if all(le[b][a] for b in range(n))]
assert len(bot) == 1 and len(top) == 1; bot, top = bot[0], top[0]
def lub(a, b):
    ub = [c for c in range(n) if le[a][c] and le[b][c]]
    l = [c for c in ub if all(le[c][x] for x in ub)]; assert len(l) == 1; return l[0]
def glb(a, b):
    lb = [c for c in range(n) if le[c][a] and le[c][b]]
    g = [c for c in lb if all(le[x][c] for x in lb)]; assert len(g) == 1; return g[0]
JN = [[lub(a, b) for b in range(n)] for a in range(n)]
for a in range(n):
    for b in range(n): glb(a, b)
for x in range(n):
    for x2 in range(n):
        if le[x][x2]:
            for y in range(n):
                assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'F not monotone'
ht = {}
def height(a):
    if a not in ht: ht[a] = max([height(b) + 1 for b in range(n) if le[b][a] and b != a], default=0)
    return ht[a]
h = [height(a) for a in range(n)]
def gfp(x):
    z = top
    while F[x][z] != z: z = F[x][z]
    return z
def lfp(y):
    z = bot
    while F[z][y] != z: z = F[z][y]
    return z
A = [gfp(x) for x in range(n)]; B = [lfp(y) for y in range(n)]
R = [{bot}]
for _ in range(4):
    D = R[-1]; gen = D | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
    R.append({w for w in range(n) if any(le[w][g] for g in gen)})
high = [z for z in range(n) if h[z] >= K + 2]
def EH(j): return max(h[z] for z in R[j]) <= K + 1
def AH(j): return all(h[A[x]] <= K + 1 for x in R[j])
def TK(j): return all(not le[F[x][z]][x] for x in R[j] for z in high)
def HU(j): return all(not le[F[s][Bc]][s] for s in range(n) if h[s] <= j for Bc in high if le[s][Bc])
lam = {}
for q in range(n):
    if h[q] != K: continue
    dd = top
    for _ in range(n + 1):
        if h[dd] <= K + 1: break
        dd = F[q][dd]
    if h[dd] <= K + 1 and le[q][dd] and dd != q: lam[q] = dd
X = sorted(lam)
edge = lambda c, e: c in lam and e in lam and e != c and le[e][lam[c]] and lam[e] != lam[c]
S = d.get('S') or []
if len(sys.argv) > 2: S = [int(t) for t in sys.argv[2].split(',')]
print('lattice ok, F monotone; n =', n, 'H =', h[top])
print('a(bot) =', A[bot], ' b(top) =', B[top], ' u = F(bot,top) =', F[bot][top], 'h', h[F[bot][top]])
for j in range(4): print(f'  R_{j}: size {len(R[j])}, max height {max(h[z] for z in R[j])}, top in: {top in R[j]}')
print('  K', K, ' EH/AH/TK at j=1..3:', [(j, EH(j), AH(j), TK(j)) for j in (1, 2, 3)], 'HU0', HU(0), 'HU1', HU(1), 'HU2', HU(2), f' R_{K+1} tight', max(h[z] for z in R[K + 1]) <= K + 1)
print('  rows X with lines:', {q: lam[q] for q in X})
if S:
    ok = bool(S) and all(q in lam for q in S) and all(any(edge(c, e) for e in S) for c in S)
    print('  S =', S, 'is a cycle set:', ok)
    flat = [y for y in range(n) if F[bot][y] == bot]
    print('  flat set (F(bot,y)=bot):', flat, ' R_1 == flat:', set(flat) == R[1])
    gw = [(y, A[y], h[A[y]]) for y in R[1] if h[A[y]] >= K + 2]
    print('  FlatGfp witnesses y in R_1 with h(a(y)) >= 4:', gw)
    ie = [(c, e, JN[lam[c]][lam[e]]) for c in S for e in S if edge(c, e)]
    print('  internal edges (c,e,join):', ie)
    print('  joins in R_2:', [(c, e) for c, e, j in ie if j in R[2]], ' joins below some a(y), y in R_1:', [(c, e) for c, e, j in ie if any(le[j][A[y]] for y in R[1])])
