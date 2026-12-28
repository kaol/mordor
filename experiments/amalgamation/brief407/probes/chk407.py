"""brief407 chk407.py: independent brute-force check of a cex file (sets, F, k, S) from the statements, using only the
stored sets and F (own lattice code, not bf407/vrf405): monotonicity, S a cycle set, closedness, HU_0, HT at S's trace
atoms, J, p, F(t,J) for t in {bot} + trace atoms (JointPrefix, JointPrefix_p), JBridge witnesses, and the rows failing
ClosedCover (all S-in-edges with meet !<= F(bot,J))."""
import json, sys
m = json.load(open(sys.argv[1])); sets = m['sets']; F = m['F']; S = m['S']; n = len(sets)
le = lambda i, j: sets[i] & ~sets[j] == 0
def lub(i, j):
    ub = [z for z in range(n) if le(i, z) and le(j, z)]
    return [z for z in ub if all(le(z, w) for w in ub)][0]
def glb(i, j):
    lb = [z for z in range(n) if le(z, i) and le(z, j)]
    return [z for z in lb if all(le(w, z) for w in lb)][0]
bot = [z for z in range(n) if all(le(z, w) for w in range(n))][0]; top = [z for z in range(n) if all(le(w, z) for w in range(n))][0]
h = {}
for z in sorted(range(n), key=lambda z: bin(sets[z]).count('1')):
    h[z] = max([h[w] + 1 for w in h if le(w, z) and w != z] or [0])
for x in range(n):
    for y in range(n):
        for x2 in range(n):
            if le(x, x2): assert le(F[x][y], F[x2][y]) and le(F[y][x], F[y][x2]), 'monotone'
def lam(q):
    z = top
    for _ in range(n + 3):
        if h[z] <= 3: return z
        z = F[q][z]
    return None
LAM = {q: lam(q) for q in range(n)}
lam = lambda q: LAM[q]
rows = [q for q in range(n) if h[q] == 2 and LAM[q] is not None and le(q, LAM[q]) and q != LAM[q]]
edge = lambda c, e: e != c and le(e, lam(c)) and lam(e) != lam(c)
assert set(S) <= set(rows)
assert all(any(edge(c, e) for e in S) for c in S), 'cycle set'
closed = all(any(edge(d, c) for d in S) for c in S)
J = bot
for c in S: J = lub(J, lam(c))
p = F[bot][J]
HU0 = all(F[bot][B] != bot for B in range(n) if h[B] >= 4)
atoms = [t for t in range(n) if h[t] == 1]
trace = [t for t in atoms if any(le(t, c) for c in S)]
HT = all(not le(F[t][B], t) for t in trace for B in range(n) if h[B] >= 4 and le(t, B))
jp = {t: F[t][J] for t in [bot] + trace}
JointPrefix = all(le(jp[t], J) for t in jp); JointPrefix_p = all(le(jp[t], J) for t in jp if le(t, p))
wit = [y for y in range(n) if F[bot][y] == bot and le(J, F[y][J])]
print('closed', closed, 'F(t,J) for t in {bot}+trace:', jp, 'JointPrefix', JointPrefix, 'JointPrefix_p', JointPrefix_p,
      'JBridge witnesses', wit, 'p flat', F[bot][p] == bot)
bad = [c for c in S if all(not le(glb(d, c), p) for d in S if edge(d, c))]
print('n', n, 'S', S, 'J', J, 'top', top, 'p', p, 'HU0', HU0, 'traceHT', HT, 'trace', trace,
      'rows failing ClosedCover', bad, {c: [(d, glb(d, c)) for d in S if edge(d, c)] for c in bad})
