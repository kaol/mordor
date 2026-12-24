"""§34.3z³⁸⁹ vrf391.py (worker): brute force of a RegionGlue model on a given S (k = 2). Prints HU0, J, u, trace-meet
edges with their region pins, change edges, and the guards RGC/RGN/RGD/RGM/RGO/RGS per pinned edge.
usage: vrf391.py model.json S0,S1,...  (S given explicitly)"""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
m = json.load(open(sys.argv[1])); m = m[0] if isinstance(m, list) else m
S = [int(x) for x in sys.argv[2].split(',')]
L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join; mt = L.meet
for x in range(n):
    for x2 in range(n):
        if le[x][x2]:
            for y in range(n): assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'monotone'
def lam(q):
    z = top
    for _ in range(n + 2):
        if h[z] <= 3: return z
        z = F[q][z]
    return None
X = [q for q in range(n) if h[q] == 2 and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
E = {c: [x for x in X if x != c and le[x][lam(c)] and lam(x) != lam(c)] for c in X}
assert all(q in X for q in S) and all(any(e in S for e in E[c]) for c in S), 'S successor-closed rows'
u = F[0][top]; J = 0
for c in S: J = jn[J][lam(c)]
HU0 = all(F[0][B] != 0 for B in range(n) if h[B] >= 4)
def lpb(t, lo):
    cand = [T for T in range(n) if le[lo][T] and le[F[t][T]][T]]; x = top
    for T in cand: x = mt[x][T]
    assert x in cand; return x
at = [t for t in range(n) if h[t] == 1]
ed = [(c, e, t) for c in S for e in E[c] if e in S for t in at if le[t][mt[c][e]] and le[t][u]]
che = [(a, b) for a in S for b in E[a] if b in S and not any(le[t][mt[a][b]] and le[t][u] for t in at)]
ct = lambda c: any(b == c for (a, b) in che); cs = lambda e: any(a == e for (a, b) in che)
ai = lambda t, c: any(c in E[p] and le[t][p] for p in S if p != c)
print('n', n, 'top', top, 'S', S, 'lines', [lam(c) for c in S], 'J', J, 'HU0', HU0, 'u', u, 'h(u)', h[u])
print('change edges', che)
for (c, e, t) in ed:
    U = lpb(t, jn[lam(c)][lam(e)])
    pins = [B for B in range(n) if h[B] >= 4 and le[lam(c)][B] and le[B][U] and le[F[t][B]][t]]
    print(f'  edge {(c, e, t)} lam {lam(c)},{lam(e)} U {U} pins {pins} CT(c)={int(ct(c))} CS(e)={int(cs(e))} CT(e)={int(ct(e))} AI(t,c)={int(ai(t, c))}')
bad = [(c, e, t) for (c, e, t) in ed if ai(t, c) and any(h[B] >= 4 and le[lam(c)][B] and le[B][lpb(t, jn[lam(c)][lam(e)])] and le[F[t][B]][t] for B in range(n))]
print('RGS hypothesis holds:', not bad, '| J != top:', J != top)
