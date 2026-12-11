"""Brief run 42: independent brute-force replay of a stored sc.py MC model (a simple cycle with HT at its meet, no
world), export to cex/ as {sets, F, k, statement, coords, anatomy}. Written from the statement, not from sc.py.
Lattice = the family `sets` (bitmasks) under inclusion, checked to be a lattice. Recomputed: heights, row descents
from top, first landings, Xr (height-k rows q != top with q < landing), edges c -> e (e <= lam_c, lam_e != lam_c),
the cycle (simple, edges), its meet, HT at the meet; also: HT at every element, all simple cycles of the digraph on
Xr with their meets and covers (common element of height k-1 below), sinks of Xr, whether some cycle is covered
(CycCover), the stages R_j and the world clauses (top not in R_{k+1}, R_{k+1} tight, R_k not tight).
usage: python3 replay_mc.py MODELS.json INDEX OUT.json STATEMENT"""
import json, sys, itertools
src, idx, out, statement = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
m = json.load(open(src))[idx]
sets, F, k, cyc = m['sets'], m['F'], m['k'], m['cyc']
n = len(sets)
le = [[(sets[a] & ~sets[b]) == 0 for b in range(n)] for a in range(n)]
pc = lambda a: bin(sets[a]).count('1')
top = max(range(n), key=pc); bot = min(range(n), key=pc)
assert all(le[bot][a] and le[a][top] for a in range(n))
def glb(T):
    lbs = [t for t in range(n) if all(le[t][a] for a in T)]
    g = [t for t in lbs if all(le[u][t] for u in lbs)]; assert len(g) == 1, 'not a lattice'; return g[0]
def lub(T):
    ubs = [t for t in range(n) if all(le[a][t] for a in T)]
    g = [t for t in ubs if all(le[t][u] for u in ubs)]; assert len(g) == 1, 'not a lattice'; return g[0]
for a in range(n):
    for b in range(n): glb([a, b]); lub([a, b])
h = [0] * n
for a in sorted(range(n), key=pc):
    h[a] = max([h[t] + 1 for t in range(n) if le[t][a] and t != a] or [0])
H = h[top]
for x in range(n):
    for y in range(n):
        for x2 in range(n):
            if le[x][x2]: assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'monotone'
def landing(q):
    d = top
    for _ in range(n + 1):
        if h[d] <= k + 1: return d
        d = F[q][d]
    return None
lam = [landing(q) for q in range(n)]
Xr = [q for q in range(n) if h[q] == k and q != top and lam[q] is not None and le[q][lam[q]] and lam[q] != q]
E = {c: [e for e in Xr if e != c and le[e][lam[c]] and lam[e] != lam[c]] for c in Xr}
def HT(t): return not any(h[y] >= k + 2 and le[F[t][y]][t] for y in range(n))
# the stored cycle
r = len(cyc)
assert r >= 3 and len(set(cyc)) == r and all(c in Xr for c in cyc), 'simple cycle of rows'
assert all(cyc[(i + 1) % r] in E[cyc[i]] for i in range(r)), 'edges'
s = glb(cyc)
assert HT(s), 'HT at meet'
lows = [t for t in range(n) if h[t] == k - 1]
# all simple cycles of the digraph on Xr
cycles = []
for L in range(3, len(Xr) + 1):
    for perm in itertools.permutations(Xr, L):
        if perm[0] != min(perm): continue
        if all(perm[(i + 1) % L] in E[perm[i]] for i in range(L)):
            mt = glb(perm)
            cycles.append({'cycle': list(perm), 'meet': mt, 'h_meet': h[mt], 'HT_at_meet': HT(mt),
                           'covers': [t for t in lows if all(le[t][q] for q in perm)]})
# stages
def a(x):
    v = top
    while F[x][v] != v: v = F[x][v]
    return v
def b(y):
    v = bot
    while F[v][y] != v: v = F[v][y]
    return v
A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
R = [{t for t in range(n) if le[t][bot]}]
for _ in range(k + 1):
    D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
    R.append({w for w in range(n) if any(le[w][g] for g in gen)})
world = {'top_notin_Rk1': top not in R[k + 1], 'Rk1_tight': all(h[t] <= k + 1 for t in R[k + 1]),
         'Rk_not_tight': any(h[t] > k for t in R[k]), 'cycle_rows_in_Rk': all(c in R[k] for c in cyc)}
width = max(sum(1 for t in range(n) if h[t] == j) for j in range(H + 1))
rec = {'sets': sets, 'F': F, 'k': k, 'statement': statement,
       'coords': {'n': n, 'H': H, 'width': width, 'cycle_length': r, 'h_meet': h[s]},
       'anatomy': {'cycle': cyc, 'meet': s, 'lam': {c: lam[c] for c in Xr}, 'Xr': Xr, 'edges': E,
                   'HT_fail_at': [t for t in range(n) if not HT(t)], 'heights': h,
                   'all_simple_cycles': cycles, 'some_cycle_covered (CycCover)': any(c['covers'] for c in cycles),
                   'sinks_Xr': [c for c in Xr if not E[c]], 'world': world,
                   'source': f'{src} #{idx} (corpus lattice idx {m["idx"]})'}}
json.dump(rec, open(out, 'w'), indent=1)
print(json.dumps(rec['coords']))
print('HT fails at', rec['anatomy']['HT_fail_at'], 'heights', {t: h[t] for t in rec['anatomy']['HT_fail_at']})
print('Xr', Xr, 'lam', {c: lam[c] for c in Xr}, 'edges', E)
for c in cycles: print(' cycle', c)
print('CycCover holds here:', rec['anatomy']['some_cycle_covered (CycCover)'], '| world', world)
