"""Brief run 42: independent brute-force replay of a stored sc.py model of a set-form MeetCycle mutant (MCm / MCp),
and export to cex/ as {sets, F, k, statement, coords, anatomy}.
Lattice = the family `sets` (bitmasks) ordered by inclusion (must be a lattice; checked). Recomputed from scratch:
heights, row descents from top, first landing (first descent point of height <= k+1), Xr = height-k rows q != top with
q < landing, edges c -> e (e <= lam_c, lam_e != lam_c), closedness of S, meet of S, HT at the meet (no y of height
>= k+2 with F(meet, y) <= meet), and every simple cycle inside S with its own meet and HT status.
usage: python3 replay_cex.py MODELS.json INDEX OUT.json STATEMENT"""
import json, sys, itertools
src, idx, out, statement = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
m = json.load(open(src))[idx]
sets, F, k, S = m['sets'], m['F'], m['k'], m['S']
n = len(sets)
le = [[(sets[a] & ~sets[b]) == 0 for b in range(n)] for a in range(n)]
top = max(range(n), key=lambda a: bin(sets[a]).count('1')); bot = min(range(n), key=lambda a: bin(sets[a]).count('1'))
assert all(le[bot][a] and le[a][top] for a in range(n))
def meet2(a, b):
    lbs = [t for t in range(n) if le[t][a] and le[t][b]]
    g = [t for t in lbs if all(le[u][t] for u in lbs)]; assert len(g) == 1, 'not a lattice'; return g[0]
def join2(a, b):
    ubs = [t for t in range(n) if le[a][t] and le[b][t]]
    g = [t for t in ubs if all(le[t][u] for u in ubs)]; assert len(g) == 1, 'not a lattice'; return g[0]
for a in range(n):
    for b in range(n): meet2(a, b); join2(a, b)
h = [0] * n
for a in sorted(range(n), key=lambda a: bin(sets[a]).count('1')):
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
assert set(S) <= set(Xr) and all(any(e in S for e in E[c]) for c in S), 'S closed'
def meet(T):
    t = top
    for a in T: t = meet2(t, a)
    return t
def HT(t): return not any(h[y] >= k + 2 and le[F[t][y]][t] for y in range(n))
s = meet(S)
assert HT(s), 'HT at meet of S'
cycles = []
for r in range(2, len(S) + 1):
    for perm in itertools.permutations(S, r):
        if perm[0] != min(perm): continue
        if all(perm[(i + 1) % r] in E[perm[i]] for i in range(r)):
            cycles.append({'cycle': list(perm), 'meet': meet(perm), 'h_meet': h[meet(perm)], 'HT_at_meet': HT(meet(perm))})
assert all(not c['HT_at_meet'] for c in cycles if len(c['cycle']) >= 3), 'a simple cycle with HT at its meet would refute MC itself'
pred = {c: [p for p in S if c in E[p]] for c in S}
width = max(sum(1 for a in range(n) if h[a] == j) for j in range(H + 1))
rec = {'sets': sets, 'F': F, 'k': k, 'statement': statement,
       'coords': {'n': n, 'H': H, 'width': width, 'set_size': len(S), 'h_meet': h[s]},
       'anatomy': {'S': S, 'meet_S': s, 'Xr': Xr, 'edges': E, 'pred_in_S': pred, 'simple_cycles_in_S': cycles,
                   'source': f'{src} #{idx} (col {m["col"]}, corpus lattice idx {m["idx"]})'}}
json.dump(rec, open(out, 'w'), indent=1)
print(json.dumps(rec['coords']), json.dumps(rec['anatomy']['simple_cycles_in_S']), 'pred', pred)
