"""Brief run 42, run 1 (bank replay + stored-model anatomy; NO search; stored models are samples, the bank is replay).
Brute-force recomputation, from (sets, F, k) only, of:
  heights h (longest chain from bottom, = separator_stages.Lat.rank); a(x) = gfp F(x,.), b(y) = lfp F(.,y) (Kleene);
  stages R_0 = {bot}, R_{j+1} = down(R_j u a(R_j) u b^-1(R_j));
  lam(q) = first element of height <= k+1 on row q's descent from top (None if none);
  Xr = height-k q != top with q < lam(q)   (rows of the relaxation, as cc2.py / ex4 NCCr)
  X  = q in Xr with q in R_k and lam(q) not in R_k   (exit-up rows of the world)
  edge c -> e (on a vertex set V): c != e, e <= lam(c), lam(e) != lam(c)
  HTok(s) = no y with h y >= k+2 has F(s, y) <= s
Statements evaluated per model (each prints its quantifier):
  SE(V)    : some member of V has no out-edge into V (V nonempty)            [SinkExists]
  CHT      : NO simple cycle C of Xr such that HTok(s) for every s with h s = k-1 below both ends of an edge of the
             induced subgraph on C                                             [CycleHT; a hit refutes it]
  CHTc     : mutant: NO simple cycle C with HTok at every s of height k-1 below ALL of C   [refuted relative]
  COVER    : the simple cycles with a common lower element of height k-1
  GIS      : every good member of X is a sink of X                           [GoodIsSink; a hit refutes it]
usage: python3 anat.py FILE...   (FILE: bank json dict or list of model dicts with sets, F, k[, col])"""
import sys, json, itertools
sys.path.insert(0, '/home/user/mordor/experiments/separation')
from separator_stages import Lat

def analyse(m):
    L = Lat(m['sets']); F = m['F']; F = json.loads(F) if isinstance(F, str) else F; k = m['k']
    n = L.n; le = L.le; h = L.rank; top = L.top
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n): assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'monotone'
    def a(x):
        v = top
        while F[x][v] != v: v = F[x][v]
        return v
    def b(y):
        v = 0
        while F[v][y] != v: v = F[v][y]
        return v
    A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
    R = [{0}]
    for _ in range(k + 1):
        D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
        R.append({w for w in range(n) if any(le[w][g] for g in gen)})
    def desc(g):
        out = [top]
        for _ in range(n + 1): out.append(F[g][out[-1]])
        return out
    def lam(q):
        return next((z for z in desc(q) if h[z] <= k + 1), None)
    good = lambda g: le[g][A[g]] or g in desc(g)
    HTok = [not any(h[y] >= k + 2 and le[F[s][y]][s] for y in range(n)) for s in range(n)]
    Xr = [q for q in range(n) if h[q] == k and q != top and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    X = [q for q in Xr if q in R[k] and lam(q) not in R[k]]
    lm = {q: lam(q) for q in Xr}
    def E(V): return {c: [e for e in V if e != c and le[e][lm[c]] and lm[e] != lm[c]] for c in V}
    def simple_cycles(V, maxlen=9):
        Ed = E(V); out = []; Vs = sorted(V)
        def dfs(start, path, seen):
            for e in Ed[path[-1]]:
                if e == start and len(path) >= 2: out.append(list(path))
                elif e > start and e not in seen and len(path) < maxlen:
                    seen.add(e); path.append(e); dfs(start, path, seen); path.pop(); seen.discard(e)
        for s0 in Vs: dfs(s0, [s0], {s0})
        return out
    world = (top not in R[k + 1]) and all(h[z] <= k + 1 for z in R[k + 1]) and any(h[z] > k for z in R[k])
    res = dict(n=n, H=L.height, w=max(sum(1 for z in range(n) if h[z] == lv) for lv in range(L.height + 1)),
               world=world, HTfail=[s for s in range(n) if h[s] <= k - 1 and not HTok[s]],
               HT0=HTok[0], Xr=Xr, X=X)
    cyc = simple_cycles(Xr)
    res['ncyc'] = len(cyc); res['cyclens'] = sorted(set(len(c) for c in cyc))
    lows = [s for s in range(n) if h[s] == k - 1]
    covered = [c for c in cyc if any(all(le[s][q] for q in c) for s in lows)]
    res['ncovered'] = len(covered)
    chtHits = []; chtcHits = []
    for c in cyc:
        Ed = E(c)
        meets = {s for s in lows for x in c for y in Ed[x] if le[s][x] and le[s][y]}
        if all(HTok[s] for s in meets): chtHits.append((c, sorted(meets)))
        com = [s for s in lows if all(le[s][q] for q in c)]
        if all(HTok[s] for s in com): chtcHits.append((c, com))
    res['CHT_hits'] = chtHits[:3]; res['nCHT'] = len(chtHits); res['nCHTc'] = len(chtcHits)
    for nm, V in (('Xr', Xr), ('X', X)):
        if V:
            Ed = E(V); res['SE_' + nm] = any(not Ed[c] for c in V)
    if X:
        Ed = E(X); res['GIS_viol'] = [c for c in X if good(c) and Ed[c]]
        res['goodX'] = [c for c in X if good(c)]; res['sinksX'] = [c for c in X if not Ed[c]]
    return res

for fn in sys.argv[1:]:
    d = json.load(open(fn)); Ms = d if isinstance(d, list) else [d]
    for i, m in enumerate(Ms):
        r = analyse(m)
        print(fn.split('/')[-1], i, m.get('col', '-'), m.get('idx', '-'), r, flush=True)
