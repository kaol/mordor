"""§34.3z³⁷⁴ verify374.py: brute force from the statements. For every chordless triple-free simple cycle (length 3..7)
of height-k exit-up rows (lam = first element of height <= k+1 on the descent of row q from top; edge c -> e iff e != c,
e <= lam c, lam e != lam c) with meet t of height k-2, report: flat lines (F(t, lam) <= t), whether HT-up at t holds
above every flat line (FlatLineGap hypothesis), above every line (LH, LineGap hypothesis), and the violating columns.
usage: python3 verify374.py FILE.json [col]"""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss
def run(sets, F, k):
    L = ss.Lat(sets); n = L.n; le = L.le; h = L.rank; top = L.top; mt = L.meet
    def lam(q):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[q][u]
        return None
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [e for e in X if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in X}
    out = []; seen = set()
    def dfs(p):
        if len(p) >= 3 and p[0] in E[p[-1]] and frozenset(p) not in seen:
            Z = p; m = len(Z)
            if not any(Z[j] in E[Z[i]] for i in range(m) for j in range(m) if i != j and j != (i + 1) % m):
                seen.add(frozenset(Z))
                t = Z[0]
                for q in Z: t = mt[t][q]
                em = [mt[Z[i]][Z[(i + 1) % m]] for i in range(m)]
                if h[t] == k - 2 and all(em[i] != em[(i + 1) % m] for i in range(m)):
                    lm = [lam(c) for c in Z]; flat = [le[F[t][l0]][t] for l0 in lm]
                    bad = lambda pred: [y for y in range(n) if h[y] >= k + 2 and le[F[t][y]][t] and any(le[lm[i]][y] and pred(i) for i in range(m))]
                    out.append(dict(Z=Z, t=t, lam=lm, em=em, flat=flat, flatHT_viol=bad(lambda i: flat[i]), LH_viol=bad(lambda i: True)))
        if len(p) == 7: return
        for e in E[p[-1]]:
            if e not in p and e > p[0]: dfs(p + [e])
    for z0 in X: dfs([z0])
    return out
M = json.load(open(sys.argv[1])); Ms = M if isinstance(M, list) else [M]
col = sys.argv[2] if len(sys.argv) > 2 else None
for M in Ms:
    if col and M.get('col') != col: continue
    for r in run(M['sets'], M['F'], M['k']):
        print(M.get('col'), M.get('idx'), r, flush=True)
