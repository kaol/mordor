"""brief377 vrf377.py — independent brute-force checker, written from the statements (shares no code with ej377.py's
clauses; lattice from separator_stages.Lat as in verdict375/vrf375.py).
From a model (sets, F, k) it recomputes: monotonicity of F in both arguments; a x = gfp of F(x,-) by Kleene descent
from top; b y = lfp of F(-,y) by Kleene ascent from bot; stages R_0 = {bot}, R_{j+1} = down(R_j u a(R_j) u b^-1(R_j));
HU_j, TK_j; st(top); bridges (F(bot,r) = bot, F(r,top) = top) with heights; b(top) and b(w) for coatoms w; the descent
of row bot and its last nonzero point p (full?); the height-k rows q < lam_q, the greatest successor-closed set of
them (nonempty iff a cycle exists), a shortest cycle, its meet; whether p lies above a row of the core.
usage: python3 vrf377.py FILE.json [FILE.json ...]   (a file may hold one model or a list)"""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss


def check(sets, F, k):
    L = ss.Lat(sets); n = L.n; le = L.le; h = L.rank; top = L.top; mt = L.meet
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
        u = 0
        while F[u][y] != u: u = F[u][y]
        return u
    A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
    R = [{0}]
    for _ in range(k + 2):
        D = R[-1]; g = D | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
        R.append({w for w in range(n) if any(le[w][z] for z in g)})
    hi = [y for y in range(n) if h[y] >= k + 2]
    HU = [all(not le[F[s][y]][s] for s in range(n) if h[s] <= j for y in hi if le[s][y]) for j in range(k)]
    TK = [all(not le[F[s][y]][s] for s in R[j] for y in hi) for j in range(k + 1)]
    st = next((j for j in range(len(R)) if top in R[j]), None)
    bridges = sorted((h[r], r) for r in range(n) if F[0][r] == 0 and F[r][top] == top)
    e = [top]
    while F[0][e[-1]] != e[-1]: e.append(F[0][e[-1]])
    p = e[-2] if e[-1] == 0 and len(e) >= 2 else None
    def lam(q):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[q][u]
        return None
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [e2 for e2 in X if e2 != c and le[e2][lam(c)] and lam(e2) != lam(c)] for c in X}
    V = set(X)
    while True:
        T = {c for c in V if any(e2 in V for e2 in E[c])}
        if T == V: break
        V = T
    best = None
    for s0 in V:
        prev = {s0: None}; fr = [s0]; found = None
        while fr and found is None:
            nf = []
            for c in fr:
                for e2 in E[c]:
                    if e2 == s0: found = c; break
                    if e2 in V and e2 not in prev: prev[e2] = c; nf.append(e2)
                if found is not None: break
            fr = nf
        if found is not None:
            cyc = [found]
            while prev[cyc[-1]] is not None: cyc.append(prev[cyc[-1]])
            cyc = cyc[::-1]
            if best is None or len(cyc) < len(best): best = cyc
    meet = None
    if best:
        meet = best[0]
        for q in best: meet = mt[meet][q]
    return dict(n=n, k=k, H=L.height, coatoms=len(L.covers_dn[top]), HU=HU, TK=TK, st_top=st,
                R=[len(r) for r in R], aBot=A[0], bTop=B[top], bTop_is_top=(B[top] == top),
                b_coatoms=[(w, B[w]) for w in L.covers_dn[top]],
                bridges=bridges, botdesc=e, p=p, p_full=(p is not None and F[p][top] == top),
                p_above_core_row=(p is not None and any(le[q][p] for q in V)),
                core=sorted(V), shortest=best, meet=meet, lines=None if not best else [lam(q) for q in best])


if __name__ == '__main__':
    for fn in sys.argv[1:]:
        M = json.load(open(fn)); Ms = M if isinstance(M, list) else [M]
        for m in Ms:
            print(fn.split('/')[-1], m.get('variant', ''), m.get('col', ''), check(m['sets'], m['F'], m['k']), flush=True)
