"""§34.3z³⁷⁵ vrf375.py: worker's own brute-force check of the brief run 48 models (no code shared with
brief375/probes). From (sets, F, k): monotonicity; a x = gfp of F(x,-) from ⊤; b y = lfp of F(-,y) from ⊥; stages
R_0 = ↓⊥, R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b⁻¹(R_j)); flags HU_j (HT at h s <= j, columns B >= s, h B >= k+2), TK_j (HT on
R_j, all high columns), ⊤ ∈ R_j, bridges (F(⊥,r) = ⊥, F(r,⊤) = ⊤) by height; the height-k rows q < λ_q (any stage),
the greatest successor-closed set of them (SAT of NCCr/CY iff nonempty), and a shortest cycle with its meet.
usage: python3 vrf375.py FILE.json ..."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss
def run(sets, F, k):
    L = ss.Lat(sets); n = L.n; le = L.le; h = L.rank; top = L.top; mt = L.meet
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n): assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]]
    def a(x):
        u = top
        while F[x][u] != u: u = F[x][u]
        return u
    def b(y):
        u = 0
        while F[u][y] != u: u = F[u][y]
        return u
    A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
    R = [{w for w in range(n) if le[w][0]}]
    for _ in range(k + 1):
        D = R[-1]; g = D | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
        R.append({w for w in range(n) if any(le[w][z] for z in g)})
    hi = [y for y in range(n) if h[y] >= k + 2]
    HU = lambda j: all(not le[F[s][y]][s] for s in range(n) if h[s] <= j for y in hi if le[s][y])
    TK = lambda j: all(not le[F[s][y]][s] for s in R[j] for y in hi)
    br = sorted({h[r] for r in range(n) if F[0][r] == 0 and F[r][top] == top})
    def lam(q):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[q][u]
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [e for e in X if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in X}
    V = set(X)
    while True:
        T = {c for c in V if any(e in V for e in E[c])}
        if T == V: break
        V = T
    best = None
    for s0 in V:  # BFS shortest cycle through s0
        prev = {s0: None}; fr = [s0]; found = None
        while fr and found is None:
            nf = []
            for c in fr:
                for e in E[c]:
                    if e == s0: found = c; break
                    if e in V and e not in prev: prev[e] = c; nf.append(e)
                if found is not None: break
            fr = nf
        if found is not None:
            cyc = [found]
            while prev[cyc[-1]] is not None: cyc.append(prev[cyc[-1]])
            cyc = cyc[::-1]
            if best is None or len(cyc) < len(best): best = cyc
    t = None
    if best:
        t = best[0]
        for q in best: t = mt[t][q]
    st = next((j for j in range(len(R)) if top in R[j]), None)
    return dict(n=n, k=k, HU=[HU(j) for j in range(k)], TK=[TK(j) for j in range(k + 1)], st_top=st,
                Rsizes=[len(r) for r in R], bridge_heights=br, core=sorted(V), shortest=best,
                meet=t, meet_h=None if t is None else h[t])
if __name__ == '__main__':
    for fn in sys.argv[1:]:
        M = json.load(open(fn)); Ms = M if isinstance(M, list) else [M]
        for m in Ms: print(fn.split('/')[-1], run(m['sets'], m['F'], m['k']))
