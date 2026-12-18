"""brief377 anat377.py — SAMPLES ONLY (no search; not evidence). Anatomy of stored k = 2 HU_1 cycle models:
Phi_bot (flat set over ⊥), its maximal elements and which are full; minimal full points and which are flat;
row ⊥'s descent and its last nonzero point p (botDesc_lowStep); the b-chain from ⊤ (nu b); the least F⊥-prefixed
T above the lines of the core and the F⊥-orbit of T; per-row a-values; which bridges exist and where.
usage: python3 anat377.py FILE.json ..."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss


def analyse(sets, F, k, verbose=True):
    L = ss.Lat(sets); n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join; mt = L.meet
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
    def lam(q):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[q][u]
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [e for e in X if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in X}
    V = set(X)
    while True:
        T_ = {c for c in V if any(e in V for e in E[c])}
        if T_ == V: break
        V = T_
    flat = [r for r in range(n) if F[0][r] == 0]
    full = [r for r in range(n) if F[r][top] == top]
    maxflat = [r for r in flat if not any(r2 != r and le[r][r2] for r2 in flat)]
    minfull = [r for r in full if not any(r2 != r and le[r2][r] for r2 in full)]
    bridges = [r for r in flat if F[r][top] == top]
    # row bottom descent
    e = [top]
    while e[-1] != 0 and len(e) < n + 2: e.append(F[0][e[-1]])
    p = e[-2] if len(e) >= 2 and e[-1] == 0 else None
    # b chain
    bc = [top]
    while B[bc[-1]] != bc[-1]: bc.append(B[bc[-1]])
    lines = sorted({lam(c) for c in V})
    # least F⊥-prefixed above all lines
    up = [w for w in range(n) if all(le[l][w] for l in lines) and le[F[0][w]][w]]
    T = min(up, key=lambda w: h[w])
    assert all(le[T][w] for w in up)
    orb = [T]
    while orb[-1] != 0 and len(orb) < n + 2: orb.append(F[0][orb[-1]])
    out = dict(n=n, aBot=A[0], R=[len(r) for r in R], st_top=next((j for j in range(len(R)) if top in R[j]), None),
               btop=B[top], bchain=bc, btop_flat=(F[0][B[top]] == 0),
               nflat=len(flat), maxflat=[(r, h[r], F[r][top] == top, F[r][top]) for r in maxflat],
               minfull=[(r, h[r], F[0][r]) for r in minfull],
               bridges=[(r, h[r]) for r in bridges],
               botdesc=[(x, h[x]) for x in e], p=p, p_full=(p is not None and F[p][top] == top),
               core=sorted(V), lines=[(l, h[l], F[0][l], F[l][top]) for l in lines],
               T=(T, h[T]), Torbit=[(x, h[x]) for x in orb],
               rowA=[(c, A[c], F[c][top]) for c in sorted(V)])
    if verbose:
        for kk, vv in out.items(): print('  ', kk, vv)
    return out


if __name__ == '__main__':
    for fn in sys.argv[1:]:
        M = json.load(open(fn)); Ms = M if isinstance(M, list) else [M]
        for m in Ms:
            print(fn.split('/')[-1]); analyse(m['sets'], m['F'], m['k'])
