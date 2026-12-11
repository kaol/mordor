"""Brief run 40, RUN 4 of 5 (SAMPLES ONLY + independent brute-force replay of the found refutations).
Part A (samples, stored residue models, pool as explore1.py): the VIRTUAL TOP ROW at level k.
  J_S(y) = join of F(x, y) over x ∈ S, for S = ON (on-time: x ∈ R_k, h x = k), AH (x ∈ R_k, h x >= k), ALL (R_k).
  J_S lands iff its descent from ⊤ reaches height <= k+1; p_S = first such element.
  JPhi_S: J_S lands and some on-time q has Φ_q(p_S) = q.   JCell_S: ... some on-time q has F(q, p_S) = q.
  Paper (brief.md, Programme B): JPhi_S ⟹ PhiCert (landCoDomK: g = J_S >= F(q, ·) lands at p, q <= F(q, p), tbK).
  MeetCert (necessary for any multi-atom collapse with base row below every on-time row):
    some on-time c has meet over on-time q of F(q, λ_c) >= c.
Part B (replay, own code, not ivl.stagesOf): re-check the smallest models without a CW / RCW / PW witness (run 2, 3)
  with an independent stage computation (stages as least fixed points of the stage operator by definition)."""
import sys, json, collections, functools
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run75/brief/probes')
from explore1 import load, ss, stagesOf

def analyse(M, C):
    k = M['k']; L = ss.Lat(M['sets']); F = M['F']; n = L.n; le = L.le; h = L.rank; top = L.top; H = L.height
    A, B, R = stagesOf(range(n), le, top, 0, F, k + 2, H)
    if not (top not in R[k + 1] and all(h[z] <= k + 1 for z in R[k + 1]) and any(h[z] > k for z in R[k])): return
    if any(h[r] >= i and le[r][F[r][r]] for i in range(1, k) for r in R[i]): return
    C['models'] += 1
    jn = L.join; mt = L.meet
    def desc(g, s=top):
        out = [s]
        for _ in range(H + 2): out.append(F[g][out[-1]])
        return out
    phi = lambda q, z: functools.reduce(lambda v, r: jn[v][F[r][z]], L.covers_dn[q], 0)
    lam = lambda q: next((z for z in desc(q) if h[z] <= k + 1), None)
    Q = [q for q in R[k] if q != top and h[q] == k]
    for name, S in (('ON', Q), ('AH', [x for x in R[k] if h[x] >= k and x != top]), ('ALL', list(R[k]))):
        J = lambda y: functools.reduce(lambda v, x: jn[v][F[x][y]], S, 0)
        u = top; seq = [u]
        for _ in range(H + 3): u = J(u); seq.append(u)
        p = next((z for z in seq if h[z] <= k + 1), None)
        if p is None: C[f'{name}: J does not land (J(⊤) = ⊤: {J(top) == top})'] += 1; continue
        C[f'{name}: J lands'] += 1
        C[f'{name}:   landing p ∈ R_k: {p in R[k]}'] += 1
        jp = any(phi(q, p) == q for q in Q); jc = any(F[q][p] == q for q in Q)
        C[f'{name}:   JPhi (some on-time q, Φ_q(p) = q): {jp}'] += 1
        C[f'{name}:   JCell (some on-time q, F(q, p) = q): {jc}'] += 1
        if jp: C[f'{name}:   JPhi witness is a PhiCert witness (paper: always): ' + str(all(phi(q, lam(q)) == q for q in Q if phi(q, p) == q))] += 1
        pp = J(p)
        if pp != p and p not in R[k]:
            qs = [c for c in L.covers_dn[p] if le[pp][c]]
            C[f'{name}:   exit case: lower cover above J(p) on-time in R_k: ' + str(any(c in Q for c in qs))] += 1
    T = Q
    mc = any(le[c][functools.reduce(lambda v, q: mt[v][F[q][lam(c)]], T, top)] for c in T)
    C[f'MeetCert: {mc}'] += 1

# ---- Part B: independent replay -------------------------------------------------------------------------------
def own_stages(dom, le, top, bot, G, K):
    dom = list(dom)
    def gfp(x):
        v = top
        while G[x][v] != v: v = G[x][v]
        return v
    def lfp(y):
        v = bot
        while G[v][y] != v: v = G[v][y]
        return v
    Rs = [{bot}]
    for _ in range(K):
        S = Rs[-1]
        gens = set(S) | {gfp(x) for x in S} | {y for y in dom if lfp(y) in S}
        Rs.append({z for z in dom if any(le[z][g] for g in gens)})
    return Rs, gfp

def replay(fn):
    M = json.load(open(fn)); k = M['k']; L = ss.Lat(M['sets']); F = M['F']; n = L.n; le = L.le; h = L.rank; top = L.top
    for x in range(n):
        for y in range(n):
            for x2 in range(n):
                if le[x][x2]: assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'F not monotone'
    R, gfp = own_stages(range(n), le, top, 0, F, k + 1)
    world = top not in R[k + 1] and all(h[z] <= k + 1 for z in R[k + 1]) and any(h[z] > k for z in R[k])
    df = not any(h[r] >= i and le[r][F[r][r]] for i in range(1, k) for r in R[i])
    phi = lambda q, z: functools.reduce(lambda v, r: L.join[v][F[r][z]], L.covers_dn[q], 0)
    Q = [q for q in R[k] if q != top and h[q] == k]
    def coll(q, w, rounded=False):
        dom = [0] + [x for x in range(n) if le[q][x] and le[x][w]]
        rho = lambda v: v if le[q][v] else 0
        G = {x: {y: (rho(phi(q, y)) if x == 0 else (L.join[L.meet[F[x][y]][w]][q] if rounded else rho(L.meet[F[x][y]][w]))) for y in dom} for x in dom}
        hM = {0: 0}
        for x in sorted(dom[1:], key=lambda x: h[x]):
            hM[x] = 1 + max([hM[v] for v in L.covers_dn[x] if v in hM and v != 0] or [0])
        RG, _ = own_stages(dom, le, w, 0, G, 2)
        return w not in RG[2] and all(hM[z] <= 2 for z in RG[2])
    cw = any(coll(q, top) for q in Q); rcw = any(coll(q, top, True) for q in Q)
    pw = any(coll(q, w) for q in Q for w in range(n)
             if le[q][w] and h[w] >= k + 2 and le[phi(q, top)][w] and le[F[q][w]][w])
    pc = any(le[q][gfp(q)] and gfp(q) != q for q in Q)
    return dict(n=n, H=L.height, k=k, world=world, diagfree=df, ontime=len(Q), CollapseExists=cw, RCollapseExists=rcw, PairCollapseExists=pw)

if __name__ == '__main__':
    C = collections.Counter()
    ms = load(); print('loaded', len(ms), flush=True)
    for i, (f, m) in enumerate(ms):
        analyse(m, C)
        if i % 200 == 0: print('  progress', i, flush=True)
    for kk, vv in sorted(C.items(), key=str): print(f'{vv:6d}  {kk}')
    for fn in sys.argv[1:]: print('REPLAY', fn, replay(fn), flush=True)
