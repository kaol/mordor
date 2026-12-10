# Brief run 39: brute-force evaluator (independent of the SAT testers). Stages by definition, a/b by Kleene iteration.
# Statements (all at level k, world W(k) = [top ∉ R_{k+1}, R_{k+1} tight, R_k not tight], DiagFree(k) separately):
#   aGood(q)  : q <= a(q)
#   dip(q)    : row q's first landing lam (first element of height <= k+1 on its descent from top, index i >= 1)
#               has  lam ⊓ Phi_q(top) <= q,  Phi_q(y) = join of F(r, y) over the lower covers r of q
#   full(q)   : every lower cover of q lies in R_{k-1}
#   DIP       : some on-time q (q in R_k, h q = k, q != top) has aGood(q) or dip(q)          [= O2 direct, normal form]
#   DIPm      : some on-time q has aGood(q) or (full(q) and dip(q))                           [= banked ViolK_direct]
#   clean(w)  : w != top, h w >= k+2, F(x, w) <= w for every x in R_k below w, and F(x, top) <= w for every
#               on-time x in R_k below w                                                         [CleanK cut]
#   strong(w) : w != top, h w >= k+2, F(w, top) <= w                                             [top-absorbing cut]
#   REDK      : DIP or some clean cut                                                            [ReduceK]
import sys, json, functools
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss

class C:
    def __init__(s, sets, F, k, L=None):
        s.L = L = L or ss.Lat(sets); s.F = F; s.k = k
        s.n = n = L.n; s.le = L.le; s.h = L.rank; s.top = L.top; s.bot = L.bot; s.H = L.height
        s.A = [s.a(x) for x in range(n)]; s.B = [s.b(y) for y in range(n)]
        s.R = s.stages(F, list(range(n)), s.top, s.bot, k + 1)
    def a(s, x, G=None, top=None):
        G = G or s.F; v = s.top if top is None else top
        for _ in range(s.n + 2): v = G[x][v]
        return v
    def b(s, y, G=None, bot=None):
        G = G or s.F; v = s.bot if bot is None else bot
        for _ in range(s.n + 2): v = G[v][y]
        return v
    def stages(s, G, dom, top, bot, K):
        A = {x: s.a(x, G, top) for x in dom}; B = {y: s.b(y, G, bot) for y in dom}
        R = [{z for z in dom if s.le[z][bot]}]
        for _ in range(K):
            D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in dom if B[y] in D}
            R.append({z for z in dom if any(s.le[z][g] for g in gen)})
        return R
    def world(s):
        k, R, h = s.k, s.R, s.h
        return s.top not in R[k + 1] and all(h[z] <= k + 1 for z in R[k + 1]) and any(h[z] > k for z in R[k])
    def diagfree(s):
        return not any(s.h[r] >= i and s.le[r][s.F[r][r]] for i in range(1, s.k) for r in s.R[i])
    def desc(s, g, G=None, top=None):
        G = G or s.F; out = [s.top if top is None else top]
        for _ in range(s.H + 2): out.append(G[g][out[-1]])
        return out
    def land(s, q):
        d = s.desc(q); i = next((i for i, z in enumerate(d) if s.h[z] <= s.k + 1), None)
        return (i, d[i]) if i is not None else (None, None)
    def Phi(s, q, y):
        return functools.reduce(lambda v, r: s.L.join[v][s.F[r][y]], s.L.covers_dn[q], s.bot)
    def ontime(s): return [q for q in s.R[s.k] if s.h[q] == s.k and q != s.top]
    def aGood(s, q): return s.le[q][s.A[q]]
    def dip(s, q):
        i, l = s.land(q)
        return i is not None and i >= 1 and s.le[s.L.meet[l][s.Phi(q, s.top)]][q]
    def full(s, q): return all(r in s.R[s.k - 1] for r in s.L.covers_dn[q])
    def good(s, g): return s.le[g][s.A[g]] or g in s.desc(g)
    def DIP(s): return any(s.aGood(q) or s.dip(q) for q in s.ontime())
    def DIPm(s): return any(s.aGood(q) or (s.full(q) and s.dip(q)) for q in s.ontime())
    def clean(s, w):
        k, F, le, h = s.k, s.F, s.le, s.h
        if w == s.top or h[w] < k + 2: return False
        for x in s.R[k]:
            if not le[x][w]: continue
            if not le[F[x][w]][w]: return False
            if h[x] == k and not le[F[x][s.top]][w]: return False
        return True
    def strong(s, w):
        return w != s.top and s.h[w] >= s.k + 2 and s.le[s.F[w][s.top]][w]
    def cuts(s): return [w for w in range(s.n) if s.clean(w)]
    def scuts(s): return [w for w in range(s.n) if s.strong(w)]
    # --- sanity of the Lean step (restriction at a clean cut): stages included, world inherited, goodness transfers
    def restrict_check(s, w):
        k, le, h, L = s.k, s.le, s.h, s.L
        dom = [x for x in range(s.n) if le[x][w]]
        G = {x: {y: L.meet[s.F[x][y]][w] for y in dom} for x in dom}
        Gl = [[G[x][y] if (x in G and y in G[x]) else 0 for y in range(s.n)] for x in range(s.n)]
        Rw = s.stages(Gl, dom, w, s.bot, k + 1)
        inc = all(Rw[j] <= s.R[j] for j in range(k + 2))
        wor = w not in Rw[k + 1] and all(h[z] <= k + 1 for z in Rw[k + 1])
        goods = [g for g in Rw[k] if g != w and h[g] >= k and (le[g][s.a(g, Gl, w)] or g in s.desc(g, Gl, w))]
        trans = all(s.good(g) and g in s.R[k] for g in goods)
        return inc, wor, bool(goods), trans

# --- added: the weaker cut CutK (C1 h(w) >= k+2, w != top; C2 F(x,w) <= w for x in R_{k-1} below w;
#     C4 F(x,top) <= w for on-time x in R_k below w; C3' every other x in R_k below w has F(x,w) <= w or Tb_w at x)
def _tbw(s, x, w):
    return not any(s.le[y][w] and s.h[y] >= s.k + 2 and s.le[s.L.meet[s.F[x][y]][w]][x] for y in range(s.n))
def _cutK(s, w):
    k, F, le, h = s.k, s.F, s.le, s.h
    if w == s.top or h[w] < k + 2: return False
    for x in s.R[k]:
        if not le[x][w]: continue
        if x in s.R[k - 1] and not le[F[x][w]][w]: return False
        if h[x] == k and not le[F[x][s.top]][w]: return False
        if h[x] != k and not le[F[x][w]][w] and not _tbw(s, x, w): return False
    return True
C.tbw = _tbw; C.cutK = _cutK
# --- added: brute-force violator (any landing rows R above q, w = Phi_q(top), any high y): O2 for q, literally
def _violator(s, q):
    k, le, h, L = s.k, s.le, s.h, s.L
    lands = [x for x in range(s.n) if le[q][x] and h[s.A[x]] <= k + 1]
    w = s.Phi(q, s.top)
    def E(x, y):
        d = s.desc(x); v = s.top
        for j in range(len(d) - 1):
            if le[y][d[j]]: v = L.meet[v][d[j + 1]]
        return v
    for y in range(s.n):
        if h[y] < k + 2: continue
        m = s.top
        for x in lands: m = L.meet[m][E(x, y)]
        if le[L.meet[m][w]][q]: return True
    return False
C.violator = _violator
