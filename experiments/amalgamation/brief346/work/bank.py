# Bank smallest stored refutations into ../cex as JSON {sets, F, k, statement, coords}.
# Every statement is re-evaluated here by brute force (lib.Ctx: Kleene a/b, stages by definition).
import json, glob, os
from lib import *
OUT = '../cex'
def Phi(c, q, y):
    v = 0
    for r in c.L.covers_dn[q]: v = c.jn[v][c.F[r][y]]
    return v
def width(c):
    n = c.n; le = c.le; adj = {x: [y for y in range(n) if y != x and le[x][y]] for x in range(n)}; match = {}
    def aug(x, seen):
        for y in adj[x]:
            if y in seen: continue
            seen.add(y)
            if y not in match or aug(match[y], seen): match[y] = x; return True
        return False
    return n - sum(aug(x, set()) for x in range(n))
def onq(c): return [q for q in c.R[c.k] if c.h[q] == c.k]
def rise(c, q): return c.le[q][c.A[q]] and c.A[q] != q
def full(c, q): return all(r in c.R[c.k - 1] for r in c.L.covers_dn[q])
def rho_map(c, var):
    k = c.k; n = c.n; base = [r for r in c.R[k - 1] if (var[1] == 'all' or c.h[r] == k - 1)]
    rho = []
    for x in range(n):
        v = 0
        for r in base:
            if c.le[r][x]: v = c.jn[v][r]
        rho.append(v)
    if var[0] == 'V1': return [[c.jn[c.F[x][y]][rho[x]] for y in range(n)] for x in range(n)]
    return [[c.jn[c.F[x][y]][c.mt[rho[x]][y]] for y in range(n)] for x in range(n)]
def T1(c, var):
    g = Ctx(c.M, F=rho_map(c, var)); k = c.k
    return c.top not in g.R[k + 1] and all(c.h[z] <= k + 1 for z in g.R[k + 1])
def T3(c, var):
    g = Ctx(c.M, F=rho_map(c, var)); k = c.k
    return all(x in c.R[k] and c.h[x] == k and c.good(x) for x in g.goods())
G = lambda c: set(c.goods())
ST = {
 'PhiFix': ('W(k)+DiagFree(k) => some q in R_k, h q = k, with Phi_q(lam_k q) = q, Phi_q(y) = join of F(r,y) over lower covers r of q '
            '[calibrated MUTANT of PhiCert: rise alternative dropped]',
            lambda c: any(Phi(c, q, c.lam(q)) == q for q in onq(c))),
 'PhiCertB': ('W(k)+DiagFree(k) => some q in R_k, h q = k, with all lower covers of q in R_{k-1} (full base), and q < a q or Phi_q(lam_k q) = q',
              lambda c: any(full(c, q) and (rise(c, q) or Phi(c, q, c.lam(q)) == q) for q in onq(c))),
 'RoundV1on_world': ('W(k)+DiagFree(k) => G(x,y) = F(x,y) v rho(x), rho(x) = join of on-time r in R_{k-1} below x, has top not in R^G_{k+1} and R^G_{k+1} tight',
                     lambda c: T1(c, ('V1', 'on'))),
 'RoundV2on_world': ('W(k)+DiagFree(k) => G(x,y) = F(x,y) v (rho(x) meet y), rho as in RoundV1on, has top not in R^G_{k+1} and R^G_{k+1} tight',
                     lambda c: T1(c, ('V2', 'on'))),
 'RoundV1all_transfer': ('W(k)+DiagFree(k) => every G-good element of R^G_k (G = F v rho_all, rho_all = join of all r in R_{k-1} below x) is F-good, in R_k, on time',
                         lambda c: T3(c, ('V1', 'all'))),
 'TopCoverGood': ('W(k)+DiagFree(k) => some t in R_k with h t = k+1 has a good lower cover',
                  lambda c: any(any(q in G(c) for q in c.L.covers_dn[t]) for t in c.R[c.k] if c.h[t] == c.k + 1)),
 'GoodBelowTopLanding': ('W(k)+DiagFree(k) => some good g and some t in R_k with h t = k+1 have g <= lam_k t',
                         lambda c: any(c.le[q][c.lam(t)] for t in c.R[c.k] if c.h[t] == c.k + 1 for q in G(c))),
}
def E(c, x, y):
    d = c.desc(x); v = c.top
    for j in range(len(d) - 1):
        if c.le[y][d[j]]: v = c.mt[v][d[j + 1]]
    return v
def violK(c, q):
    k = c.k; R = [x for x in c.R[k] if c.le[q][x]]; w = Phi(c, q, c.top)
    for y in range(c.n):
        if c.h[y] < k + 2: continue
        m = c.top
        for x in R: m = c.mt[m][E(c, x, y)]
        if c.le[c.mt[m][w]][q]: return True
    return False
ST['ViolK_direct'] = ('W(k)+DiagFree(k) => some on-time q in R_k rises, or has all lower covers in R_{k-1} and a direct violator on L: '
    'some y with h y >= k+2 and (meet over rows x in R_k above q of E_x(y)) meet Phi_q(top) <= q, E_x(y) = sInf succSet F x y '
    '(the hypothesis of envViol_goodK with R and w taken extremal)',
    lambda c: any(rise(c, q) or (full(c, q) and violK(c, q)) for q in onq(c)))
ST['PhiCertBr'] = ('W(k)+DiagFree(k) => some on-time q in R_k rises, or is Phi-fixed with all lower covers in R_{k-1} (full base)',
    lambda c: any(rise(c, q) or (full(c, q) and Phi(c, q, c.lam(q)) == q) for q in onq(c)))
pool = [(m, 'pool:' + m['src']) for m in load()]
dumps = []
for fn in sorted(glob.glob('../runs/rg4_*.json')):
    for m in json.load(open(fn)):
        if m['col'] == 'PF': dumps.append((m, 'exact:' + os.path.basename(fn) + ':PF#%d' % m['idx']))
os.makedirs(OUT, exist_ok=True)
import sys
ONLY = sys.argv[1:]
for name, (stmt, f) in ST.items():
    if ONLY and name not in ONLY: continue
    src = dumps if name == 'PhiFix' else pool
    best = None; cnt = 0; tot = 0
    for M, s in src:
        c = Ctx(M)
        if not (c.world() and c.diagfree()): continue
        tot += 1
        if f(c): continue
        cnt += 1
        key = (c.n, c.H)
        if best is None or key < best[0]: best = (key, M, s, c)
    if best is None: print(name, 'no failure among', tot); continue
    _, M, s, c = best
    co = dict(n=c.n, H=c.H, width=width(c), k=c.k, source=s, failures=f'{cnt}/{tot} models of this source set')
    # independent re-check of the world on the banked model
    assert c.world() and c.diagfree() and not f(c)
    json.dump(dict(sets=M['sets'], F=M['F'], k=M['k'], statement=stmt, coords=co), open(f'{OUT}/b38_{name}.json', 'w'))
    print(name, co)
