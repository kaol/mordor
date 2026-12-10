# §34.3z³⁴⁶: worker brute-force re-check of brief run 38's counterexamples (own code; direct345/verify345.ctx:
# stages by definition, a/b by Kleene iteration). Each function returns True iff the model refutes the statement.
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
from ivl import stagesOf
def base(M):
    c = ctx(M); L, F, h, top, k, R, le = c['L'], c['F'], c['h'], c['top'], c['k'], c['R'], c['le']
    phi = lambda q, z: __import__('functools').reduce(lambda v, rr: L.join[v][F[rr][z]], L.covers_dn[q], 0)
    Q = [q for q in R[k] if q != top and h[q] == k]
    rises = lambda q: le[q][c['A'][q]] and c['A'][q] != q
    full = lambda q: all(rr in R[k - 1] for rr in L.covers_dn[q])
    phifix = lambda q: c['lam'](q) is not None and phi(q, c['lam'](q)) == q
    good = lambda g: le[g][c['A'][g]] or g in c['desc'](g)
    return c, phi, Q, rises, full, phifix, good
def PhiFix(M):
    c, phi, Q, rises, full, phifix, good = base(M); return c['world'] and c['df'] and not any(phifix(q) for q in Q)
def PhiCertB(M):
    c, phi, Q, rises, full, phifix, good = base(M); return c['world'] and c['df'] and not any(full(q) and (rises(q) or phifix(q)) for q in Q)
def PhiCertBr(M):
    c, phi, Q, rises, full, phifix, good = base(M); return c['world'] and c['df'] and not any(rises(q) or (full(q) and phifix(q)) for q in Q)
def TopCoverGood(M):
    c, phi, Q, rises, full, phifix, good = base(M); k, R, h, L = c['k'], c['R'], c['h'], c['L']
    return c['world'] and c['df'] and not any(good(g) for t in R[k] if h[t] == k + 1 for g in L.covers_dn[t])
def GoodBelowTopLanding(M):
    c, phi, Q, rises, full, phifix, good = base(M); k, R, h, le, top = c['k'], c['R'], c['h'], c['le'], c['top']
    tops = [t for t in R[k] if h[t] == k + 1]
    return c['world'] and c['df'] and not any(good(g) and c['lam'](t) is not None and le[g][c['lam'](t)] for t in tops for g in R[k] if g != top and h[g] >= k)
def ViolK_direct(M):
    c, phi, Q, rises, full, phifix, good = base(M); k, R, h, le, top, F, L, n, H = c['k'], c['R'], c['h'], c['le'], c['top'], c['F'], c['L'], c['n'], c['H']
    if not (c['world'] and c['df']) or any(rises(q) for q in Q): return c['world'] and c['df'] and False
    def E(x, y):
        u = [top]
        for _ in range(H + 2): u.append(F[x][u[-1]])
        v = top
        for j in range(H + 1):
            if le[y][u[j]]: v = L.meet[v][u[j + 1]]
        return v
    for q in Q:
        if not full(q): continue
        rows = [x for x in R[k] if le[q][x]]
        for y in range(n):
            if h[y] < k + 2: continue
            m = top
            for x in rows: m = L.meet[m][E(x, y)]
            if le[L.meet[m][phi(q, top)]][q]: return False
    return True
def rounded(M, rho):
    c = ctx(M); L, F, n, top, H, k = c['L'], c['F'], c['n'], c['top'], c['H'], c['k']
    return c, {x: {y: rho(x, y) for y in range(n)} for x in range(n)}
def Round_world(M, v2):
    c = ctx(M); L, F, n, top, H, k, R, h, le = c['L'], c['F'], c['n'], c['top'], c['H'], c['k'], c['R'], c['h'], c['le']
    import functools
    rho = [functools.reduce(lambda a, r: L.join[a][r], [r for r in R[k - 1] if h[r] == k - 1 and le[r][x]], 0) for x in range(n)]
    G = {x: {y: L.join[F[x][y]][L.meet[rho[x]][y] if v2 else rho[x]] for y in range(n)} for x in range(n)}
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n): assert le[G[x][y]][G[x2][y]] and le[G[y][x]][G[y][x2]]
    AG, BG, RG = stagesOf(range(n), le, top, 0, G, k + 1, H)
    return c['world'] and c['df'] and not (top not in RG[k + 1] and all(h[z] <= k + 1 for z in RG[k + 1]))
def RoundV1all_transfer(M):
    c = ctx(M); L, F, n, top, H, k, R, h, le = c['L'], c['F'], c['n'], c['top'], c['H'], c['k'], c['R'], c['h'], c['le']
    import functools
    rho = [functools.reduce(lambda a, r: L.join[a][r], [r for r in R[k - 1] if le[r][x]], 0) for x in range(n)]
    G = {x: {y: L.join[F[x][y]][rho[x]] for y in range(n)} for x in range(n)}
    AG, BG, RG = stagesOf(range(n), le, top, 0, G, k + 1, H)
    def gdesc(g):
        out = [top]
        for _ in range(H + 2): out.append(G[g][out[-1]])
        return out
    ggood = lambda g: le[g][AG[g]] or g in gdesc(g)
    fgood = lambda g: le[g][c['A'][g]] or g in c['desc'](g)
    bad = [g for g in RG[k] if g != top and ggood(g) and not (fgood(g) and g in R[k] and h[g] == k)]
    return c['world'] and c['df'] and bool(bad)
TESTS = {'b38_PhiFix.json': PhiFix, 'b38_PhiCertB.json': PhiCertB, 'b38_PhiCertBr.json': PhiCertBr,
         'b38_TopCoverGood.json': TopCoverGood, 'b38_GoodBelowTopLanding.json': GoodBelowTopLanding,
         'b38_ViolK_direct.json': ViolK_direct, 'b38_RoundV1on_world.json': lambda M: Round_world(M, False),
         'b38_RoundV2on_world.json': lambda M: Round_world(M, True), 'b38_RoundV1all_transfer.json': RoundV1all_transfer}
if __name__ == '__main__':
    d = sys.argv[1]
    for fn, t in TESTS.items(): print(fn, t(json.load(open(f'{d}/{fn}'))))
