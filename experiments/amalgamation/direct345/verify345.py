# §34.3z³⁴⁵: brute-force re-check of the banked refutations (stages by definition, a/b by Kleene iteration).
import sys, json
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import separator_stages as ss
from ivl import stagesOf
def ctx(M):
    k = M['k']; L = ss.Lat(M['sets']); F = M['F']; n = L.n; le = L.le; h = L.rank; top = L.top; H = L.height
    A, B, R = stagesOf(range(n), le, top, 0, F, k + 2, H)
    world = top not in R[k + 1] and all(h[z] <= k + 1 for z in R[k + 1]) and any(h[z] > k for z in R[k])
    df = not any(h[r] >= i and le[r][F[r][r]] for i in range(1, k) for r in R[i])
    def desc(g):
        out = [top]
        for _ in range(H + 1): out.append(F[g][out[-1]])
        return out
    lam = lambda q: next((z for z in desc(q) if h[z] <= k + 1), None)
    cert = lambda r, q: h[q] == k and q in R[k] and le[r][q] and r != q and lam(q) is not None and F[r][lam(q)] == q
    on = [r for r in R[k - 1] if h[r] == k - 1]
    return locals()
def DGC(M):   # some on-time descent-good r ∈ R_{k-1} certifies no q
    c = ctx(M); return c['world'] and c['df'] and any(r in c['desc'](r) and not any(c['cert'](r, q) for q in range(c['n'])) for r in c['on'])
def EDG(M):   # no on-time descent-good r ∈ R_{k-1}
    c = ctx(M); return c['world'] and c['df'] and not any(r in c['desc'](r) for r in c['on'])
def CKA(M):   # no certified q for which every on-time r ≤ q in R_{k-1} certifies
    c = ctx(M); k, h, le, R = c['k'], c['h'], c['le'], c['R']
    for q in R[k]:
        if h[q] != k or c['lam'](q) is None: continue
        rs = [r for r in c['on'] if le[r][q]]
        if rs and all(c['F'][r][c['lam'](q)] == q for r in rs): return False
    return c['world'] and c['df']
def CKl(M):   # no q ∈ R_k, h q = k, with q = b(λ_k q)
    c = ctx(M); return c['world'] and c['df'] and not any(c['h'][q] == c['k'] and c['lam'](q) is not None and c['B'][c['lam'](q)] == q for q in c['R'][c['k']])
def P2(M):    # PreDiagCollapse (i) fails at p ∈ R_i descent-good: R^G_2 ⊄ R_{i+2}, G = F ⊔ p on [p, ⊤]
    c = ctx(M); L, F, le, top, H, R = c['L'], c['F'], c['le'], c['top'], c['H'], c['R']; p, i = M['p'], M['i']
    assert p in R[i] and c['h'][p] >= i and p in c['desc'](p)
    dom = [x for x in range(c['n']) if le[p][x]]
    G = {x: {y: L.join[F[x][y]][p] for y in dom} for x in dom}
    AG, BG, RG = stagesOf(dom, le, top, p, G, 2, H)
    return c['world'] and c['df'] and AG[p] == p and RG[1] <= R[i + 1] and not RG[2] <= R[i + 2]
if __name__ == '__main__':
    for fn in sys.argv[1:]:
        M = json.load(open(fn)); print(fn, {t.__name__: t(M) for t in (DGC, EDG, CKA, CKl) if 'p' not in M} if 'p' not in M else {'P2': P2(M)})
