# §34.3z³⁵¹: worker brute-force re-check of brief run 40's CollapseExists refutation on bank/s346_phifix_h6.json.
# M_q = {⊥} ∪ ↑q, ρ(v) = v if q ≤ v else ⊥, G(⊥, y) = ρ(Φ_q(y)), G(x, y) = ρ(F(x, y)) for x ≥ q.
# CW(q): ⊤ ∉ R^G_2 and every element of R^G_2 has M_q-height ≤ 2. Own stage code (gfp/lfp by iteration over M_q).
import sys, json, functools
import separator_stages as ss
def run(fn, k):
    M = json.load(open(fn)); L = ss.Lat(M['sets']); F = M['F']; n = L.n; le = L.le; h = L.rank; top = L.top
    # world on L (own code)
    def stages(dom, G, bot, K):
        def gfp(x):
            v = top
            for _ in range(3 * n): v = G[x][v]
            return v
        def lfp(y):
            v = bot
            for _ in range(3 * n): v = G[v][y]
            return v
        R = [{v for v in dom if le[v][bot]}]
        for _ in range(K):
            D = R[-1]; gen = set(D) | {gfp(x) for x in D} | {y for y in dom if lfp(y) in D}
            R.append({v for v in dom if any(le[v][g] for g in gen)})
        return R
    R = stages(range(n), F, 0, k + 1)
    assert top not in R[k + 1] and all(h[z] <= k + 1 for z in R[k + 1]) and any(h[z] > k for z in R[k])
    on = [q for q in R[k] if q != top and h[q] == k]
    res = {}
    for q in on:
        dom = [0] + [v for v in range(n) if le[q][v]]
        rho = lambda v: v if le[q][v] else 0
        phi = lambda y: functools.reduce(lambda a, r: L.join[a][F[r][y]], L.covers_dn[q], 0)
        G = [[0] * n for _ in range(n)]
        for x in dom:
            for y in dom: G[x][y] = rho(phi(y)) if x == 0 else rho(F[x][y])
        for x in dom:              # monotone on M_q
            for x2 in dom:
                for y in dom:
                    for y2 in dom:
                        if le[x][x2] and le[y][y2]: assert le[G[x][y]][G[x2][y2]]
        mh = lambda v: 0 if v == 0 else h[v] - h[q] + 1
        RG = stages(dom, G, 0, 2)
        res[q] = top not in RG[2] and all(mh(v) <= 2 for v in RG[2])
    return on, res
on, res = run('../bank/s346_phifix_h6.json', 2)
print('on-time q', on, 'CW', res, '=> CollapseExists', any(res.values()))
# ZTExists on bank/s346_violk_direct_h6.json: ZT(q) = every y ≥ q with Φ_q(y) ≱ q has h(y) ≤ k + 1.
M = json.load(open('../bank/s346_violk_direct_h6.json')); L = ss.Lat(M['sets']); F = M['F']; k = M.get('k', 2)
le, h, n = L.le, L.rank, L.n
on2, _ = run('../bank/s346_violk_direct_h6.json', k)
phi = lambda q, y: functools.reduce(lambda a, r: L.join[a][F[r][y]], L.covers_dn[q], 0)
zt = {q: all(h[y] <= k + 1 for y in range(n) if le[q][y] and not le[q][phi(q, y)]) for q in on2}
print('s346_violk_direct_h6 on-time', on2, 'ZT', zt, '=> ZTExists', any(zt.values()))
