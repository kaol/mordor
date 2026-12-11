"""Brief run 40, RUN 2 of 5 (SAMPLES ONLY, not evidence): the ROUNDED collapse at q on the stored residue models.
Same model pool and world filter as explore1.py (W(k) ∧ DiagFree(k), deduped). For every on-time q:
  M_q = {⊥} ∪ ↑q; ρ(v) = v if q <= v else ⊥; Φ_q(y) = join of F(r, y) over lower covers r of q.
  plain   G_q(⊥, y) = ρ Φ_q(y),  G_q(x, y) = ρ F(x, y)        (x >= q)
  rounded G_q(⊥, y) = ρ Φ_q(y),  G_q(x, y) = F(x, y) ⊔ q      (x >= q)   (no spurious lower cells)
  CW(q) / RCW(q): ⊤ ∉ R^G_2 and every z ∈ R^G_2 has h_{M_q}(z) <= 2 (the BackGood1(1) world of G_q).
  W01(q): RCW(q) ∧ a_G(⊥) = ⊥ ∧ R^G_1 not tight ∧ h_M(⊤) >= 3 (W0 ∧ n1 of the rounded map: certAtom_all applies).
  ZT(q): every y >= q with Φ_q(y) not >= q has h_L(y) <= k+1.   ZT ⟹ λ_q >= q (paper).
Paper lift (brief.md §Lead): RCW(q) ⟹ q good. Checked here as a sanity column on every q.
Prints counters; the minimal model (by |L|) with NO RCW q and with NO CW q is written to cex candidates."""
import sys, json, collections, functools
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run75/brief/probes')
from explore1 import load, ss, stagesOf

def world_of(dom, le, top, G, hM, H):
    A, B, R = stagesOf(dom, le, top, 0, G, 3, H)
    return A, R, (top not in R[2] and all(hM[z] <= 2 for z in R[2]))

def analyse(M, C, best):
    k = M['k']; L = ss.Lat(M['sets']); F = M['F']; n = L.n; le = L.le; h = L.rank; top = L.top; H = L.height
    A, B, R = stagesOf(range(n), le, top, 0, F, k + 2, H)
    if not (top not in R[k + 1] and all(h[z] <= k + 1 for z in R[k + 1]) and any(h[z] > k for z in R[k])): return
    if any(h[r] >= i and le[r][F[r][r]] for i in range(1, k) for r in R[i]): return
    C['models'] += 1
    jn = L.join
    def desc(g, s=top):
        out = [s]
        for _ in range(H + 2): out.append(F[g][out[-1]])
        return out
    phi = lambda q, z: functools.reduce(lambda v, r: jn[v][F[r][z]], L.covers_dn[q], 0)
    lam = lambda q: next((z for z in desc(q) if h[z] <= k + 1), None)
    good = lambda g: le[g][A[g]] or g in desc(g)
    Q = [q for q in R[k] if q != top and h[q] == k]
    has = collections.Counter()
    for q in Q:
        C['q'] += 1
        g = good(q); l = lam(q); pcw = (le[q][A[q]] and A[q] != q) or phi(q, l) == q
        dom = [0] + [x for x in range(n) if le[q][x]]
        rho = lambda v: v if le[q][v] else 0
        hM = {0: 0}
        for x in sorted(dom[1:], key=lambda x: h[x]):
            hM[x] = 1 + max([hM[w] for w in L.covers_dn[x] if w in hM and w != 0] or [0])
        Gp = {x: {y: (rho(phi(q, y)) if x == 0 else rho(F[x][y])) for y in dom} for x in dom}
        Gr = {x: {y: (rho(phi(q, y)) if x == 0 else jn[F[x][y]][q]) for y in dom} for x in dom}
        for x in dom:
            for y in dom:
                for x2 in dom:
                    if le[x][x2]: assert le[Gr[x][y]][Gr[x2][y]] and le[Gr[y][x]][Gr[y][x2]], 'Gr not monotone'
        Ap, Rp, cw = world_of(dom, le, top, Gp, hM, H)
        Ar, Rr, rcw = world_of(dom, le, top, Gr, hM, H)
        w01 = rcw and Ar[0] == 0 and any(hM[z] >= 2 for z in Rr[1]) and hM[top] >= 3
        zt = all(h[y] <= k + 1 for y in dom[1:] if not le[q][phi(q, y)])
        if cw: has['cw'] += 1
        if rcw: has['rcw'] += 1
        if w01: has['w01'] += 1
        if zt: has['zt'] += 1
        if pcw: has['pc'] += 1
        C[f'RCW={rcw} CW={cw}'] += 1
        if rcw: C['RCW ⟹ good (paper lift): ' + str(g)] += 1
        if rcw: C['RCW and PhiCert witness: ' + str(pcw)] += 1
        if w01: C['W01 (certAtom_all applies) and PhiCert witness: ' + str(pcw)] += 1
        if rcw and not w01: C['RCW not W01: ' + ('a_G(⊥)≠⊥' if Ar[0] != 0 else 'R^G_1 tight' if not any(hM[z] >= 2 for z in Rr[1]) else 'h_M(⊤)<3')] += 1
        if pcw and not rcw:
            why = 'Z_q high (R^G_1 has h_M>=3)' if any(hM[z] >= 3 for z in Rr[1]) else ('⊤ ∈ R^G_2' if top in Rr[2] else 'R^G_2 high elt')
            C['PhiCert witness, not RCW: ' + why] += 1
        C[f'ZT={zt}'] += 1
        if zt: C['ZT ⟹ λ_q >= q: ' + str(le[q][l])] += 1
        if zt: C['ZT and PhiCert witness: ' + str(pcw)] += 1
        if zt and not pcw: C['ZT, no PhiCert, λ_q ∈ Z_q: ' + str(not le[q][phi(q, l)])] += 1
    for key in ('cw', 'rcw', 'w01', 'zt', 'pc'):
        C[f'model has some {key}: {bool(has[key])}'] += 1
    if not has['rcw']:
        if best.get('nrcw') is None or n < best['nrcw'][0]: best['nrcw'] = (n, dict(sets=M['sets'], F=F, k=k))
    if not has['cw']:
        if best.get('ncw') is None or n < best['ncw'][0]: best['ncw'] = (n, dict(sets=M['sets'], F=F, k=k))
    if not has['zt']:
        if best.get('nzt') is None or n < best['nzt'][0]: best['nzt'] = (n, dict(sets=M['sets'], F=F, k=k))

if __name__ == '__main__':
    C = collections.Counter(); best = {}
    ms = load(); print('loaded', len(ms), flush=True)
    for i, (f, m) in enumerate(ms):
        analyse(m, C, best)
        if i % 200 == 0: print('  progress', i, flush=True)
    for kk, vv in sorted(C.items(), key=str): print(f'{vv:6d}  {kk}')
    for key, (nn, M) in best.items():
        print('smallest model without', key, '|L| =', nn, 'k =', M['k'])
        json.dump(M, open(f'cand_{key}.json', 'w'))
