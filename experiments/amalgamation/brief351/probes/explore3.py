"""Brief run 40, RUN 3 of 5 (SAMPLES ONLY, not evidence): the PAIR collapse (q, w) on the stored residue models.
Pool and world filter as explore1.py. For on-time q and w with q <= w, h_L(w) >= k+2 (w = ⊤ allowed),
Φ_q(⊤) <= w and F(q, w) <= w (the PhiTransfer side conditions), the collapsed restricted lattice
  M_{q,w} = {⊥} ∪ [q, w],  ρ(v) = v if q <= v else ⊥,
  G(⊥, y) = ρ Φ_q(y),  G(x, y) = ρ(F(x, y) ⊓ w)  (q <= x <= w);   heights h_M from ⊥ inside M_{q,w}.
PW(q, w) := w ∉ R^G_2 and every z ∈ R^G_2 has h_M(z) <= 2   (the BackGood1(1) world of G; no base row of L occurs).
Paper lift (brief.md, Lead): side conditions ∧ PW(q, w) ⟹ q good (backGood1_one_all on M_{q,w}, not_good_of_ahead,
rise transfer, good_of_phiTransfer).  Checked as a sanity column.
PairCollapseExists (lead candidate) := some (q, w) has the side conditions and PW.  w = ⊤ only: CollapseExists
(refuted on 217 stored models in run 2) = the calibrated mutant."""
import sys, json, collections, functools
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run75/brief/probes')
from explore1 import load, ss, stagesOf

def pair_world(L, F, q, w, phi):
    le = L.le; h = L.rank; jn = L.join; mt = L.meet
    dom = [0] + [x for x in range(L.n) if le[q][x] and le[x][w]]
    rho = lambda v: v if le[q][v] else 0
    G = {x: {y: (rho(phi(q, y)) if x == 0 else rho(mt[F[x][y]][w])) for y in dom} for x in dom}
    hM = {0: 0}
    for x in sorted(dom[1:], key=lambda x: h[x]):
        hM[x] = 1 + max([hM[v] for v in L.covers_dn[x] if v in hM and v != 0] or [0])
    A, B, R = stagesOf(dom, le, w, 0, G, 3, L.height)
    return (w not in R[2] and all(hM[z] <= 2 for z in R[2])), G, hM, R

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
    anyP = False; anyT = False; nside = 0
    for q in Q:
        W = phi(q, top); pcw = (le[q][A[q]] and A[q] != q) or phi(q, lam(q)) == q
        ws = [w for w in range(n) if le[q][w] and h[w] >= k + 2 and le[W][w] and le[F[q][w]][w]]
        nside += len(ws)
        okq = []
        for w in ws:
            pw, G, hM, RG = pair_world(L, F, q, w, phi)
            if pw:
                okq.append(w); C['PW ⟹ good (paper lift): ' + str(good(q))] += 1
                C['PW and PhiCert witness: ' + str(pcw)] += 1
                if w != top: C['PW at w ≠ ⊤'] += 1
        if okq: anyP = True
        if top in okq: anyT = True
        C['q has a PW pair' if okq else 'q has no PW pair'] += 1
        if okq and top not in okq: C['q: PW only below ⊤'] += 1
        if pcw and not okq: C['PhiCert witness without PW pair'] += 1
    C[f'model: PairCollapseExists={anyP}'] += 1
    C[f'model: CollapseExists(w=⊤)={anyT}'] += 1
    if not anyP:
        C[f'  no-pair model: side-condition pairs {nside}'] += 1
        if best.get('npw') is None or n < best['npw'][0]: best['npw'] = (n, dict(sets=M['sets'], F=F, k=k))

if __name__ == '__main__':
    C = collections.Counter(); best = {}
    ms = load(); print('loaded', len(ms), flush=True)
    for i, (f, m) in enumerate(ms):
        analyse(m, C, best)
        if i % 200 == 0: print('  progress', i, flush=True)
    for kk, vv in sorted(C.items(), key=str): print(f'{vv:6d}  {kk}')
    for key, (nn, M) in best.items():
        print('smallest model without', key, '|L| =', nn, 'k =', M['k']); json.dump(M, open(f'cand_{key}.json', 'w'))
