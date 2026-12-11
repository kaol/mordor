"""Brief run 40, RUN 1 of 5 (SAMPLES ONLY, not evidence): anatomy of the stored level-k residue models.
Loads every stored model JSON under experiments/amalgamation with keys sets, F, k (k >= 2), keeps those in
W(k) ∧ DiagFree(k) (⊤ ∉ R_{k+1}, R_{k+1} tight, R_k not tight; no r ∈ R_i, 1 <= i < k, h r >= i, r <= F(r, r)),
dedupes, and for every on-time q (q ∈ R_k, h q = k, q ≠ ⊤) records:
  good, rise, λ_q, cell type F(q, λ_q) (= q / = λ / other), λ_q ∈ R_k, Φ_q(λ_q) (= q?), W_q = Φ_q(⊤) (>= q?),
  COLLAPSE at q: M_q = {⊥} ∪ ↑q (a complete sublattice), G_q(⊥, y) = ρ Φ_q(y), G_q(x, y) = ρ F(x, y) for x >= q,
  ρ(v) = v if q <= v else ⊥. CW(q) := ⊤ ∉ R^{G_q}_2 and every z ∈ R^{G_q}_2 has h_{M_q}(z) <= 2.
  (Proved on paper: CW(q) ⟹ q good, via backGood1_one_all on M_q + not_good_of_ahead; checked here as a sanity column.)
Prints counters only. Not a search; no claim is evidence."""
import sys, json, glob, collections, functools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
import separator_stages as ss
from ivl import stagesOf

def load():
    seen = set(); out = []
    for f in sorted(glob.glob('/home/user/mordor/experiments/amalgamation/**/*.json', recursive=True)):
        try: d = json.load(open(f))
        except Exception: continue
        for m in (d if isinstance(d, list) else [d]):
            if not (isinstance(m, dict) and 'F' in m and 'sets' in m and isinstance(m.get('k'), int) and m['k'] >= 2): continue
            key = (tuple(m['sets']), tuple(map(tuple, m['F'])), m['k'])
            if key in seen: continue
            seen.add(key); out.append((f, m))
    return out

def analyse(M, C, ex):
    k = M['k']; L = ss.Lat(M['sets']); F = M['F']; n = L.n; le = L.le; h = L.rank; top = L.top; H = L.height
    A, B, R = stagesOf(range(n), le, top, 0, F, k + 2, H)
    if not (top not in R[k + 1] and all(h[z] <= k + 1 for z in R[k + 1]) and any(h[z] > k for z in R[k])): return
    if any(h[r] >= i and le[r][F[r][r]] for i in range(1, k) for r in R[i]): return
    C['models'] += 1; C[f'models k={k}'] += 1
    jn = L.join
    def desc(g, s=top):
        out = [s]
        for _ in range(H + 2): out.append(F[g][out[-1]])
        return out
    phi = lambda q, z: functools.reduce(lambda v, r: jn[v][F[r][z]], L.covers_dn[q], 0)
    lam = lambda q: next((z for z in desc(q) if h[z] <= k + 1), None)
    good = lambda g: le[g][A[g]] or g in desc(g)
    Q = [q for q in R[k] if q != top and h[q] == k]
    anyCW = False; anyPC = False; pcCW = 0
    for q in Q:
        C['q'] += 1
        g = good(q); rise = le[q][A[q]] and A[q] != q
        l = lam(q); W = phi(q, top)
        C['q good' if g else 'q not good'] += 1
        pcw = rise or phi(q, l) == q
        if pcw: anyPC = True
        if phi(q, l) == q: C['Φ-fixed q: W_q >= q' if le[q][W] else 'Φ-fixed q: W_q not >= q (impossible)'] += 1
        if F[q][l] == q:
            C['cell F(q,λ)=q'] += 1
            C['  ... λ ∈ R_k' if l in R[k] else '  ... λ ∉ R_k'] += 1
            C['  ... Φ-fixed' if phi(q, l) == q else '  ... NOT Φ-fixed (CellFix fails?!)'] += 1
        # collapse at q
        dom = [0] + [x for x in range(n) if le[q][x]]
        rho = lambda v: v if le[q][v] else 0
        G = {x: {y: (rho(phi(q, y)) if x == 0 else rho(F[x][y])) for y in dom} for x in dom}
        for x in dom:
            for y in dom:
                for x2 in dom:
                    if le[x][x2]: assert le[G[x][y]][G[x2][y]] and le[G[y][x]][G[y][x2]], 'G not monotone'
        hM = {0: 0}
        for x in sorted(dom[1:], key=lambda x: h[x]):
            hM[x] = 1 + max([hM[w] for w in L.covers_dn[x] if w in hM and w != 0] or [0])
        AG, BG, RG = stagesOf(dom, le, top, 0, G, 3, H)
        topin = top in RG[2]; tight = all(hM[z] <= 2 for z in RG[2])
        cw = (not topin) and tight
        C['CW(q)' if cw else 'not CW(q)'] += 1
        if not cw:
            C['  CW fails: ⊤ ∈ R^G_2' if topin else '  CW fails: ⊤ ∉ R^G_2 but R^G_2 not tight'] += 1
            C['  CW fails and ⊤ ∈ R^G_1' if top in RG[1] else '  CW fails, ⊤ ∉ R^G_1'] += 1
            C['  W_q >= q' if le[q][W] else '  W_q not >= q'] += 1
        if cw:
            anyCW = True
            C['CW ⟹ good: ' + str(g)] += 1
            C['CW and PhiCert witness' if pcw else 'CW and not PhiCert witness'] += 1
            C['CW, a_G(⊥) = ⊥' if AG[0] == 0 else 'CW, a_G(⊥) ≠ ⊥'] += 1
        if pcw: C['PhiCert witness: CW' if cw else 'PhiCert witness: not CW'] += 1
        # base-row variant: Φ^B_q(y) = join of F(r, y) over r ∈ R_{k-1}, r < q
        phB = lambda z: functools.reduce(lambda v, r: jn[v][F[r][z]], [r for r in R[k - 1] if le[r][q] and r != q], 0)
        GB = {x: {y: (rho(phB(y)) if x == 0 else rho(F[x][y])) for y in dom} for x in dom}
        AB, BB, RB = stagesOf(dom, le, top, 0, GB, 3, H)
        cwb = top not in RB[2] and all(hM[z] <= 2 for z in RB[2])
        C['CWB(q) (base rows of R_{k-1} below q)' if cwb else 'not CWB(q)'] += 1
        # μ_k(q) := Φ_q(λ_q)
        v = phi(q, l)
        rel = '=q' if v == q else '<q' if le[v][q] else '>q' if le[q][v] else 'incomp'
        C[f'Φ_q(λ_q) {rel}' + (' λ∈R_k' if l in R[k] else ' λ∉R_k')] += 1
        if rel != '=q' and l not in R[k]:
            C['  exiting, not fixed: Φ_q(λ) on-time in R_k' if (v in R[k] and h[v] == k and v != top) else f'  exiting, not fixed: Φ_q(λ) h={h[v]} in R_k={v in R[k]}'] += 1
        # Φ-descent of q from ⊤
        u = top; seq = [u]
        for _ in range(H + 2): u = phi(q, u); seq.append(u)
        mu = next((z for z in seq if h[z] <= k + 1), None)
        C['Φ-descent gfp <= q' if le[seq[-1]][q] else 'Φ-descent gfp not <= q'] += 1
        C['Φ-landing = λ_q' if mu == l else 'Φ-landing < λ_q' if (mu is not None and le[mu][l]) else 'Φ-landing other'] += 1
    C['model has CW q' if anyCW else 'model has no CW q'] += 1
    C['model has PhiCert witness' if anyPC else 'model has NO PhiCert witness (?!)'] += 1

if __name__ == '__main__':
    C = collections.Counter(); ex = []
    ms = load(); print('loaded', len(ms), flush=True)
    for i, (f, m) in enumerate(ms):
        analyse(m, C, ex)
        if i % 200 == 0: print('  progress', i, flush=True)
    for kk, vv in sorted(C.items(), key=str): print(f'{vv:6d}  {kk}')
