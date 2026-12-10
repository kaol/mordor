# §345 samples only. For on-time r ∈ R_{k-1}, G = F ⊔ r on [r,⊤]. BG1 hypotheses for G at level 1: ⊤ ∉ R^G_2, R^G_2
# tight (interval height ≤ 2). Then backGood1_one_all gives a G-good g ∈ R^G_1, h_G g ≥ 1, g ≠ ⊤. Check per model:
# (E) some on-time r satisfies the hypotheses; (S) R^G_1 ⊆ R_k and R^G_2 ⊆ R_{k+1} for every on-time r;
# (T) every G-good g ∈ R^G_1 (g ≠ ⊤, h_G ≥ 1) is F-good, lies in R_k, h(g) ≥ k.
import sys, json, collections
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import separator_stages as ss
from ivl import stagesOf
C = collections.Counter()
for fn in sys.argv[1:]:
    for M in json.load(open(fn)):
        k = M['k']; L = ss.Lat(M['sets']); F = M['F']; n = L.n; le = L.le; h = L.rank; top = L.top; H = L.height
        A, B, R = stagesOf(range(n), le, top, 0, F, k + 1, H)
        if not (top not in R[k + 1] and all(h[z] <= k + 1 for z in R[k + 1]) and any(h[z] > k for z in R[k])): continue
        def desc(G, g):
            out = [top]
            for _ in range(H + 1): out.append(G[g][out[-1]])
            return out
        Fd = {x: {y: F[x][y] for y in range(n)} for x in range(n)}
        goodF = lambda g: le[g][A[g]] or g in desc(Fd, g)
        E = False; Sok = True; Tok = True; Tany = False
        for r in R[k - 1]:
            if h[r] != k - 1: continue
            dom = [x for x in range(n) if le[r][x]]
            G = {x: {y: L.join[F[x][y]][r] for y in dom} for x in dom}
            hg = {}
            for x in sorted(dom, key=lambda x: h[x]): hg[x] = max([hg[w] + 1 for w in L.covers_dn[x] if w in hg] or [0])
            AG, BG, RG = stagesOf(dom, le, top, r, G, 2, H)
            fix = AG[r] == r
            C[('aG(r)=r' if fix else 'aG(r)>r', 'R1sub' if RG[1] <= R[k] else 'R1 not sub', 'R2sub' if RG[2] <= R[k + 1] else 'R2 not sub')] += 1
            if fix and RG[1] <= R[k]: C[('fix,R1sub: hyp', top not in RG[2] and all(hg[z] <= 2 for z in RG[2]))] += 1
            if not (RG[1] <= R[k] and RG[2] <= R[k + 1]): Sok = False
            hyp = top not in RG[2] and all(hg[z] <= 2 for z in RG[2])
            if not hyp: continue
            E = True
            gg = [g for g in RG[1] if g != top and hg[g] >= 1 and (le[g][AG[g]] or g in desc(G, g))]
            C['G-good exists (sanity)' if gg else 'NO G-good (BUG?)'] += 1
            for g in gg:
                ok = goodF(g) and g in R[k] and h[g] >= k
                Tany |= ok
                if not ok: Tok = False; C['T fails: ' + ','.join(x for x, c in [('notFgood', not goodF(g)), ('notRk', g not in R[k]), ('low', h[g] < k)] if c)] += 1
        C[('E', E)] += 1; C[('S all r', Sok)] += 1; C[('T all g', Tok)] += 1; C[('some transferred g', Tany)] += 1
for kk, vv in sorted(C.items(), key=str): print(vv, kk)
