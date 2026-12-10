# §345: brute-force check of PreDiagCollapse on stored residue models. For p ∈ R_i (1 ≤ i ≤ k-1, i ≤ h p) whose row
# descent from ⊤ meets p (descent-good, hence F(p,p) ≤ p), G = F ⊔ p on [p, ⊤]:
#   (P1) a_G(p) = p;  (P0) R^G_1 ⊆ R_{i+1};  (P2) R^G_2 ⊆ R_{i+2}  [brief run 37's open step (i)].
import sys, json, collections
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import separator_stages as ss
from ivl import stagesOf
C = collections.Counter(); bad = []
for fn in sys.argv[1:]:
    for M in json.load(open(fn)):
        k = M['k']; L = ss.Lat(M['sets']); F = M['F']; n = L.n; le = L.le; h = L.rank; top = L.top; H = L.height
        A, B, R = stagesOf(range(n), le, top, 0, F, k + 2, H)
        world = top not in R[k + 1] and all(h[z] <= k + 1 for z in R[k + 1]) and any(h[z] > k for z in R[k])
        diagfree = not any(h[r] >= i and le[r][F[r][r]] for i in range(1, k) for r in R[i])
        if not (world and diagfree): continue
        for i in range(1, k):
            for p in R[i]:
                if h[p] < i: continue
                d = [top]
                for _ in range(H + 1): d.append(F[p][d[-1]])
                if p not in d: continue
                dom = [x for x in range(n) if le[p][x]]
                G = {x: {y: L.join[F[x][y]][p] for y in dom} for x in dom}
                AG, BG, RG = stagesOf(dom, le, top, p, G, 2, H)
                r = (AG[p] == p, RG[1] <= R[i + 1], RG[2] <= R[i + 2])
                C[('i', i, 'k', k, 'P1 P0 P2', r)] += 1
                if not r[2]: bad.append(dict(sets=M['sets'], F=F, k=k, i=i, p=p, src=fn))
for kk, vv in sorted(C.items(), key=str): print(vv, kk)
if bad:
    b = min(bad, key=lambda m: len(m['sets'])); print('smallest P2 failure', len(b['sets']), 'p', b['p'], 'i', b['i'], 'k', b['k'], b['src'])
    json.dump(b, open('pdc_p2_fail.json', 'w'))
