# §349 samples only: Φ* = ⨆_{r ∈ R_{k−1}} F(r, ⊤); candidate cuts w ≥ Φ* (w ≠ ⊤, h ≥ k+2); which are Φ-cuts
# (F(x, w) ≤ w on R_k ∩ ↓w, R^w_k not tight); hcut violators x and whether they are F-good.
import sys, json, collections, glob, functools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
from ivl import stagesOf
st = collections.Counter()
for fn in sys.argv[1:]:
    for M in json.load(open(fn)):
        c = ctx(M); L, F, h, top, k, R, le, n, A = c['L'], c['F'], c['h'], c['top'], c['k'], c['R'], c['le'], c['n'], c['A']
        if not (c['world'] and c['df']): continue
        good = lambda g: le[g][A[g]] or g in c['desc'](g)
        ps = functools.reduce(lambda v, r: L.join[v][F[r][top]], R[k - 1], 0)
        cands = [w for w in range(n) if w != top and h[w] >= k + 2 and le[ps][w]]
        anyphi = False; vgood = collections.Counter()
        for w in cands:
            viol = [x for x in R[k] if le[x][w] and not le[F[x][w]][w]]
            for x in viol: vgood[(h[x] == k, good(x))] += 1
            if viol: continue
            dom = [x for x in range(n) if le[x][w]]
            G = [[L.meet[F[x][y]][w] for y in range(n)] for x in range(n)]
            _, _, Rw = stagesOf(dom, le, w, 0, G, k + 2, c['H'])
            if any(h[z] > k for z in Rw[k]): anyphi = True
        st[('Φ*=⊤' if ps == top else 'Φ*<⊤', 'ncand>0' if cands else 'ncand=0', 'ΦCUT' if anyphi else 'noΦcut')] += 1
        for kk, v in vgood.items(): st[('violator ontime,good', kk)] += v
for kk, v in sorted(st.items(), key=str): print(v, kk)
