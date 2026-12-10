# §349 samples only: at each cut with restricted world, which restricted-good on-time elements are F-good?
import sys, json, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
from ivl import stagesOf
st = collections.Counter()
for fn in sys.argv[1:]:
    for M in json.load(open(fn)):
        c = ctx(M); L, F, h, top, k, R, le, n, A = c['L'], c['F'], c['h'], c['top'], c['k'], c['R'], c['le'], c['n'], c['A']
        if not (c['world'] and c['df']): continue
        goodF = lambda g: le[g][A[g]] or g in c['desc'](g)
        for w in range(n):
            if w == top or h[w] < k + 2 or not all(le[F[x][w]][w] for x in R[k] if le[x][w]): continue
            dom = [x for x in range(n) if le[x][w]]
            G = [[L.meet[F[x][y]][w] for y in range(n)] for x in range(n)]
            Aw, Bw, Rw = stagesOf(dom, le, w, 0, G, k + 2, c['H'])
            if not (all(h[z] <= k + 1 for z in Rw[k + 1]) and w not in Rw[k + 1] and any(h[z] > k for z in Rw[k])): continue
            def descw(g):
                out = [w]
                for _ in range(c['H'] + 2): out.append(G[g][out[-1]])
                return out
            gw = [g for g in Rw[k] if g != w and h[g] == k and (le[g][Aw[g]] or g in descw(g))]
            tr = [g for g in gw if goodF(g)]
            ta = [g for g in gw if le[F[g][top]][w]]
            st[('cut', 'nGw>0' if gw else 'nGw=0', 'someTransfers' if tr else 'NONE', 'allTransfer' if len(tr) == len(gw) else 'notAll', 'someTopAbs' if ta else 'noTopAbs')] += 1
for kk, v in sorted(st.items(), key=str): print(v, kk)
