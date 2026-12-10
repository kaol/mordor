# §349: for every (g, w) witnessing CT0/CT1 in a dumped model, does the restriction G = F ⊓ w on ↓w satisfy the
# restricted world (g ∈ R^w_k, R^w_{k+1} tight, w ∉ R^w_{k+1}, R^w_k not tight, DiagFree^w)? Own brute force.
import sys, json, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
from ivl import stagesOf
st = collections.Counter()
for fn in sys.argv[1:]:
    for M in json.load(open(fn)):
        if M['col'] not in ('CT0', 'CT1', 'CT0m'): continue
        c = ctx(M); L, F, h, top, k, R, le, n, A = c['L'], c['F'], c['h'], c['top'], c['k'], c['R'], c['le'], c['n'], c['A']
        assert c['world'] and c['df']
        good = lambda g: le[g][A[g]] or g in c['desc'](g)
        anyreal = False
        for g in R[k]:
            if g == top or h[g] != k or good(g): continue
            for w in range(n):
                if w == top or h[w] < k + 2 or not le[g][w] or not le[F[g][w]][w]: continue
                z = w; hit = False
                for _ in range(c['H'] + 2):
                    if z == g: hit = True; break
                    z = F[g][z]
                if not hit: continue
                cutw = all(le[F[x][w]][w] for x in R[k] if le[x][w])
                dom = [x for x in range(n) if le[x][w]]
                G = [[L.meet[F[x][y]][w] for y in range(n)] for x in range(n)]
                Aw, Bw, Rw = stagesOf(dom, le, w, 0, G, k + 2, c['H'])
                ginw = g in Rw[k]; tight = all(h[z] <= k + 1 for z in Rw[k + 1]); wout = w not in Rw[k + 1]
                nt = any(h[z] > k for z in Rw[k])
                dfw = not any(h[r] >= i and le[r][G[r][r]] for i in range(1, k) for r in Rw[i])
                topabs = le[F[g][top]][w]
                key = (M['col'], 'cut' if cutw else 'nocut', 'g∈Rw' if ginw else 'g∉Rw', 'tight' if tight else 'NT', 'wout' if wout else 'win', 'nt' if nt else 'T', 'df' if dfw else 'ndf', 'topabs' if topabs else 'leak')
                st[key] += 1
                if cutw and ginw and tight and wout and nt and dfw: anyreal = True; print('REAL', fn, M['idx'], 'g', g, 'w', w, 'topabs', topabs)
        st[(M['col'], 'model_has_real', anyreal)] += 1
for kk, v in sorted(st.items(), key=str): print(v, kk)
