# §350 anatomy of no-cut models (exact SAT models from pc6): for every w ≠ ⊤, h ≥ k+2, which rows x ∈ R_k ∩ ↓w break
# F(x, w) ≤ w (by stage: R_0, R_1..R_{k-1}, R_k \ R_{k-1}; on-time or not; F-good or not), and Φ* = ⨆_{R_{k-1}} F(r, ⊤).
import sys, json, collections, functools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
st = collections.Counter()
for fn in sys.argv[1:]:
    for M in json.load(open(fn)):
        c = ctx(M); L, F, h, top, k, R, le, n, A = c['L'], c['F'], c['h'], c['top'], c['k'], c['R'], c['le'], c['n'], c['A']
        good = lambda g: le[g][A[g]] or g in c['desc'](g)
        ps = functools.reduce(lambda v, r: L.join[v][F[r][top]], R[k - 1], 0)
        st[(M['col'], 'Φ*=⊤' if ps == top else 'Φ*<⊤')] += 1
        lowest = collections.Counter()
        for w in range(n):
            if w == top or h[w] < k + 2: continue
            viol = [x for x in R[k] if le[x][w] and not le[F[x][w]][w]]
            stage = lambda x: next(j for j in range(k + 1) if x in R[j])
            if viol:
                j = min(stage(x) for x in viol); lowest[j] += 1
                if j == k: st[(M['col'], 'only R_k\\R_{k-1} violators', 'all good' if all(good(x) for x in viol) else 'some bad')] += 1
        for j, v in lowest.items(): st[(M['col'], 'w with lowest violator stage', j)] += v
for kk, v in sorted(st.items(), key=str): print(v, kk)
