"""§34.3z³⁷⁶ anat376.py (samples, not evidence): for each model, the shortest cycle of height-k rows (NCCr), its lines,
which lines are flat over ⊥ / full / bridges, and every bridge with the cycle lines it lies below."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation'); sys.path.insert(0, '../verdict375')
import separator_stages as ss, vrf375
for fn in sys.argv[1:]:
    M = json.load(open(fn)); Ms = M if isinstance(M, list) else [M]
    for m in Ms:
        sets, F, k = m['sets'], m['F'], m['k']; d = vrf375.run(sets, F, k)
        L = ss.Lat(sets); n = L.n; le = L.le; h = L.rank; top = L.top
        def desc(q):
            u = top; out = [u]
            for _ in range(n + 2):
                if h[u] <= k + 1: return out
                u = F[q][u]; out.append(u)
        cyc = d['shortest']; ls = {q: desc(q)[-1] for q in cyc}
        print(fn.split('/')[-1][:40], {kk: d[kk] for kk in ('HU', 'TK', 'st_top', 'Rsizes', 'meet')})
        for q in cyc:
            l = ls[q]; ds = desc(q)
            print(f'  row {q} desc {ds} (h {[h[u] for u in ds]}) line {l}: F(⊥,l)={F[0][l]} F(l,⊤)={F[l][top]} F(q,⊤)={F[q][top]}')
        br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
        print('  bridges', [(r, h[r], [q for q in cyc if le[r][ls[q]]]) for r in br])
