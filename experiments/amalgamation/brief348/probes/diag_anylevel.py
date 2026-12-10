# SAMPLES ONLY: for stored models failing DIP and clean cut: is there a cut w and a level k' such that F ⊓ w on [bot, w]
# satisfies BackGood1At(k')'s hypotheses (w ∉ R^w_{k'+1}, R^w_{k'+1} tight) and every F_w-good g ∈ R^w_{k'}, g != w,
# h g >= k', is an F-good on-time element of R_k?  Also: the same for upper intervals [r, top] with F ⊔ r.
import sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bf import C
B = json.load(open(sys.argv[1]))
for M in sorted(B, key=lambda m: (m['n'], m['k'])):
    c = C(M['sets'], M['F'], M['k']); k = c.k; le = c.le; h = c.h; L = c.L
    goodF = {g for g in c.ontime() if c.good(g)}
    hits = []
    for w in range(c.n):
        if w == c.top: continue
        dom = [x for x in range(c.n) if le[x][w]]
        Gl = [[L.meet[c.F[x][y]][w] if (le[x][w] and le[y][w]) else 0 for y in range(c.n)] for x in range(c.n)]
        for kp in range(0, h[w]):
            Rw = c.stages(Gl, dom, w, c.bot, kp + 1)
            if w in Rw[kp + 1] or any(h[z] > kp + 1 for z in Rw[kp + 1]): continue
            gs = [g for g in Rw[kp] if g != w and h[g] >= kp and (le[g][c.a(g, Gl, w)] or g in c.desc(g, Gl, w))]
            if gs and all(g in goodF for g in gs): hits.append((w, h[w], kp, gs))
    print(M['src'], 'n', c.n, 'H', c.H, 'k', k, 'goodF', sorted(goodF), 'lower-cut hits (w,h,k\',goods):', hits[:6])
