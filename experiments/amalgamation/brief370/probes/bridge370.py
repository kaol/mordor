"""brief370: where does the TH_1 witness sit relative to a meet-⊥ cycle? (bank / stored-model replay, bf370 only)
For HU_{k-1} models with a chordless cycle of meet ⊥: list
  bridges r: h r = k, F(⊥, r) = ⊥, F(r, ⊤) = ⊤                       (Bridge(3) witnesses)
  TH_1 witnesses r: r ∈ R_1, h r >= k, F(r, ⊤) = ⊤                   (TopBandH(3) witnesses)
and for each: is r a cycle row / a junction row / below a landing of a cycle row / above a junction row."""
import sys
from bf370 import load
for fn in sys.argv[1:]:
    try: Ms = load(fn)
    except Exception as ex: continue
    for i, M in enumerate(Ms):
        k, n, h, le, F = M.k, M.n, M.h, M.le, M.F; top = M.top; bot = M.bot
        htu = lambda x, b0: not any(h[y] >= b0 and le[x][y] and le[F[x][y]][x] for y in range(n))
        if not all(htu(x, k + 2) for x in range(n) if h[x] <= k - 1): continue
        R1 = M.stages(1)[1] if isinstance(M.stages(1), (list, tuple)) else M.stages(1)
        for cyc in M.simple_cycles(M.core(M.nodes()), 10):
            m = len(cyc)
            if M.meet_of(cyc) != bot: continue
            em = [M.meet[cyc[j]][cyc[(j + 1) % m]] for j in range(m)]
            junc = {cyc[(j + 1) % m] for j in range(m) if em[j] != em[(j + 1) % m]}
            lams = [M.lam(c) for c in cyc]
            def where(r):
                return ('row' if r in cyc else '') + ('/junc' if r in junc else '') + ('/belowLand' if any(le[r][L] for L in lams) else '') + ('/aboveJunc' if any(le[J][r] and J != r for J in junc) else '')
            br = [(r, where(r)) for r in range(n) if h[r] == k and le[F[bot][r]][bot] and F[r][top] == top]
            th = [(r, h[r], where(r)) for r in range(n) if r in R1 and h[r] >= k and F[r][top] == top]
            print(fn.split('/')[-1][:50], i, 'k', k, 'cyc', cyc, 'em heights', [h[x] for x in em], '| bridges', br, '| TH1 wit', th)
