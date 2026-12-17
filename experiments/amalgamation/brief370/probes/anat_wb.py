"""brief370: anatomy of stored WideBot-mutant models (no search): flat columns over ⊥ (F(⊥,B) = ⊥) of height >= 3,
whether each is full (F(B,⊤) = ⊤), lies above an edge meet / below a landing of the cycle, and the edge-meet heights
of the chordless cycles (polygon nondegeneracy)."""
import sys, json
from bf370 import load
for fn in sys.argv[1:]:
    raws = json.load(open(fn)); raws = raws if isinstance(raws, list) else [raws]
    for M, r in zip(load(fn), raws):
        if r.get('col') not in (None, 'WB3', 'WB4', 'WX3'): continue
        k = M.k; n = M.n; h = M.h; le = M.le; F = M.F; top = M.top
        C = M.core(M.nodes())
        flats = [B for B in range(n) if h[B] >= 3 and F[M.bot][B] == M.bot]
        print(fn.split('/')[-1], r.get('col'), 'core', C)
        for cyc in M.simple_cycles(C, 10):
            m = len(cyc); em = [M.meet[cyc[i]][cyc[(i + 1) % m]] for i in range(m)]
            em2 = [M.meet[em[i]][em[(i + 1) % m]] for i in range(m)]
            lam = [M.lam(c) for c in cyc]
            print('  chordless', cyc, 'meet h', h[M.meet_of(cyc)], 'edge meets h', [h[e] for e in em], '2nd-order h', [h[e] for e in em2])
            for B in flats:
                print('    flat B', B, 'h', h[B], 'full', F[B][top] == top, 'above edge meets', [e for e in set(em) if le[e][B]],
                      'below landings', [l for l in set(lam) if le[B][l]], 'is landing', B in lam)
