"""brief370: consistency replay of noEdgePolygonL on stored models (bf370 only).
For every CHORDLESS cycle C with meet t of height k-2 (depth 2): edge meets em_i = c_i ⊓ c_{i+1}; free edge iff em_i = t;
junction rows = c_{i+1} with em_i ≠ em_{i+1}; polygon-flat columns = B with h B >= k+1, B >= some junction row, F(t,B) <= t.
noEdgePolygonL predicts: HT-up at t (high band) ⟹ a free edge or a polygon-flat column. Prints anatomy of the flat columns:
whether B is a landing (line) of a cycle row, B's height, and HT-up status at every triple / edge meet."""
import sys, glob
from bf370 import load
tot = viol = 0; anat = {}
for fn in sys.argv[1:]:
    try: Ms = load(fn)
    except Exception as ex: print('skip', fn, ex); continue
    for i, M in enumerate(Ms):
        k, n, h, le, F = M.k, M.n, M.h, M.le, M.F
        htu = lambda x, b0: not any(h[y] >= b0 and le[x][y] and le[F[x][y]][x] for y in range(n))
        C0 = M.core(M.nodes())
        for cyc in M.simple_cycles(C0, 10):
            m = len(cyc); t = M.meet_of(cyc)
            if h[t] != k - 2: continue
            em = [M.meet[cyc[j]][cyc[(j + 1) % m]] for j in range(m)]
            free = [j for j in range(m) if em[j] == t]
            junc = sorted({cyc[(j + 1) % m] for j in range(m) if em[j] != em[(j + 1) % m]})
            lams = {M.lam(c) for c in cyc}
            flat = [B for B in range(n) if h[B] >= k + 1 and any(le[J][B] for J in junc) and le[F[t][B]][t]]
            HTt = htu(t, k + 2)
            trip = sorted({em[j] for j in range(m) if em[j] == em[(j + 1) % m]})
            tot += 1
            if HTt and not free and not flat: viol += 1
            key = (HTt, bool(free), bool(flat))
            anat[key] = anat.get(key, 0) + 1
            if HTt:
                print(fn.split('/')[-1][:60], i, 'k', k, 'cyc', cyc, 't', t, 'em', em, 'free', free, 'junc', junc,
                      'flat', [(B, h[B], 'line' if B in lams else '-') for B in flat],
                      'HT@triples', [(x, htu(x, k + 2)) for x in trip], 'HT@nontriple edges', all(htu(x, k + 2) for x in em if x not in trip))
print('depth-2 chordless cycles', tot, '| (HT@t, free edge, polygon-flat) counts', anat, '| noEdgePolygonL violations', viol)
