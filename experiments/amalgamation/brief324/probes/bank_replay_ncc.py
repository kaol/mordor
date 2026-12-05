r"""Brief run 30 bank replay (samples only; definitional, no SAT): on every model file in bank/ (any world), evaluate
NoClosedCycle in polygon form: if ZT holds (phi(B) != bot for B of height >= 3), no chordless polygon (k = 4..6) of
height-2 lines that are all phi-closed (A <= phi(A) v m implies A <= m).  Also counts polygons whose k-1 lines are closed
(the mutant CPOLYm) and walk cycles via landings of vertex rows (ROT).  Prints per-file results and totals."""
import sys, os, json, glob, itertools
sys.path.insert(0, '/home/user/mordor/experiments/separation'); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import separator_stages as ss
from rotpoly_probe import polygons
tot = dict(files=0, zt=0, cpoly=0, cpolym=0, rot=0, hostpoly=0)
for fn in sorted(glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json')):
    if fn.endswith('index.json'): continue
    d = json.load(open(fn)); ms = d if isinstance(d, list) else [d]
    for m in ms:
        if not isinstance(m, dict) or 'sets' not in m or 'F' not in m: continue
        L = ss.Lat(m['sets']); F = m['F']; n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top; phi = F[bot]
        tot['files'] += 1
        zt = all(phi[y] != bot for y in range(n) if h[y] > 2)
        if not zt: continue
        tot['zt'] += 1
        polys, paths, line = polygons(L, 6); tot['hostpoly'] += bool(polys)
        closed = lambda Lm: all(le[A][Lm] or not le[A][L.join[phi[A]][Lm]] for A in range(n))
        def lam(x):
            y, seen = top, {top}
            while h[y] > 2:
                y = F[x][y]
                if y in seen: return None
                seen.add(y)
            return y
        ms_ = lambda P: [line[P[i], P[(i + 1) % len(P)]] for i in range(len(P))]
        c = [P for P in polys if all(closed(x) for x in ms_(P))]
        cm = [P for P in polys if all(closed(x) for x in ms_(P)[:-1])]
        r = [P for P in polys if all(lam(P[i]) == ms_(P)[i] for i in range(len(P)))]
        tot['cpoly'] += bool(c); tot['cpolym'] += bool(cm); tot['rot'] += bool(r)
        if c or r: print('FAIL', os.path.basename(fn), c[:1], r[:1])
print('TOTAL (models with ZT; SAT-style counts = models where the statement fails / mutant holds):', tot)
