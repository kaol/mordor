"""brief390 absorb390.py (bank replay, samples only): OppositeAbsorption on atom triangles. For a change-free minimal set
C with exactly 3 edge atoms and each junction x = t_a v t_b of C: P_x = least F_x-prefixed bound of C's lines;
certified rows = targets of an edge p -> c over an atom t <= x that is region-clean; D_x = join of the other rows.
certCover_region gives P_x <= F(x,P_x) v x v D_x. Reports whether D_x <= F(x,P_x) v lam_x (absorption: then
land_capture_row at s = x closes, P_x <= lam_x), and P_x."""
import sys, os
from replay390 import analyse
for fn in sys.argv[1:]:
    try: m, res = analyse(fn)
    except AssertionError: continue
    for r in res:
        C = r['C']; le = m.le
        if C.che: continue
        eat = sorted({t for (c, e, t) in C.tme})
        if len(eat) != 3: continue
        clean = {(c, e, t) for (c, e, t) in C.tme if not [B for B in C.region(c, e, t) if m.pin(t, B)]}
        junc = [x for x in C.S if sum(1 for t in eat if le[t][x]) >= 2]
        out = []
        for x in junc:
            Px = m.least(C.J, [x])
            cert = {e for (c, e, t) in clean if le[t][x]}
            D = m.join([c for c in C.S if c not in cert]) if any(c not in cert for c in C.S) else 0
            rhs = m.jn[m.F[x][Px]][C.lines[x]]
            out.append((x, Px, sorted(c for c in C.S if c not in cert), int(le[D][rhs])))
        print(f"{os.path.basename(fn):40s} {r['cyc']} J {r['J']} top {m.top} HU0 {int(m.HU0)} region-clean {len(clean)}/{len(C.tme)} (x, P_x, uncertified, absorbed) {out}")
