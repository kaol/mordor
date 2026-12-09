# Briefer run 33 (SAMPLES): inspect mixed 2-cycles in stored models of the world w0L + w0A (Tb at atom rows of Z only).
import sys, json, os, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mdl import M
A = '/home/user/mordor/experiments/amalgamation/'
files = [A + 'bank/s330_bcertflat_width_h8.json'] + glob.glob(A + 'direct330/ks_BWlS*_h.json') + glob.glob(A + 'direct330/ks_BWlB*_h.json')
seen = set()
for f in files:
    d = json.load(open(f)); d = d if isinstance(d, list) else [d]
    for r in d:
        key = json.dumps(r['F'])
        if key in seen: continue
        seen.add(key)
        m = M(r['sets'], r['F']); le, h = m.le, m.h
        for c, d_ in m.cyc2():
            for (x, y) in ((c, d_), (d_, c)):
                U, V = m.U(x), m.U(y)
                if le[x][U] and not le[y][V]:
                    J = m.L.join[x][y]
                    print(f.split('/')[-1], 'n', m.n, 'H', h[m.top], 'c', x, 'd', y, 'J', J, 'h', h[J], 'inZ', J in m.Zs, 'lamJ', m.lam(J),
                          'descc', m.desc(x)[:m.lidx(x) + 2], 'descd', m.desc(y)[:m.lidx(y) + 2], 'descJ', m.desc(J)[:m.lidx(J) + 2],
                          'atomsbelowJ', [a for a in m.atoms if le[a][J]], 'tbJ', all(not le[m.F[J][w]][J] for w in m.hi),
                          'cols', m.cols())
