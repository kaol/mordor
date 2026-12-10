# brief run 36, SAMPLES ONLY: print one stored model's cut data.  python3 show.py FILE.json IDX
import sys
sys.path.insert(0, sys.argv[0].rsplit('/', 1)[0])
from envlib import E, load, width
xs = list(load(sys.argv[1])); x, m = xs[int(sys.argv[2])]; s = E(m)
print('src', x.get('src'), '|L|', m.n, 'H', m.h[m.top], 'width', width(m.L), 'N', m.N, 'branch', m.branch, 'w0', m.w0, 'rn4world', s.rn4world(), 'nonbase', s.nonbase())
print('Z atoms', s.atoms, 'lines', s.lines, 'colours', s.cols, 'phi(top)', s.phT, 'fixed', s.fixed())
for c in s.atoms: print('  atom', c, 'rel', s.rel[c], 'lam', m.lam(c), 'lam(rel)', [m.lam(l) for l in s.rel[c]])
for l in s.lines: print('  line', l, 'lam', m.lam(l), 'desc', m.desc(l))
print('cuts', s.cuts)
cuts = s.cuts; le = s.le
for w in cuts:
    mx = not any(w2 != w and le[w][w2] for w2 in cuts); mn = not any(w2 != w and le[w2][w] for w2 in cuts)
    print('  w', w, 'h', s.h[w], 'max' if mx else '', 'min' if mn else '', 'viol', [(c, y, s.envN(c, y)) for c, y in s.viol(w)][:6])
