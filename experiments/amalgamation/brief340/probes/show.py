# brief run 35 (samples): print one stored model's cut/violator anatomy.  usage: show.py POOLINDEX|SRC-substring
import sys, json
sys.path.insert(0, sys.argv[2] if len(sys.argv) > 2 else '.')
from cutlib import C, M
pool = json.load(open('pool_w0.json'))
key = sys.argv[1]
xs = [x for x in pool if key in x['src']] if not key.isdigit() else [pool[int(key)]]
for x in xs[:3]:
    m = M(x['sets'], x['F']); s = C(m); F = m.F; L = m.L; h = L.rank
    print('src', x['src'], '|L|', m.n, 'H', L.height, 'N', m.N, 'branch', m.branch, 'phi(top)', s.phT, 'h', h[s.phT])
    print(' Z', m.Z, 'atoms', m.atoms, 'M2', m.M2)
    print(' fixed', [q for q in m.atoms if m.fixed(q)])
    for q in m.Z:
        print(f'  row {q}: desc {m.desc(q)} lam {m.lam(q)} mu {m.mu(q)}')
    for w in s.cuts:
        print(f' cut {w} (h{h[w]}): viol {s.viol(w)} fixed_w {s.fixed_w(w)}')
        for c, y in s.viol(w): print(f'    viol c={c} y={y} (h{h[y]}) F(c,y)={F[c][y]} (h{h[F[c][y]]}) phi(y)={F[m.bot][y]} rdesc(c)={s.rdesc(c, w)}')
    print(' covers_up:', {i: L.covers_up[i] for i in range(m.n)})
