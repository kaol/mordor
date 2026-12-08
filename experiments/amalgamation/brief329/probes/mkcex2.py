# Briefer: bank the smallest stored W0 model (NoFix dropped) refuting BCertK (K-edge bad pair, B not Cert1).
import sys, json, itertools
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/probes')
from mod import M
R = '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/'
best = None
for r in json.load(open(R + 'runs/w0_models.json')):
    m = M(r['sets'], r['F'])
    if best and m.n >= best[0]: continue
    K = {c: {e for e in m.cols if m.le[e][m.lam(c)]} for c in m.cols}
    for c, c2 in itertools.permutations(m.cols, 2):
        if K[c] & K[c2] or c2 not in K[c]: continue
        B = m.L.meet[m.desc(c)[m.lidx(c)-1]][m.desc(c2)[m.lidx(c2)-1]]
        if m.cert1(B): continue
        if not (m.monotone() and m.W0()): break
        best = (m.n, r, m, c, c2, B); break
n, r, m, c, c2, B = best
st = ('BCertK (W0, NoFix and CG dropped): for every bad pair (c, c\') with a K-edge c\' <= lam(c), B = u_{i(c)-1} meet v_{i(c\')-1} '
      '(meet of the last high descent elements of rows c and c\') is a Cert1 row. FAILS at c=%d, c\'=%d: B=%d (height %d), lam(B)=%s, B in Z=%s.'
      % (c, c2, B, m.h[B], m.lam(B), B in m.Zs))
co = {'H': m.h[m.top], 'n': m.n, 'landing_index': [m.lidx(c), m.lidx(c2)], 'pair': [c, c2],
      'source': 'stored model ' + r['src'] + ' (samples source; refutation checked definitionally, monotone and W0 rechecked)'}
json.dump({'sets': r['sets'], 'F': r['F'], 'statement': st, 'coords': co}, open(R + 'cex/bcertk_w0.json', 'w'))
print(st); print(co)
