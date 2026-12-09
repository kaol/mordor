# Brief run 34: replay SAT dumps of ks_probe34 through the brief332 definitional checker mdl.py (independent of
# ks_probe34.check): monotone, W0 via (T), then every witness (w, q) of "q mu-fixed in F_w, not mu-fixed in F",
# with flags P = phi(top) <= w and T = Tb_w at q; for RDX dumps, the non-base list and the cut list.
import sys, json
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
from reduce import restrict, M
from jtred import base
def witnesses(m):
    out = []; le, h = m.le, m.h
    for w in range(m.n):
        if h[w] < 3 or w == m.top: continue
        ys, s = restrict(m, w)
        for qi in s.fixset():
            q = ys[qi]
            if m.fixed(q): continue
            P = le[m.phi[m.top]][w]
            T = all(not le[m.L.meet[m.F[q][y]][w]][q] for y in m.hi if le[y][w])
            out.append(dict(w=w, q=q, P=P, T=T, landW=ys[s.lam(qi)], lamF=m.lam(q), Fqtop=m.F[q][m.top], phitop=m.phi[m.top]))
    return out
def cuts(m):
    le, h = m.le, m.h; out = []
    for w in range(m.n):
        if h[w] < 3 or w == m.top or not le[m.phi[m.top]][w]: continue
        if all(not le[m.L.meet[m.F[x][y]][w]][x] for x in m.Z if x != m.bot and le[x][w] for y in m.hi if le[y][w]): out.append(w)
    return out
if __name__ == '__main__':
    for fn in sys.argv[1:]:
        for r in json.load(open(fn)):
            m = M(r['sets'], r['F'])
            print(fn.split('/')[-1][:30], 'lattice', r.get('lattice'), '|L|', m.n, 'H', m.h[m.top], 'mono', m.mono(), 'W0', m.W0(),
                  'fix', sorted(m.fixset()), 'cols', m.cols(), 'base', base(m))
            ws = witnesses(m); print('   witnesses', len(ws), ws[:3])
            print('   cuts', cuts(m)[:10])
