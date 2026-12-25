"""brief393 anat393.py (SAMPLES ONLY, not evidence): anatomy of change-free chordless cycles with exactly three edge
atoms (atom triangles) in stored models. Per triangle: J, Pi = join of the edge atoms, per atom t: J_t (join of lines of
S-rows above t), Q_t (least F_t-prefixed bound >= J_t), F(t,Q_t), D_t = F(t,Q_t) v t, heights, outputs at Q_t
(carried / head), region pins; joint bound T_joint; per junction x: P_x (least F_x-prefixed >= J), F(x,P_x).
argv: model json files."""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief393/probes')
from lat393 import Model, simple_cycles, chordless


def analyse(path, maxlen=9, verbose=True):
    m = Model(path)
    if m.k != 2:
        return []
    res = []
    seen = set()
    for cyc in simple_cycles(m, maxlen):
        key = frozenset(cyc)
        if key in seen or not chordless(m, cyc):
            continue
        seen.add(key)
        st = m.structure(cyc)
        if st['change'] or len(st['eat']) != 3:
            continue
        h = m.h
        Pi = m.J(st['eat'])
        rec = dict(file=path.split('/')[-1], cyc=cyc, J=st['J'], top=m.top, hJ=h[st['J']], Pi=Pi, hPi=h[Pi], u=m.u, hu=h[m.u])
        per = {}
        for t in st['eat']:
            above = [c for c in cyc if m.le[t][c]]
            Jt = m.J([m.lam(c) for c in above])
            Qt = m.least_prefixed(Jt, [t])
            Ft = m.F[t][Qt]
            Dt = m.jn[Ft][t]
            per[t] = dict(rows=above, Jt=Jt, hJt=h[Jt], Qt=Qt, hQt=h[Qt], FtQ=Ft, hFtQ=h[Ft], Dt=Dt, hDt=h[Dt],
                          DleqPi=m.le[Dt][Pi], PileqD=m.le[Pi][Dt], FtJ=m.F[t][st['J']], FtTop=m.F[t][m.top])
        rec['per'] = per
        rec['Tjoint'] = m.least_prefixed(st['J'], st['eat'])
        outs = []
        for (c, e, t) in st['tme']:
            Qt = per[t]['Qt']
            outs.append(((c, e, t), 'carried' if st['carried'][(c, e, t)] else 'HEAD', m.output(e, t, Qt), len(m.region_pins(c, e, t))))
        rec['outs'] = outs
        junc = []
        for x in cyc:
            ats = [t for t in st['eat'] if m.le[t][x]]
            if len(ats) == 2:
                Px = m.least_prefixed(st['J'], [x])
                junc.append((x, ats, Px, h[Px], m.F[x][Px], h[m.F[x][Px]], m.le[m.F[x][Px]][Pi]))
        rec['junc'] = junc
        res.append(rec)
        if verbose:
            print(rec['file'], 'cyc', cyc, 'lines', [m.lam(c) for c in cyc], 'J', st['J'], 'h', h[st['J']], 'top', m.top,
                  'Pi', Pi, 'h', h[Pi], 'u', m.u, 'h', h[m.u], 'Tjoint', rec['Tjoint'])
            for t, d in per.items():
                print('   atom', t, d)
            for o in outs:
                print('   edge', o)
            for j in junc:
                print('   junction x, atoms, P_x, h, F(x,P_x), h, F<=Pi:', j)
    return res


if __name__ == '__main__':
    for p in sys.argv[1:]:
        try:
            analyse(p)
        except AssertionError as ex:
            print(p, 'skip', ex)
