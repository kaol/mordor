"""brief393 anat393b.py (SAMPLES ONLY): cross-run quantities on stored atom triangles: T* = T_joint, F(bot,T*), F(t,T*),
AF (F(t,T*) <= F(bot,T*) v t), XF (for junction x and its opposite atom t': F(t',T*) <= F(x,T*) v lam_x),
CF (D_t = F(t,Q_t) v t <= Pi), and Q_t equality."""
import sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief393/probes')
from lat393 import Model, simple_cycles, chordless
for path in sys.argv[1:]:
    try: m = Model(path)
    except AssertionError as ex: print(path, 'skip', ex); continue
    if m.k != 2: continue
    seen = set()
    for cyc in simple_cycles(m, 9):
        if frozenset(cyc) in seen or not chordless(m, cyc): continue
        seen.add(frozenset(cyc)); st = m.structure(cyc)
        if st['change'] or len(st['eat']) != 3: continue
        eat = st['eat']; J = st['J']; Pi = m.J(eat); T = m.least_prefixed(J, eat); F = m.F; b = m.bot
        Q = {t: m.least_prefixed(m.J([m.lam(c) for c in cyc if m.le[t][c]]), [t]) for t in eat}
        AF = {t: m.le[F[t][T]][m.jn[F[b][T]][t]] for t in eat}
        CF = {t: m.le[m.jn[F[t][Q[t]]][t]][Pi] for t in eat}
        XF = []
        for x in cyc:
            at = [t for t in eat if m.le[t][x]]
            if len(at) == 2:
                (op,) = [t for t in eat if t not in at]
                XF.append((x, op, m.le[F[op][T]][m.jn[F[x][T]][m.lam(x)]]))
        allout = all(m.output(e, t, Q[t]) for (c, e, t) in st['tme'])
        carout = all(m.output(e, t, Q[t]) for (c, e, t) in st['tme'] if st['carried'][(c, e, t)])
        print(path.split('/')[-1], cyc, 'J', J, 'top', m.top, 'T*', T, 'Pi', Pi, 'u', m.u, 'F(bot,T*)', F[b][T],
              'F(t,T*)', {t: F[t][T] for t in eat}, 'Q', Q, 'AF', AF, 'CF', CF, 'XF', XF, 'carried-out', carout, 'all-out', allout)
