# brief run 36: INDEPENDENT definitional replay (envlib, plain Python) of EVv / EVT / EVF / EVR on stored models.
#   EVv: some candidate cut w and envN violator (c, y) at w with >= 2 lines of Z above c
#   EVT: some F^T violator (F^T(c,y) = meet of F(m,y) over lines m of Z above c, else F(c,y)) under >= 2 lines, c not mu-fixed
#   EVF: some envN violator with c not mu-fixed            EVR: some envN violator in the residual (LineDip fails)
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from envlib import load, E
cnt = collections.Counter()
for k, (x, m) in enumerate(load(sys.argv[1])):
    if not m.w0: cnt['notW0'] += 1; continue
    s = E(m); le, meet, top = s.le, s.meet, s.top
    fixed = set(s.fixed())
    up = {c: [l for l in s.lines if le[c][l]] for c in s.atoms}
    def FT(c, y):
        r = top
        for l in (up[c] or [c]): r = meet[r][s.F[l][y]]
        return r
    ev = et = ef = er = False
    for w in s.cuts:
        for c in s.atoms:
            if c not in s.Zs or not le[c][w]: continue
            for y in s.hi:
                if not le[y][w]: continue
                if le[meet[s.envN(c, y)][w]][c]:
                    if len(up[c]) >= 2: ev = True
                    if c not in fixed: ef = True
                    if up[c] and all((not le[meet[m.lam(l)][w]][c]) or (m.lam(l) in up[c]) for l in up[c]): er = True
                if len(up[c]) >= 2 and c not in fixed and le[meet[FT(c, y)][w]][c]: et = True
    tag = x.get('col', '?')
    cnt[tag, 'EVv', ev] += 1; cnt[tag, 'EVT', et] += 1; cnt[tag, 'EVF', ef] += 1; cnt[tag, 'EVR', er] += 1
for kk, v in sorted(cnt.items(), key=str): print(kk, v)
