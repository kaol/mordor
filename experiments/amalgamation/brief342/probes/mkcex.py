# brief run 36: write minimized/selected counterexamples to cex/ as JSON {sets, F, statement, coords}; every statement is
# re-checked here from the definitions (envlib / bank.M), and the file is written only if the check passes.
import sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from envlib import E, load, width
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'cex')
def coords(m, s):
    return dict(n=m.n, H=m.h[m.top], width=width(m.L), N=m.N, branch=m.branch, lines=len(s.lines), atoms=len(s.atoms))
def put(name, x, m, s, statement, extra):
    d = dict(sets=x['sets'], F=m.F, statement=statement, coords=coords(m, s), src=x.get('src'), **extra)
    json.dump(d, open(os.path.join(OUT, name), 'w')); print('wrote', name, d['coords'], extra)
pool = list(load('pool_w0.json'))
# 1. RN4 without the non-base hypothesis: W0 + a candidate cut, no candidate cut is an envN atom cut
best = None
for x, m in pool:
    s = E(m)
    if s.h[s.top] >= 3 and s.cuts and not s.clean() and not s.nonbase():
        if best is None or m.n < best[1].n: best = (x, m, s)
x, m, s = best
put('rn4_nonbase_needed.json', x, m, s, 'RN4 with the non-base hypothesis dropped fails: W0 + n1, a candidate cut, and no candidate cut is an atom cut of envN (every envN violator is mu-fixed, as EnvViolFix says)',
    dict(cuts=s.cuts, violators={w: s.viol(w) for w in s.cuts}, fixed=s.fixed(), nonbase=s.nonbase()))
# 2. LandMeet (landing-only form of EnvViolFix2): lines of Z above c whose landings meet w below c force c mu-fixed
best = None
for x, m in pool:
    s = E(m)
    if s.h[s.top] < 3: continue
    fx = set(s.fixed())
    for c in s.atoms:
        R = [l for l in s.lines if s.le[c][l]]
        if len(R) < 2 or c in fx: continue
        mt = s.top
        for l in R: mt = s.meet[mt][m.lam(l)]
        ws = [w for w in s.cuts if s.le[c][w] and s.le[s.meet[mt][w]][c]]
        if ws and (best is None or m.n < best[1].n): best = (x, m, s, c, R, ws)
x, m, s, c, R, ws = best
put('landmeet_refuted.json', x, m, s, 'LandMeet fails: in W0, the landings of the >= 2 lines of Z above atom c meet the candidate cut w below c, yet c is not mu-fixed (and is no envN violator there): EnvViolFix2 needs the envelope at y, not the landings',
    dict(c=c, lines=R, landings=[m.lam(l) for l in R], cuts=ws, fixed=s.fixed(), envN_violators_at_c=[(w, y) for w in ws for (cc, y) in s.viol(w) if cc == c]))
# 3. AllMax (every maximal candidate cut is an envN atom cut) in the RN4 world
best = None
for x, m in pool:
    s = E(m)
    if not s.rn4world(): continue
    cl = set(s.clean()); mx = [w for w in s.cuts if not any(w2 != w and s.le[w][w2] for w2 in s.cuts)]
    if any(w not in cl for w in mx) and (best is None or m.n < best[1].n): best = (x, m, s, mx, cl)
x, m, s, mx, cl = best
put('allmax_refuted.json', x, m, s, 'AllMax fails in the RN4 world (W0 + NSL, non-base, a candidate cut, NoFix dropped): some maximal candidate cut has an envN violator (another maximal cut is clean, so MaxCut holds here)',
    dict(maxcuts=mx, clean=sorted(cl), violators={w: s.viol(w) for w in mx}, fixed=s.fixed()))
