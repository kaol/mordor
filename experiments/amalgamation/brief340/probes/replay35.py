# brief run 35: definitional replay of SAT dumps (no SAT; bank.M + cutlib).  For each model print room coordinates
# (|L|, H, width, N, branch), whether bank.M.w0 (W0 + n1) holds, the candidate cuts, and for every cut notion
# AC / V1 / V2 / V3 / V4 (see explore7.py) and V5 (= V2 with LINE rows of Z replaced by descent envelopes: T o nrm)
# which cuts satisfy it; mu-fixed atoms of F.  V2 = atom cut of F^T (column RTC), V4 = of envN (RN4), V5 = of N5 (RN5).
#   python3 replay35.py PROBES_DIR dump.json [dump.json ...]
import sys, json
sys.path.insert(0, sys.argv[1])
from cutlib import C, M
from bank import width
def ok(s, m, w, mode):
    le, meet, F = s.le, s.meet, s.F
    renv = {}
    def env(x, y):
        if (x, y) not in renv:
            r = s.rdesc(x, w); best = w
            for j in range(len(r)):
                if le[y][r[j]]: best = meet[best][meet[F[x][r[j]]][w]]
            renv[x, y] = best
        return renv[x, y]
    def genv(x, y):
        d = m.desc(x); best = s.top
        for j in range(len(d)):
            if le[y][d[j]]: best = meet[best][F[x][d[j]]]
        return best
    def rowv(x, y):
        if mode == 'V3': return env(x, y)
        if mode == 'V4' or (mode == 'V5' and x in m.M2): return meet[genv(x, y)][w]
        return meet[F[x][y]][w]
    bad = []
    for c in m.atoms:
        if not le[c][w]: continue
        Mc = [l for l in m.M2 if le[c][l] and (mode in ('V2', 'V4', 'V5') or le[l][w])]
        for y in s.hi:
            if not le[y][w]: continue
            if mode == 'AC' or not Mc: v = rowv(c, y)
            else:
                v = w
                for l in Mc: v = meet[v][rowv(l, y)]
            if le[v][c]: bad.append((c, y))
    return bad
for fn in sys.argv[2:]:
    for k, x in enumerate(json.load(open(fn))):
        m = M(x['sets'], x['F']); s = C(m)
        print(f"== {fn} #{k} lattice {x.get('lattice')} |L| {m.n} H {m.h[m.top]} width {width(m.L)} N {m.N} branch {m.branch} w0 {m.w0}"
              f" |Z| {len(m.Z)} atoms(Z) {m.atoms} lines(Z) {m.M2} phi(top) {s.phT} fixed {[q for q in m.atoms if m.fixed(q)]}")
        print(f"   cuts {s.cuts}")
        for mode in ('AC', 'V1', 'V2', 'V3', 'V4', 'V5'):
            res = {w: ok(s, m, w, mode) for w in s.cuts}
            print(f"   {mode}: good {[w for w in s.cuts if not res[w]]}  first violators {[(w, res[w][:3]) for w in s.cuts if res[w]][:4]}")
