# brief run 35 (samples only): anatomy of TOP-REPAIR failures.  A cut w is top-repairable iff for every atom c of Z below
# w and every high y <= w:  M_c (lines of Z below w above c) empty -> F(c,y) ^ w not <= c;  M_c nonempty ->
# meet_{m in M_c} F(m,y) ^ w not <= c.   For each failing (w, c, y): type (no line above / lines drop to c), whether c is
# mu-fixed in F, mu(c), whether y is on some restricted descent, and per model which cuts fail.
import sys, collections
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else '.')
from cutlib import C, load_pool
st = collections.Counter(); ex = []
def topfail(s, m, w):
    le, meet, F = s.le, s.meet, s.F; out = []
    for c in m.atoms:
        if not le[c][w]: continue
        Mc = [l for l in m.M2 if le[c][l] and le[l][w]]
        for y in s.hi:
            if not le[y][w]: continue
            if Mc:
                v = w
                for l in Mc: v = meet[v][meet[F[l][y]][w]]
            else: v = meet[F[c][y]][w]
            if le[v][c]: out.append((c, y, 'noline' if not Mc else f'lines{len(Mc)}'))
    return out
for idx, (x, m) in enumerate(load_pool()):
    s = C(m)
    if not s.cuts or (m.N or 0) < 2: continue
    fxF = set(q for q in m.atoms if m.fixed(q))
    fails = {w: topfail(s, m, w) for w in s.cuts}
    good = [w for w in s.cuts if not fails[w]]
    st['models N>=2 with cut'] += 1
    if not good: st['NO top-repairable cut'] += 1; ex.append((idx, x['src']))
    for w in s.cuts:
        for c, y, t in fails[w]:
            st['fail ' + t] += 1; st['fail c fixed ' + str(c in fxF)] += 1
            st['fail mu(c) fixed ' + str(m.mu(c) in fxF)] += 1
    # is the set of top-repairable cuts up-closed among cuts?
    up = all(w2 in good for w in good for w2 in s.cuts if s.le[w][w2])
    st['good cuts up-closed ' + str(up)] += 1
    maxc = [w for w in s.cuts if not any(s.le[w][w2] and w2 != w for w2 in s.cuts)]
    st['maximal cuts: all good ' + str(all(w in good for w in maxc))] += 1
    # coatoms
    co = [w for w in range(s.n) if w != s.top and all(s.le[w][z] is False or z == w for z in range(s.n) if z != s.top) ]
print(dict(sorted(st.items())))
print(ex[:10])
