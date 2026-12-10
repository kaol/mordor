# brief run 35 (samples only): strength of three repair notions of a candidate cut w (atom c of Z below w, high y <= w):
#   AC : atom cut, F(c,y) ^ w not <= c                                           (ReduceAc's notion)
#   V1 : local top repair: M = lines of Z below w above c; meet_M F(m,y) ^ w not <= c (F(c,y) ^ w if M empty)
#   V2 : global top normal form F^T: M = ALL lines of Z above c (atom cut of F^T)
#   V3 : V1 with every line row and every line-free atom row replaced by its RESTRICTED descent envelope
#        renv(x,y) = min{ r_{j+1}(x) : y <= r_j(x) }  (r = restricted descent of x from w)
#   V4 : V2 with line rows and line-free atom rows replaced by their UNRESTRICTED descent envelopes (global normal form N(F))
# Per model (N >= 2, with a cut): some cut / every cut / some maximal cut satisfies each notion.
import sys, collections
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else '.')
from cutlib import C, load_pool
st = collections.Counter()
def ok(s, m, w, mode):
    le, meet, F, h = s.le, s.meet, s.F, s.h
    renv = {}
    def env(x, y):
        k = (x, y)
        if k not in renv:
            r = s.rdesc(x, w); best = w
            for j in range(len(r)):
                if le[y][r[j]]:
                    nx = meet[F[x][r[j]]][w]; best = meet[best][nx]
            renv[k] = best
        return renv[k]
    def genv(x, y):                       # unrestricted descent envelope min{u_{j+1}(x) : y <= u_j(x)}
        d = m.desc(x); best = s.top
        for j in range(len(d)):
            if le[y][d[j]]: best = meet[best][F[x][d[j]]]
        return best
    for c in m.atoms:
        if not le[c][w]: continue
        if mode in ('V2', 'V4'): Mc = [l for l in m.M2 if le[c][l]]
        else: Mc = [l for l in m.M2 if le[c][l] and le[l][w]]
        for y in s.hi:
            if not le[y][w]: continue
            if mode == 'AC' or not Mc:
                v = env(c, y) if mode == 'V3' else (meet[genv(c, y)][w] if mode == 'V4' else meet[F[c][y]][w])
            else:
                v = w
                for l in Mc: v = meet[v][env(l, y) if mode == 'V3' else (meet[genv(l, y)][w] if mode == 'V4' else meet[F[l][y]][w])]
            if le[v][c]: return False
    return True
bad = collections.defaultdict(list)
for idx, (x, m) in enumerate(load_pool()):
    s = C(m)
    if not s.cuts or (m.N or 0) < 2: continue
    st['models'] += 1
    maxc = [w for w in s.cuts if not any(s.le[w][w2] and w2 != w for w2 in s.cuts)]
    for mode in ('AC', 'V1', 'V2', 'V3', 'V4'):
        good = [w for w in s.cuts if ok(s, m, w, mode)]
        st[mode + ' some'] += bool(good); st[mode + ' every'] += len(good) == len(s.cuts)
        st[mode + ' some maximal'] += any(w in good for w in maxc)
        if not good: bad[mode].append(idx)
print(dict(sorted(st.items())))
print({k: v[:10] for k, v in bad.items()})
