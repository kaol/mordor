"""Briefer replay (samples only): hint-failing pairs, their staircase PJ corners, breaks, and the hint-failing pair graph."""
import sys, collections, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
sys.path.insert(0, sys.path[0])
from anat2 import load, analyse
st = collections.Counter(); shown = 0
for f in sys.argv[1:]:
    for k, mf in enumerate(load(f)):
        m, cols, PJ, lam, mu, viol, ends = analyse(mf); v = viol[0]; le, h = m.le, m.h; mt = m.L.meet; jn = m.L.join
        K = {c: frozenset(d for d in cols if le[d][lam[c]]) for c in cols}
        bad = [(a, b) for a, b in itertools.permutations(cols, 2) if not (K[a] & K[b])]
        if not bad: continue
        st['models'] += 1
        # graph of hint failure among colours: is it bipartite-like? components
        st[('#bad unordered pairs', len(bad) // 2, '#cols', len(cols))] += 1
        # is there a colour that is in bad pairs with all others?
        idx = {c: m.lidx(c) for c in cols}
        mn = min(idx[a] + idx[b] for a, b in bad)
        mins = [(a, b) for a, b in bad if idx[a] + idx[b] == mn]
        def corners(a, b):
            da = m.desc(a)[:m.lidx(a) + 1]; db = m.desc(b)[:m.lidx(b) + 1]
            return {mt[x][y] for x in da for y in db}
        st[('v corner of some min-index bad pair', any(v in corners(a, b) for a, b in mins))] += 1
        st[('v corner of every min-index bad pair', all(v in corners(a, b) for a, b in mins))] += 1
        # PJ corners per bad pair
        st[('every bad pair has a PJ corner', all(any(z in PJ for z in corners(a, b)) for a, b in bad))] += 1
        st[('v corner of every bad pair having v-colour...', all(v in corners(a, b) for a, b in bad if le[a][v] or le[b][v]))] += 1
        # K-sets: the landing-colour family; how many distinct
        st[('#distinct K', len(set(K.values())))] += 1
        if shown < 8:
            shown += 1
            print(f'{f.split("/")[-1]}#{k} H={m.L.height} v={v} C(v)={[c for c in cols if le[c][v]]} K={ {c: sorted(K[c]) for c in cols} } lam={ {c: lam[c] for c in cols} } idx={idx} bad={[p for p in bad if p[0] < p[1]]} PJ={PJ}')
for kk in sorted(st, key=str): print(kk, st[kk])
