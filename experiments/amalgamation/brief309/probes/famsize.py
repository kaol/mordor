"""Briefer replay (samples only): how many pair-joins each family selects (PJ below J; PJ corners of bad pairs)."""
import sys, collections, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
sys.path.insert(0, sys.path[0])
from anat2 import load, analyse
st = collections.Counter()
for f in sys.argv[1:]:
    for k, mf in enumerate(load(f)):
        m, cols, PJ, lam, mu, viol, ends = analyse(mf); v = viol[0]; le = m.le; mt = m.L.meet; jn = m.L.join
        J = m.bot
        for c in cols: J = jn[J][lam[c]]
        K = {c: frozenset(d for d in cols if le[d][lam[c]]) for c in cols}
        bad = [(a, b) for a, b in itertools.combinations(cols, 2) if not (K[a] & K[b])]
        cor = set()
        for a, b in bad:
            da = m.desc(a)[:m.lidx(a) + 1]; db = m.desc(b)[:m.lidx(b) + 1]
            cor |= {mt[x][y] for x in da for y in db}
        st['PJ total'] += len(PJ); st['PJ<=J'] += sum(le[x][J] for x in PJ); st['PJ corners'] += sum(x in cor for x in PJ)
        st['models'] += 1; st['models all PJ<=J'] += all(le[x][J] for x in PJ); st['models (hint fails) all PJ corners'] += bool(bad) and all(x in cor for x in PJ)
        st['models hint fails'] += bool(bad)
print(dict(st))
