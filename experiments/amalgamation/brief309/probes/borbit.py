"""Briefer replay (samples only): is the unique D_p violator on the mu-orbit of some break corner?  Also: is it a
staircase corner of the hint-failing pair formed with ... (reported per model)."""
import sys, collections, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
sys.path.insert(0, sys.path[0])
from anat2 import load, analyse
st = collections.Counter()
for f in sys.argv[1:]:
    for k, mf in enumerate(load(f)):
        m, cols, PJ, lam, mu, viol, ends = analyse(mf)
        if len(viol) != 1: st['viol!=1'] += 1; continue
        v = viol[0]; le = m.le; mt = m.L.meet
        K = {c: {d for d in cols if le[d][lam[c]]} for c in cols}
        bad = [(a, b) for a, b in itertools.permutations(cols, 2) if not (K[a] & K[b])]
        if not bad: continue
        st['models'] += 1
        brks = set()
        for x, y in bad:
            dx = m.desc(x)[:m.lidx(x) + 1]; dy = m.desc(y)[:m.lidx(y) + 1]
            for a in dx:
                for b in dy:
                    z = mt[a][b]
                    if z in m.Z:
                        cz = [c for c in cols if le[c][z]]
                        if any(le[w][lam[y]] for w in cz) and any(not le[w][lam[y]] for w in cz): brks.add(z)
        def orb(x):
            s = []
            while x is not None and x not in s: s.append(x); x = mu.get(x)
            return s
        st[('v on mu-orbit of some break', any(v in orb(A) for A in brks))] += 1
        st[('v on mu-orbit of every break', all(v in orb(A) for A in brks))] += 1
for kk in sorted(st, key=str): print(kk, st[kk])
