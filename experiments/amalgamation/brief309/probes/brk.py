"""Briefer replay (samples only): break corners of hint-failing staircases (colourStair's hnb fails there) vs the
unique D_p violator.  Break of (x, y): a corner D = desc_j(x) meet desc_k(y) (j <= i(x), k <= i(y)) in Z carrying
colours w <= lambda(y) and w' not <= lambda(y).  Both orientations of each bad pair."""
import sys, collections, itertools, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
sys.path.insert(0, sys.path[0])
from anat2 import load, analyse
st = collections.Counter()
for f in sys.argv[1:]:
    for k, mf in enumerate(load(f)):
        m, cols, PJ, lam, mu, viol, ends = analyse(mf); v = viol[0]; le = m.le; mt = m.L.meet
        K = {c: {d for d in cols if le[d][lam[c]]} for c in cols}
        bad = [(a, b) for a, b in itertools.permutations(cols, 2) if not (K[a] & K[b])]
        if not bad: continue
        st['models'] += 1
        brks = set(); brk_of = {}
        for x, y in bad:
            dx = m.desc(x)[:m.lidx(x) + 1]; dy = m.desc(y)[:m.lidx(y) + 1]
            B_ = set()
            for a in dx:
                for b in dy:
                    z = mt[a][b]
                    if z in m.Z:
                        cz = [c for c in cols if le[c][z]]
                        if any(le[w][lam[y]] for w in cz) and any(not le[w][lam[y]] for w in cz): B_.add(z)
            brk_of[(x, y)] = B_; brks |= B_
        st[('every oriented bad pair has a break', all(brk_of.values()))] += 1
        st[('v is a break corner of some bad pair', v in brks)] += 1
        st[('v = lam(break) for some break', any(lam.get(z) == v for z in brks))] += 1
        st[('v is a break or lam of a break', v in brks or any(lam.get(z) == v for z in brks))] += 1
for kk in sorted(st, key=str): print(kk, st[kk])
# second pass: where do breaks land
st2 = collections.Counter()
for f in sys.argv[1:]:
    for k, mf in enumerate(load(f)):
        m, cols, PJ, lam, mu, viol, ends = analyse(mf); v = viol[0]; le = m.le; mt = m.L.meet; h = m.h
        K = {c: {d for d in cols if le[d][lam[c]]} for c in cols}
        bad = [(a, b) for a, b in itertools.permutations(cols, 2) if not (K[a] & K[b])]
        if not bad: continue
        brks = set()
        for x, y in bad:
            dx = m.desc(x)[:m.lidx(x) + 1]; dy = m.desc(y)[:m.lidx(y) + 1]
            for a in dx:
                for b in dy:
                    z = mt[a][b]
                    if z in m.Z:
                        cz = [c for c in cols if le[c][z]]
                        if any(le[w][lam[y]] for w in cz) and any(not le[w][lam[y]] for w in cz): brks.add(z)
        for A in brks:
            p = lam[A]
            st2[('break landing kind', 'v' if p == v else ('PJ' if p in PJ else ('M2' if p in m.Z and h[p] == 2 else ('atom' if h[p] == 1 else 'exit'))))] += 1
        st2[('every break lands at v', all(lam[A] == v for A in brks))] += 1
        st2[('#breaks', len(brks))] += 1
for kk in sorted(st2, key=str): print(kk, st2[kk])
