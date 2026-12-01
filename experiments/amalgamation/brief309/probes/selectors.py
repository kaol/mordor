"""Briefer replay (samples only): which global selections of pair-joins contain the unique D_p violator of each stored
W-family model.  A model whose violator is NOT selected is a model of 'W + D_p at the selection' (refutes the candidate),
provided the model satisfies W itself (it does: replayed by its tester).  Output per selector: refuting models."""
import sys, json, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
sys.path.insert(0, sys.path[0])
from anat2 import load, analyse
SEL = {}
def sel(f): SEL[f.__name__] = f; return f
@sel
def maxidx(m, cols, PJ, lam):
    L = [m.lidx(x) for x in PJ]; return {x for x in PJ if m.lidx(x) == max(L)}
@sel
def minidx(m, cols, PJ, lam):
    L = [m.lidx(x) for x in PJ]; return {x for x in PJ if m.lidx(x) == min(L)}
@sel
def maxbasin(m, cols, PJ, lam):
    b = {x: sum(1 for y in m.Z if lam[y] == x) for x in PJ}; return {x for x in PJ if b[x] == max(b.values())}
@sel
def maxcols(m, cols, PJ, lam):
    b = {x: sum(m.le[c][x] for c in cols) for x in PJ}; return {x for x in PJ if b[x] == max(b.values())}
@sel
def landing_of_other(m, cols, PJ, lam):
    return {x for x in PJ if any(lam[y] == x for y in m.Z if y != x)}
@sel
def landing_of_lower_row(m, cols, PJ, lam):   # landing of a row y < x
    return {x for x in PJ if any(lam[y] == x and m.le[y][x] and y != x for y in m.Z)}
@sel
def not_below_other_land(m, cols, PJ, lam):   # pair-joins m that are no other PJ row's landing's ... (maximal in landing order)
    return {x for x in PJ if lam[x] is not None and m.h[lam[x]] == 2}
@sel
def lam_in_PJ_or_self(m, cols, PJ, lam):
    return {x for x in PJ if lam[x] in PJ}
@sel
def max_desc_sum(m, cols, PJ, lam):   # largest total height along the descent to landing
    s = {x: sum(m.h[v] for v in m.desc(x)[:m.lidx(x) + 1]) for x in PJ}; return {x for x in PJ if s[x] == max(s.values())}
@sel
def min_desc_sum(m, cols, PJ, lam):
    s = {x: sum(m.h[v] for v in m.desc(x)[:m.lidx(x) + 1]) for x in PJ}; return {x for x in PJ if s[x] == min(s.values())}
@sel
def lowest_prelanding(m, cols, PJ, lam):  # PJ whose last high element (just before landing) has least height
    s = {x: m.h[m.desc(x)[m.lidx(x) - 1]] for x in PJ}; return {x for x in PJ if s[x] == min(s.values())}
if __name__ == '__main__':
    miss = collections.Counter(); tot = 0; ex = collections.defaultdict(list)
    for f in sys.argv[1:]:
        for k, mf in enumerate(load(f)):
            m, cols, PJ, lam, mu, viol, ends = analyse(mf); tot += 1; v = viol[0]
            for name, fn in SEL.items():
                if v not in fn(m, cols, PJ, lam): miss[name] += 1; ex[name].append((f.split('/')[-1], k, m.L.height))
    print(f'replay over {tot} stored W-family models (samples only); refuting models per selector (violator not selected):')
    for name in SEL: print(f'  {name:24s} {miss[name]:4d}   H8 refuters: {sum(1 for e in ex[name] if e[2] >= 8)}')
