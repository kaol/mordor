"""Replay from the definitions (copied from brief_probe.replay): rep.replay(L, F, column) -> (ok, info).
Also: percorner(L, F) -> True iff the per-pair CornerDp statement FAILS on the model (some hint-failing pair whose
staircase has no D_p-violating pair-join corner)."""
import sys, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from rstages import a_of
def replay(L, F, col):
    """Independent check from the definitions.  Returns (ok, info)."""
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    hi = [y for y in range(n) if h[y] > 2]; atoms = [x for x in range(n) if h[x] == 1]
    for x in range(n):                                    # monotone in both arguments
        for y in range(n):
            for x2 in range(n):
                if le[x][x2] and not le[F[x][y]][F[x2][y]]: return False, 'mono x'
            for y2 in range(n):
                if le[y][y2] and not le[F[x][y]][F[x][y2]]: return False, 'mono y'
    phi = F[bot]; Zs = [y for y in range(n) if phi[y] == bot]
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lidx(x): return next((i for i, z in enumerate(desc(x)) if h[z] <= 2), None)
    def lamf(x):
        i = lidx(x); return None if i is None else desc(x)[i]
    cols = [c for c in atoms if c in Zs and any(phi[w] == c for w in range(n))]
    PJ = [z for z in Zs if h[z] == 2 and sum(le[c][z] for c in cols) >= 2]
    ok = a_of(L, F, bot) == bot and all(h[z] <= 2 for z in Zs) and any(h[z] == 2 for z in Zs) and len(PJ) > 0 and h[top] >= 3
    ok = ok and not any(all(le[c][z] for c in cols) for z in Zs)
    ok = ok and all(lamf(c) is not None and all(not le[F[c][y]][c] for y in hi) and any(le[d][lamf(c)] and d != c for d in cols) for c in cols)
    ok = ok and all(lamf(m) is not None for m in PJ)
    ok = ok and not any(h[q] == 1 and lamf(q) is not None and lamf(q) not in Zs and phi[lamf(q)] == q for q in Zs)
    if not ok: return False, 'W'
    dpv = lambda m: lamf(m) is not None and le[lamf(m)][m]
    K = {c: {d for d in cols if le[d][lamf(c)]} for c in cols}
    bad = [(a, b) for a, b in itertools.combinations(cols, 2) if not (K[a] & K[b])]
    J = bot
    for c in cols: J = L.join[J][lamf(c)]
    def corners(a, b):
        da = desc(a)[:lidx(a) + 1]; db = desc(b)[:lidx(b) + 1]
        return {L.meet[x][y] for x in da for y in db}
    colLandZ2 = {lamf(c) for c in cols if lamf(c) in Zs and h[lamf(c)] == 2}
    atomLand = {lamf(c) for c in cols if h[lamf(c)] == 1}
    nonPJZ = [x for x in Zs if x not in PJ]
    checks = {
        'V0': lambda: bool(bad),
        'PS': lambda: not any(dpv(m) for m in PJ),
        'JD': lambda: not any(dpv(m) for m in PJ if le[m][J]),
        'JDh': lambda: bool(bad) and not any(dpv(m) for m in PJ if le[m][J]),
        'UC': lambda: bool(bad) and not any(dpv(m) for (a, b) in bad for m in corners(a, b) if m in PJ),
        'M1': lambda: bool(bad) and not any(dpv(m) for m in colLandZ2),
        'M2': lambda: not any(dpv(m) for m in colLandZ2) and not any(dpv(m) for m in PJ if any(le[t][m] for t in atomLand)),
        'PV': lambda: all(lamf(x) is not None for x in Zs) and all(not le[F[x][y]][x] for x in nonPJZ if x != bot for y in hi)
                      and all(any(le[d][lamf(x)] and not le[d][x] for d in cols) for x in nonPJZ),
    }
    checks['PH'] = lambda: checks['PV']() and bool(bad)
    checks['PL'] = lambda: checks['PV']() and checks['M1']()
    checks['PUp'] = lambda: checks['PV']() and bool(bad) and not any(dpv(m) for m in PJ if any(le[t][m] for t in atomLand))
    checks['PU'] = lambda: checks['PV']() and checks['M2']()
    checks['PJ'] = lambda: checks['PV']() and checks['JD']()
    checks['PC'] = lambda: checks['PV']() and checks['UC']()
    def breaks():
        B_ = set()
        for a, b in bad:
            for x, y in ((a, b), (b, a)):
                for z in corners(x, y):
                    if z in Zs:
                        cz = [c for c in cols if le[c][z]]
                        if any(le[w][lamf(y)] for w in cz) and any(not le[w][lamf(y)] for w in cz): B_.add(z)
        return B_
    def blok():
        for A in breaks():
            p = lamf(A)
            if p is not None and p in Zs and h[p] == 2 and dpv(p): return False
        return True
    checks['BL'] = lambda: bool(bad) and blok()
    checks['BA'] = lambda: bool(bad) and not any(dpv(A) for A in breaks())
    checks['PBL'] = lambda: checks['PV']() and checks['BL']()
    if not checks[col](): return False, 'column ' + col
    V = [m for m in Zs if h[m] == 2 and dpv(m)]
    tags = []
    for m in V:
        t = []
        if m in PJ: t.append('PJ')
        if lamf(m) == m: t.append('self')
        if le[m][J]: t.append('<=J')
        if m in colLandZ2: t.append('colLand')
        if any(m in corners(a, b) for a, b in bad): t.append('corner')
        tags.append((m, tuple(t)))
    info = dict(cols=cols, PJ=PJ, lam={c: lamf(c) for c in cols}, bad=bad, J=J, hJ=h[J], viol=tags,
                nonlandZ=[x for x in Zs if lamf(x) is None])
    return True, info

def percorner_fails(L, F):
    ok, info = replay(L, F, 'V0')
    if not ok: return False, info
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lidx(x): return next((i for i, z in enumerate(desc(x)) if h[z] <= 2), None)
    viol = {m for m, t in info['viol']}
    for a, b in info['bad']:
        da = desc(a)[:lidx(a) + 1]; db = desc(b)[:lidx(b) + 1]
        cor = {L.meet[x][y] for x in da for y in db}
        if not (cor & viol & set(info['PJ'])): return True, (a, b, info)
    return False, info
