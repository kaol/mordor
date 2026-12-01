"""§309: independent replay of brief run 25's refuting models (definitions only, via uc_probe.check plus the
BreakLand and per-pair CornerDp statements written here from brief309/brief.md)."""
import json, sys, itertools
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import uc_probe as U
def extra(L, F):
    n, le, h = L.n, L.le, L.rank; phi = F[0]; Z = [y for y in range(n) if phi[y] == 0]
    def desc(x):
        z = L.top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def li(x): return next((j for j, z in enumerate(desc(x)) if h[z] <= 2), None)
    def lam(x): j = li(x); return None if j is None else desc(x)[j]
    cols = [c for c in range(n) if h[c] == 1 and c in Z and any(phi[w] == c for w in range(n))]
    K = {c: {d for d in cols if le[d][lam(c)]} for c in cols}
    bad = [(c, d) for c, d in itertools.combinations(cols, 2) if not (K[c] & K[d])]
    PJ = [x for x in Z if h[x] == 2 and sum(le[c][x] for c in cols) >= 2]
    dp = lambda m: lam(m) is not None and not le[lam(m)][m]
    def corners(c, d): return {L.meet[a][b] for a in desc(c)[:li(c) + 1] for b in desc(d)[:li(d) + 1]}
    perpair = any(all(dp(m) for m in PJ if m in corners(c, d)) for c, d in bad)
    brk = set()
    for c, d in bad:
        for z in corners(c, d):
            if z in Z:
                for y in (c, d):
                    if any(w != w2 and le[w][z] and le[w2][z] and le[w][lam(y)] and not le[w2][lam(y)] for w in cols for w2 in cols): brk.add(z)
    BL = all(not (lam(A) is not None and lam(A) in Z and h[lam(A)] == 2) or dp(lam(A)) for A in brk)
    return dict(perpair=perpair, BL=BL, breaks=sorted(brk))
for fn, want in [(a.split(':')[0], a.split(':')[1]) for a in sys.argv[1:]]:
    for m in (lambda d: d if isinstance(d, list) else [d])(json.load(open(fn))):
        F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']; L = U.ss.Lat(m['sets'])
        colv, info = U.check(L, F); st = info['st']; ex = extra(L, F)
        val = dict(V0=colv['V0'], JD=colv['JD'], PH=colv['PH'], M2=colv['M2'],
                   BL=colv['V0'] and ex['BL'], perpair=colv['V0'] and ex['perpair'],
                   DpLWp=colv['PH'] and st['DpL'], DpUpWp=colv['PH'] and st['DpUp'],
                   PSLocWp=st['Wp'] and st['DpL'] and st['DpUp'])[want]
        print(f"{fn.split('/')[-1]:32s} |L| {L.n:3d} H {L.height}  {want} holds-as-counterexample: {val}  breaks {ex['breaks']} viol {info['viol']}")
