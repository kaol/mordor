"""Briefer analysis (replay only, no search): anatomy of stored W models.  Every quantity from the definitions."""
import sys, json, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
import bank
def load(f):
    d = json.load(open(f)); return d if isinstance(d, list) else [d]
def info(mf, verbose=True):
    m = bank.M(mf['sets'], mf['F']); n, le, h, F = m.n, m.le, m.h, m.F; bot = m.bot
    phi = F[bot]; Z = m.Z
    atoms = [x for x in range(n) if h[x] == 1]
    cols = [c for c in atoms if c in Z and any(phi[w] == c for w in range(n))]
    PJ = [z for z in Z if h[z] == 2 and sum(le[c][z] for c in cols) >= 2]
    lam = {x: m.lam(x) for x in range(n) if h[x] <= 2}
    out = dict(n=n, H=m.L.height, cols=cols, PJ=PJ)
    if verbose:
        print(f'n={n} H={m.L.height} Z={Z} cols={cols} PJ={PJ} nonPJ M2={[z for z in m.M2 if z not in PJ]} Z-atoms-noncol={[q for q in m.atoms if q not in cols]}')
        for x in sorted(Z, key=lambda x: h[x]):
            p = lam[x]; tag = 'col' if x in cols else ('PJ' if x in PJ else ('atom' if h[x]==1 else ('M2' if h[x]==2 else 'bot')))
            if p is None: print(f'   row {x} [{tag}] no landing'); continue
            K = [c for c in cols if le[c][p]]
            print(f'   row {x} [{tag}] lam={p} h={h[p]} inZ={p in Z} phi(lam)={phi[p]} lidx={m.lidx(x)} cols<=lam={K} desc={m.desc(x)[:m.lidx(x)+1]}'
                  + ('  SELF' if p == x else '') + ('  lam<=x' if le[p][x] else ''))
        # phi values at high elements: C'(z)
        hi = [y for y in range(n) if h[y] > 2]
        print('   phi on high:', {y: phi[y] for y in hi})
        # Tb / Ta violations at Z rows
        for x in Z:
            tb = [y for y in hi if le[F[x][y]][x]]; ta = [y for y in hi if le[y][F[x][y]]]
            if tb or ta: print(f'   row {x}: Tb-viol cols {tb} Ta-viol cols {ta}')
    return m, out
if __name__ == '__main__':
    for f in sys.argv[1:]:
        for k, mf in enumerate(load(f)):
            print('=====', f, k); info(mf)
