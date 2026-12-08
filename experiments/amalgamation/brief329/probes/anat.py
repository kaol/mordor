# Briefer's anatomy printer (samples only): for stored models with a 2-cycle of atom landings, print the whole staircase.
import sys, json, itertools
sys.path.insert(0, '/home/user/mordor/experiments/separation')
from separator_stages import Lat

def load(path):
    d = json.load(open(path))
    return d if isinstance(d, list) else [d]

def analyse(m, verbose=True):
    L = Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; bot, top = L.bot, L.top
    phi = F[bot]; Zs = {y for y in range(n) if phi[y] == bot}
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lidx(x): return next((j for j, z in enumerate(desc(x)) if h[z] <= 2), None)
    def lam(x):
        j = lidx(x); return None if j is None else desc(x)[j]
    atoms = [x for x in range(n) if h[x] == 1]; hi = [y for y in range(n) if h[y] > 2]
    cols = [c for c in atoms if c in Zs and any(phi[w] == c for w in range(n))]
    PJ = [z for z in Zs if h[z] == 2 and sum(le[c][z] for c in cols) >= 2]
    fixed = [q for q in Zs if h[q] == 1 and lam(q) is not None and lam(q) not in Zs and phi[lam(q)] == q]
    out = dict(n=n, H=h[top], cols=cols, lam={c: lam(c) for c in cols}, fixed=fixed, cyc=[])
    for c, d in itertools.combinations(cols, 2):
        if lam(c) != d or lam(d) != c: continue
        u = desc(c)[:lidx(c) + 1]; v = desc(d)[:lidx(d) + 1]
        rec = dict(c=c, d=d, i=len(u) - 1, i2=len(v) - 1)
        if verbose:
            print(f'  2-cycle c={c} d={d} i(c)={len(u)-1} i(d)={len(v)-1}  |L|={n} H={h[top]} cols={cols} fixed={fixed}')
            print('   lam:', {x: lam(x) for x in cols}, ' K:', {x: [e for e in cols if le[e][lam(x)]] for x in cols})
            print('   desc c:', [(z, h[z], phi[z]) for z in u]); print('   desc d:', [(z, h[z], phi[z]) for z in v])
            print('   grid h(u_j ^ v_k) (rows j):')
            for j in range(len(u)):
                print('    ', ' '.join(f'{L.meet[u[j]][v[k]]:>2}:{h[L.meet[u[j]][v[k]]]}' for k in range(len(v))))
        fr = []
        for j in range(len(u)):
            for k in range(len(v)):
                z = L.meet[u[j]][v[k]]
                if h[z] <= 2 and (j == 0 or h[L.meet[u[j-1]][v[k]]] > 2) and (k == 0 or h[L.meet[u[j]][v[k-1]]] > 2):
                    fr.append((j, k, z))
        rec['fr'] = fr
        if verbose:
            for j, k, z in fr:
                lz = lam(z)
                below = [s for s in cols if le[s][z]]
                print(f'   corner ({j},{k}) z={z} h={h[z]} inZ={z in Zs} PJ={z in PJ} colours<= {below} lam(z)={lz} '
                      f'h={h[lz] if lz is not None else None} inZ={lz in Zs if lz is not None else None} phi(lam)={phi[lz] if lz is not None else None}'
                      f' lam(s) for s: {[(s, lam(s)) for s in below]}')
        out['cyc'].append(rec)
    return out

if __name__ == '__main__':
    for p in sys.argv[1:]:
        for k, m in enumerate(load(p)):
            print(p, k); analyse(m)
