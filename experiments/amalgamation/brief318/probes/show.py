"""Print the anatomy of stored models (definitions only, no SAT).
  python3 show.py FILE.json [IDX ...]
For each model: lattice by height, Z, phi, colours, landings, K, bad pairs with joins, D_p violators, PLS configs."""
import sys, json, itertools, os
A = '/home/user/mordor/experiments/amalgamation'
sys.path.insert(0, A); sys.path.insert(0, os.path.join(A, '..', 'separation'))
import tight_probe as tp
ss = tp.ss

def anat(sets, F, out=print):
    L = ss.Lat(sets); n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Z = [y for y in range(n) if phi[y] == bot]; Zs = set(Z)
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lidx(x): return next((j for j, z in enumerate(desc(x)) if h[z] <= 2), None)
    def lam(x):
        j = lidx(x); return None if j is None else desc(x)[j]
    atoms = [x for x in range(n) if h[x] == 1]; hi = [y for y in range(n) if h[y] > 2]
    cols = [c for c in atoms if c in Zs and any(phi[w] == c for w in range(n))]
    hcphi = {t for t in atoms if any(phi[X] == t for X in hi)}
    out(f'|L| {n} H {h[top]}  by height: ' + ' | '.join(f'{k}:' + ','.join(str(x) + ('z' if x in Zs else '') for x in range(n) if h[x] == k) for k in range(h[top] + 1)))
    out('  atoms under each height-2 elt: ' + ' '.join(f'{m}>{[a for a in atoms if le[a][m]]}' for m in range(n) if h[m] == 2))
    out(f'  colours {cols}  high-column phi-atoms {sorted(hcphi)}')
    for x in Z:
        out(f'  row {x} (h{h[x]}): desc {desc(x)[:lidx(x) + 1] if lidx(x) is not None else desc(x)}  lam {lam(x)}  i {lidx(x)}'
            + (f'  Dp-VIOL' if h[x] == 2 and lam(x) is not None and le[lam(x)][x] else ''))
    K = {c: [d for d in cols if le[d][lam(c)]] for c in cols}
    out(f'  K: {K}')
    bad = [(c, d) for c, d in itertools.combinations(cols, 2) if not set(K[c]) & set(K[d])]
    for c, d in bad:
        J = L.join[c][d]
        out(f'  bad ({c},{d}): join {J} h{h[J]} {"inZ" if J in Zs else "notZ"} lam(J) {lam(J)}  self? {le[c][lam(c)]},{le[d][lam(d)]}')
    pls = [c0 for c0 in cols if lam(c0) in Zs and h[lam(c0)] == 2 and le[c0][lam(c0)]
           and all(lam(t) is not None and le[c0][lam(t)] for t in atoms if t != c0 and le[t][lam(c0)] and t in hcphi)]
    out(f'  PLS-configured colours {pls}')
    for m in Z:
        if h[m] != 2: continue
        S = [q for q in atoms if le[q][m] and lam(q) == m]
        T = [t for t in hcphi if le[t][m]]
        if S:
            ssc = all(any(le[q][lam(t)] for q in S) for t in T if t not in S)
            out(f'  star m={m}: S={S} T={T} SSC={ssc} ' + ' '.join(f'lam({t})={lam(t)}' for t in T if t not in S))
    return L

if __name__ == '__main__':
    d = json.load(open(sys.argv[1])); d = d if isinstance(d, list) else [d]
    idx = [int(x) for x in sys.argv[2:]] or range(len(d))
    for i in idx:
        m = d[i]; F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
        print(f'=== model {i}'); anat(m['sets'], F)
