"""Census of D_p violators on stored models (SAMPLES ONLY, definitions only).
  python3 census.py FILE.json [FILE.json ...]
For every model: W+ membership (uc_probe.check), the D_p violators m (h 2, in Z, lambda(m) <= m) and, for each, its
classes: J (join of a bad pair), JK (K-edge bad pair), J2 (2-cycle), JA (both landings atoms), P (PLS landing of a colour),
S (star configuration: S(m) = atoms q <= m with lambda(q) = m nonempty, and every high-column phi-atom t <= m outside
S(m) has some q in S(m) below lambda(t)), S0 (S(m) nonempty)."""
import sys, json, itertools, os, collections
A = '/home/user/mordor/experiments/amalgamation'
sys.path.insert(0, A); sys.path.insert(0, os.path.join(A, '..', 'separation'))
import tight_probe as tp
import uc_probe as U
ss = tp.ss

def classify(sets, F):
    L = ss.Lat(sets); n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Z = [y for y in range(n) if phi[y] == bot]; Zs = set(Z)
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lam(x):
        d = desc(x); j = next((j for j, z in enumerate(d) if h[z] <= 2), None); return None if j is None else d[j]
    atoms = [x for x in range(n) if h[x] == 1]; hi = [y for y in range(n) if h[y] > 2]
    cols = [c for c in atoms if c in Zs and any(phi[w] == c for w in range(n))]
    hc = {t for t in atoms if any(phi[X] == t for X in hi)}
    K = {c: {d for d in cols if le[d][lam(c)]} for c in cols}
    bad = [(c, d) for c, d in itertools.combinations(cols, 2) if not K[c] & K[d]]
    viol = [m for m in Z if h[m] == 2 and lam(m) is not None and le[lam(m)][m]]
    out = []
    for m in viol:
        cl = set()
        for c, d in bad:
            if L.join[c][d] != m: continue
            cl.add('J')
            for x, y in ((c, d), (d, c)):
                if y in K[x]:
                    cl.add('JK')
                    lx = lam(x)
                    cl.add('JKa' if lx == y else ('JKj' if lx == m else ('JKz' if lx in Zs else 'JKx')))
            if lam(c) == d and lam(d) == c: cl.add('J2')
            if h[lam(c)] == 1 and h[lam(d)] == 1: cl.add('JA')
        S = [q for q in atoms if le[q][m] and lam(q) == m]
        if S:
            cl.add('S0')
            if all(any(le[q][lam(t)] for q in S) for t in hc if le[t][m] and t not in S): cl.add('S')
            if any(c0 in cols and all(le[c0][lam(t)] for t in hc if le[t][m] and t != c0) for c0 in S): cl.add('P')
        out.append((m, sorted(cl)))
    return out

if __name__ == '__main__':
    tot = collections.Counter()
    for f in sys.argv[1:]:
        d = json.load(open(f)); d = d if isinstance(d, list) else [d]
        for i, m in enumerate(d):
            F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
            col, info = U.check(ss.Lat(m['sets']), F)
            r = classify(m['sets'], F)
            key = ' / '.join('+'.join(c) or '-' for _, c in r)
            tot[(col['PH'], key)] += 1
            print(f'{os.path.basename(f)}#{i} |L|{len(m["sets"])} PH={col["PH"]} viol {r}')
    print('SUMMARY (PH, violator classes):')
    for k, v in sorted(tot.items(), key=lambda kv: -kv[1]): print(f'  {v:4d}  {k}')
