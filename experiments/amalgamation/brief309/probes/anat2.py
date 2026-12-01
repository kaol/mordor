"""Briefer replay analysis (stored W-family models; samples only, suggests candidates).  For each model:
the mu functional graph on landing rows of Z, its cycles and fixed points; the D_p violator(s); basins."""
import sys, json, itertools, glob, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
import bank
def load(f):
    d = json.load(open(f)); return d if isinstance(d, list) else [d]
def analyse(mf):
    m = bank.M(mf['sets'], mf['F']); n, le, h, F, bot = m.n, m.le, m.h, m.F, m.bot; phi = F[bot]; Z = m.Z
    atoms = [x for x in range(n) if h[x] == 1]
    cols = [c for c in atoms if c in Z and any(phi[w] == c for w in range(n))]
    PJ = [z for z in Z if h[z] == 2 and sum(le[c][z] for c in cols) >= 2]
    lam = {x: m.lam(x) for x in Z}; mu = {x: m.mu(x) for x in Z}
    viol = [x for x in Z if h[x] == 2 and lam[x] is not None and le[lam[x]][x]]
    # mu orbits
    ends = {}
    for x in Z:
        seen = []; y = x
        while y is not None and y not in seen: seen.append(y); y = mu.get(y)
        ends[x] = ('none', None) if y is None else (('fix', y) if mu.get(y) == y else ('cyc', tuple(sorted(seen[seen.index(y):]))))
    return m, cols, PJ, lam, mu, viol, ends
if __name__ == '__main__':
    files = sys.argv[1:]
    stat = collections.Counter()
    for f in files:
        for k, mf in enumerate(load(f)):
            m, cols, PJ, lam, mu, viol, ends = analyse(mf)
            fixes = sorted({e[1] for e in ends.values() if e[0] == 'fix'}); cycs = sorted({e[1] for e in ends.values() if e[0] == 'cyc'})
            nonland = [x for x in m.Z if lam[x] is None]
            colend = collections.Counter(ends[c][0] for c in cols)
            print(f'{f.split("/")[-1]}#{k} n={m.n} H={m.L.height} cols={cols} PJ={PJ} viol={viol} mu-fix={fixes} mu-cycles={cycs} nonlanding Z rows={nonland} colour-orbit-ends={dict(colend)} bot-end={ends[m.bot]}')
            stat['models'] += 1; stat['viol=%d' % len(viol)] += 1; stat['fix=%d cyc=%d' % (len(fixes), len(cycs))] += 1
            stat['all colour orbits reach viol'] += all(ends[c] == ('fix', viol[0]) for c in cols) if len(viol) == 1 else 0
    print(stat)
