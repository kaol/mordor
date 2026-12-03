"""Samples only: anatomy of the unique defect row m* of stored one-defect models (W0^(1) + NoFix)."""
import sys, json, glob, os, collections, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pin_check import profile, kdef, ss
A = '/home/user/mordor/experiments/amalgamation/'
files = sorted(set(sum((glob.glob(A + d + '/*.json') for d in sys.argv[1:]), [])))
seen = set(); cnt = collections.Counter(); ex = collections.defaultdict(list)
for fn in files:
    try: Ms = json.load(open(fn))
    except Exception: continue
    Ms = Ms if isinstance(Ms, list) else [Ms]
    for i, mm in enumerate(Ms):
        if not isinstance(mm, dict) or 'sets' not in mm or 'F' not in mm: continue
        F = json.loads(mm['F']) if isinstance(mm['F'], str) else mm['F']
        key = (tuple(mm['sets']), json.dumps(F))
        if key in seen: continue
        seen.add(key)
        L = ss.Lat(mm['sets']); p = profile(mm['sets'], F, L)
        if kdef(p) != 1 or p['hint'] is None: continue
        n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top; phi = F[bot]
        m = p['TbDef'][0]
        def desc(x):
            z = top; s = []
            while z not in s: s.append(z); z = F[x][z]
            return s
        hi = [y for y in range(n) if h[y] > 2]
        atoms_m = [a for a in range(n) if h[a] == 1 and le[a][m]]
        Cp = sorted({phi[X] for X in hi if h[phi[X]] == 1 and le[phi[X]][m]})     # C'(m): high-column phi-atoms below m
        ondesc = [a for a in atoms_m if m in desc(a)]
        kself = bool(ondesc) and all(t in ondesc for t in Cp)
        lam = p['lamZ']; cols = p['cols']
        selfland = [c for c in cols if lam.get(c) == m]
        selfpair = any(le[c][m] for c in selfland)
        twoself = sum(1 for c in selfland if le[c][m]) >= 2
        pj = m in p['PJ']
        cl = p['closedHint']; hint = p['hint']
        cnt[('hint', hint, 'closedHint', cl, 'kself', kself, 'selfColLanding', selfpair)] += 1
        cnt[('ALL', 'kself', kself)] += 1; cnt[('ALL', 'selfColLanding', selfpair)] += 1; cnt[('ALL','twoSelf',twoself)] += 1
        cnt[('ALL', 'lam(m*)=m*', lam[m] == m)] += 1; cnt[('ALL', 'm* PJ', pj)] += 1
        cnt[('ALL', '|Cprime(m*)|', len(Cp))] += 1; cnt[('ALL', 'ondesc nonempty', bool(ondesc))] += 1
        cnt[('ALL','Cprime subset ondesc', all(t in ondesc for t in Cp))] += 1
        if not kself: ex['notkself'].append((os.path.relpath(fn, A), i, p['n'], p['H'], m, Cp, ondesc, hint, cl))
for k_, v in sorted(cnt.items(), key=str): print(k_, v)
for k_, v in ex.items():
    print(k_, len(v)); [print('  ', r) for r in sorted(v, key=lambda r: r[2])[:12]]
