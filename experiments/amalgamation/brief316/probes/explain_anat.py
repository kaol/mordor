"""Samples only (bank replay + this brief's dumps): is the single defect m* of a one-defect model EXPLAINED by a
Lean-refuted configuration?
  PLS   : some colour c0 <= lambda(c0) = m* (m* in Z) with c0 <= lambda(tau) for every high-column phi-atom tau <= m*,
          tau != c0 (the hypothesis of pls_W0 / hPLS, which pls_W0 refutes using D_p at m* only among height-2 rows)
  KSELF : some atom q0 <= m* with m* on its descent and every high-column phi-atom below m* having m* on its descent
          (the hypothesis of kSelf_absurd)
  residual: neither; reported with the defect's shape (2-cycle join? join of a bad pair? interior frontier corner?)"""
import sys, json, glob, os, collections, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pin_check import profile, kdef, frontier, ss
A = '/home/user/mordor/experiments/amalgamation/'
args = sys.argv[1:]
files = sorted(set(sum((glob.glob(A + d + '/*.json') for d in args if not d.endswith('.json')), []))) + [a for a in args if a.endswith('.json')]
seen = set(); cnt = collections.Counter(); res = []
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
        n, le, h, top = L.n, L.le, L.rank, L.top; phi = F[0]; m = p['TbDef'][0]; lam = p['lam']; lamZ = p['lamZ']
        def desc(x):
            z = top; s = []
            while z not in s: s.append(z); z = F[x][z]
            return s
        def lamx(x):
            d = desc(x); return next((z for z in d if h[z] <= 2), None)
        hi = [y for y in range(n) if h[y] > 2]
        Cp = sorted({phi[X] for X in hi if h[phi[X]] == 1 and le[phi[X]][m]})
        pls = any(lam.get(c0) == m and le[c0][m] and all(le[c0][lamx(t)] for t in Cp if t != c0) for c0 in p['cols'])
        ondesc = [a for a in range(n) if h[a] == 1 and le[a][m] and m in desc(a)]
        ks = bool(ondesc) and all(t in ondesc for t in Cp)
        cyc2j = any(L.join[a][b] == m for a, b in itertools.combinations(p['cols'], 2) if lam[a] == b and lam[b] == a)
        badj = any(L.join[a][b] == m for a, b in p['bad'])
        onfr = any(m in frontier(L, F, a, b, lam) for a, b in p['bad'])
        tag = ('PLS' if pls else '') + ('KSELF' if ks else '')
        cnt[('explained', bool(tag), 'closedHint', p['closedHint'])] += 1
        cnt[('type', tag or 'residual')] += 1
        if not tag:
            cnt[('residual shape', 'cyc2join' if cyc2j else ('badjoin' if badj else ('onfrontier' if onfr else 'other')))] += 1
            res.append((os.path.relpath(fn, A) if fn.startswith(A) else os.path.basename(fn), i, n, h[top], p['width'], m, 'cyc2join' if cyc2j else 'badjoin' if badj else 'fr' if onfr else '?'))
for k_, v in sorted(cnt.items(), key=str): print(k_, v)
print('residual examples'); [print('  ', r) for r in sorted(res, key=lambda r: r[2])[:8]]
