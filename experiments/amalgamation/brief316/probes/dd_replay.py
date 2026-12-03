"""Bank replay of DD (defect dichotomy) on stored models.  For a model let
   PLSL = landings m in Z of colours c0 in PLS configuration (c0 <= lambda(c0) = m, c0 <= lambda(tau) for every
          high-column phi-atom tau <= m, tau != c0);   BJ = joins c v c' (height 2, in Z) of bad pairs.
 DD-1  (one-defect world: base + NoFix + exactly one Tb-defective row m*):  m* in PLSL u BJ.
 DD-W  (any stored model in W+ (base: every Z row lands, Tb at atoms) + NoFix, hint failing): some row of PLSL u BJ
        violates D_p (lambda(m) <= m).  [the form with payoff: W0 + NoFix lies in it and has no D_p violator]
 Also over models in W (non-Z-rows may not land): DD-W restricted to rows that land."""
import sys, json, glob, os, collections, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pin_check import profile, kdef, ss
A = '/home/user/mordor/experiments/amalgamation/'
args = sys.argv[1:]
files = sorted(set(sum((glob.glob(A + d + '/*.json') for d in args if not d.endswith('.json')), []))) + [a for a in args if a.endswith('.json')]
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
        if p['hint'] is None or p['hint'] or not p['nofix'] or not (p['mono'] and p['abot'] and p['zt'] and p['n1']): continue
        n, le, h, top = L.n, L.le, L.rank, L.top; phi = F[0]; lam = p['lam']
        Zs = {x for x in range(n) if phi[x] == 0}
        def desc(x):
            z = top; s = []
            while z not in s: s.append(z); z = F[x][z]
            return s
        def lamx(x): return next((z for z in desc(x) if h[z] <= 2), None)
        hi = [y for y in range(n) if h[y] > 2]
        def Cp(m): return sorted({phi[X] for X in hi if h[phi[X]] == 1 and le[phi[X]][m]})
        PLSL = {lam[c0] for c0 in p['cols'] if lam[c0] in Zs and h[lam[c0]] == 2 and le[c0][lam[c0]]
                and all(lamx(t) is not None and le[c0][lamx(t)] for t in Cp(lam[c0]) if t != c0)}
        BJ = {L.join[a][b] for a, b in p['bad'] if h[L.join[a][b]] == 2 and L.join[a][b] in Zs}
        viol = {m for m in Zs if h[m] == 2 and lamx(m) is not None and le[lamx(m)][m]}
        k = kdef(p)
        tag = os.path.relpath(fn, A) if fn.startswith(A) else os.path.basename(fn)
        if k == 1:
            ok = p['TbDef'][0] in PLSL | BJ; cnt[('DD-1', ok)] += 1
            if not ok: ex['DD-1'].append((tag, i, n, h[top], p['width'], p['TbDef']))
        atomsTb = all(not any(le[F[a][y]][a] for y in hi) for a in p['cols'])
        if p['base'] and atomsTb:
            ok = bool(viol & (PLSL | BJ)); cnt[('DD-W (W+ type, all Z rows land)', 'k', k, ok)] += 1
            if not ok: ex['DD-W'].append((tag, i, n, h[top], p['width'], sorted(viol), sorted(PLSL), sorted(BJ), p['TbDef']))
        elif atomsTb:
            ok = bool(viol & (PLSL | BJ)); cnt[('DD-W (W type, some Z row does not land)', ok)] += 1
            if not ok: ex['DD-W(W)'].append((tag, i, n, h[top], p['width'], sorted(viol), sorted(PLSL), sorted(BJ), p['TbDef']))
for k_, v in sorted(cnt.items(), key=str): print(k_, v)
for k_, v in ex.items(): print(k_, 'failures', len(v)); [print('  ', r) for r in sorted(v, key=lambda r: r[2])[:6]]
