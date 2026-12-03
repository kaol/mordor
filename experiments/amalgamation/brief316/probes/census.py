"""Samples only: one consistent census for the brief (bank replay).  Scope: every distinct stored model in the listed
dirs/files with base (monotone, a(bot)=bot, ZT, n1, h(top)>=3, every row of Z lands), NoFix, Tb at every colour row and
ColourGain at every colour row.  Splits by number k of Tb-defective rows of Z.
  type of the defect (k = 1): PLS landing / bad-pair join (BJ) / both / other;  DD-W: for hint-failing models, some
  row of PLSL u BJ violates D_p."""
import sys, json, glob, os, collections, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pin_check import profile, ss
A = '/home/user/mordor/experiments/amalgamation/'
args = sys.argv[1:]
files = sorted(set(sum((glob.glob(A + d + '/*.json') for d in args if not d.endswith('.json')), []))) + [a for a in args if a.endswith('.json')]
seen = set(); cnt = collections.Counter(); ex = []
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
        if not (p['base'] and p['nofix']) or p['hint'] is None: continue
        if any(c in p['TbDef'] or c in p['CGDef'] for c in p['cols']): continue
        n, le, h, top = L.n, L.le, L.rank, L.top; phi = F[0]; lam = p['lam']; Zs = {x for x in range(n) if phi[x] == 0}
        hi = [y for y in range(n) if h[y] > 2]; lamZ = p['lamZ']
        Cp = lambda m: {phi[X] for X in hi if h[phi[X]] == 1 and le[phi[X]][m]}
        PLSL = {lam[c0] for c0 in p['cols'] if lam[c0] in Zs and h[lam[c0]] == 2 and le[c0][lam[c0]] and all(le[c0][lamZ[t]] for t in Cp(lam[c0]) if t != c0)}
        BJ = {L.join[a][b] for a, b in p['bad'] if h[L.join[a][b]] == 2 and L.join[a][b] in Zs}
        viol = {m for m in Zs if h[m] == 2 and le[lamZ[m]][m]}
        k = len(p['TbDef'])
        cnt[('k', k)] += 1
        if k == 1:
            m = p['TbDef'][0]
            t = ('PLS' if m in PLSL else '') + ('BJ' if m in BJ else '') or 'other'
            cnt[('k=1 defect type', t, 'closedHint', p['closedHint'])] += 1
            if t == 'other': ex.append((os.path.relpath(fn, A) if fn.startswith(A) else os.path.basename(fn), i, n, h[top], p['width'], m, p['hint']))
        if not p['hint']:
            ok = bool(viol & (PLSL | BJ)); cnt[('DD-W (hint fails)', 'k', k, ok)] += 1
            if not ok: ex.append(('DDfail', os.path.relpath(fn, A) if fn.startswith(A) else os.path.basename(fn), i, n))
for k_, v in sorted(cnt.items(), key=str): print(k_, v)
print('exceptions', ex[:10])
