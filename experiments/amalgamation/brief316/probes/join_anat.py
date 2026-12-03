"""Samples only: is the unique defect of a one-defect stored model the join of a 2-cycle / of a bad pair?"""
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
        n, le, h = L.n, L.le, L.rank; m = p['TbDef'][0]; lam = p['lam']; cols = p['cols']
        cyc2 = [(c, d) for c, d in itertools.combinations(cols, 2) if lam[c] == d and lam[d] == c]
        if cyc2:
            ok = any(L.join[c][d] == m for c, d in cyc2); cnt[('2-cycle present; defect = join of a 2-cycle', ok, 'unb', p['unb'])] += 1
            cnt[('2-cycle join heights', tuple(sorted(h[L.join[c][d]] for c, d in cyc2)))] += 1
            if not ok: ex['cyc2 not at join'].append((os.path.relpath(fn, A), i, p['n'], p['H'], cyc2, m, [L.join[c][d] for c, d in cyc2]))
        if not p['hint']:
            jb = any(L.join[c][d] == m for c, d in p['bad'])
            cnt[('hint fails; closedHint', p['closedHint'], 'defect = join of SOME bad pair', jb)] += 1
            if not jb and p['closedHint'] is False: ex['CH fails, defect not a bad join'].append((os.path.relpath(fn, A), i, p['n'], p['H'], m, p['bad'], p['sinks'], p['unb'], len(p['PJ'])))
for k_, v in sorted(cnt.items(), key=str): print(k_, v)
for k_, v in ex.items(): print(k_, len(v)); [print('  ', r) for r in sorted(v, key=lambda r: r[2])[:10]]
