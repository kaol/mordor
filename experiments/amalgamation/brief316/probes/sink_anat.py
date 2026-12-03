"""Samples only: sink anatomy of stored one-defect models with ClosedHint failing (every sink of K has a bad pair)."""
import sys, json, glob, os, collections, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pin_check import profile, kdef, ss
A = '/home/user/mordor/experiments/amalgamation/'
files = sorted(set(sum((glob.glob(A + d + '/*.json') for d in sys.argv[1:]), [])))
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
        if kdef(p) != 1 or p['closedHint'] is not False: continue
        n, le, h = L.n, L.le, L.rank; m = p['TbDef'][0]; lam = p['lam']
        sinks = p['sinks']
        types = []
        for S in sinks:
            atomS = all(h[lam[c]] == 1 for c in S)
            types.append(('atomcycle' if atomS else 'mixed', len(S)))
        cnt[('sinktypes', tuple(sorted(types)))] += 1
        anyatom2 = any(t == ('atomcycle', 2) for t in types)
        cnt[('has atom 2-cycle sink', anyatom2)] += 1
        cnt[('has atom-cycle sink', any(t[0] == 'atomcycle' for t in types))] += 1
        caseB = bool(p['selfbad']); cnt[('caseB (bad self-colour)', caseB)] += 1
        joins = {L.join[c][d] for S in sinks for c, d in itertools.combinations(S, 2) if (c, d) in p['bad'] or (d, c) in p['bad']}
        cnt[('defect = join of a bad pair inside a sink', m in joins)] += 1
        atomsm = [c for c in p['cols'] if le[c][m]]
        cnt[('#colours below defect', len(atomsm))] += 1
        insink = [c for c in atomsm if any(c in S for S in sinks)]
        cnt[('#colours below defect lying in a sink', len(insink))] += 1
        if not any(t[0] == 'atomcycle' for t in types): ex.append((os.path.relpath(fn, A), i, p['n'], p['H'], types, m, atomsm, caseB))
for k_, v in sorted(cnt.items(), key=str): print(k_, v)
print('no atom-cycle sink:', len(ex)); [print('  ', r) for r in sorted(ex, key=lambda r: r[2])[:15]]
