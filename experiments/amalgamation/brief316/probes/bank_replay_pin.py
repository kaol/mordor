"""Bank replay (samples only) of the one-defect profile over every stored model in the listed dirs."""
import sys, json, glob, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pin_check import profile, kdef
A = '/home/user/mordor/experiments/amalgamation/'
files = sorted(set(sum((glob.glob(A + d + '/*.json') for d in sys.argv[1:]), [])))
seen = set(); cnt = collections.Counter(); rows = []
for fn in files:
    try: Ms = json.load(open(fn))
    except Exception: continue
    Ms = Ms if isinstance(Ms, list) else [Ms]
    for i, m in enumerate(Ms):
        if not isinstance(m, dict) or 'sets' not in m or 'F' not in m: continue
        F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
        key = (tuple(m['sets']), json.dumps(F))
        if key in seen: continue
        seen.add(key)
        p = profile(m['sets'], F); k = kdef(p)
        cnt[('base', p['base'], 'nofix', p['nofix'])] += 1
        if k is not None:
            cnt[('k', k, 'hint', p['hint'], 'closedHint', p['closedHint'])] += 1
            rows.append((k, os.path.relpath(fn, A), i, p['n'], p['H'], p['width'], p['TbDef'], p['DpDef'], len(p['CGDef']), p['hint'], p['closedHint'], p.get('selfbad'), p['unb'], len(p['PJ'])))
for k_, v in sorted(cnt.items(), key=str): print(k_, v)
rows.sort()
for r in rows[:60]: print(r)
print('distinct models', len(seen))
