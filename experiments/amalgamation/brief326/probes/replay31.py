"""brief run 31: replay KFL (+ mutants FLA, KFH) and KUP (+ mutant UP) on every stored model under the given dirs
(samples only).  A model counts for a column if it lies in the column's world; FAIL = the column's configuration
occurs (i.e. the statement is false on that model)."""
import sys, os, json, glob, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check31 import check31
import tight_probe as tp
seen = set(); tot = collections.defaultdict(collections.Counter); fails = collections.defaultdict(list)
for root in sys.argv[1:]:
    for p in sorted(glob.glob(os.path.join(root, '**', '*.json'), recursive=True)):
        try: M = json.load(open(p))
        except Exception: continue
        M = M if isinstance(M, list) else [M]
        for k, m in enumerate(M):
            if not isinstance(m, dict) or 'sets' not in m or 'F' not in m: continue
            key = json.dumps([m['sets'], m['F']])
            if key in seen: continue
            seen.add(key)
            try: L = tp.ss.Lat(m['sets'])
            except Exception: continue
            if len(m['F']) != L.n: continue
            for col in ('V0K', 'KFL', 'FLA', 'KFH', 'V0P', 'KUP', 'UP'):
                r = check31(L, m['F'], col)
                if not r['world']: continue
                tot[col]['in world'] += 1
                if r['ok']: tot[col]['FAIL' if col not in ('V0K', 'V0P') else 'has config'] += 1; fails[col].append(f'{os.path.relpath(p, root)}#{k}')
print('distinct models', len(seen))
for c in tot: print(c, dict(tot[c]), fails[c][:6] if c not in ('V0K', 'V0P') else '')
