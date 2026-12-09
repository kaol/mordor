# Brief run 34 (SAMPLES ONLY): build a deduplicated pool of stored W0 models (monotone, W0 via (T)) from
# brief332/runs/w0_pool.json, the bank, and every SAT dump under direct32*/direct33*/brief33*.
import sys, json, os, glob
A = '/home/user/mordor/experiments/amalgamation'
sys.path.insert(0, A + '/brief332/probes'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from mdl import M

def recs():
    for r in json.load(open(A + '/brief332/runs/w0_pool.json')): yield r['src'], r
    files = sorted(glob.glob(A + '/bank/*.json')) + sorted(glob.glob(A + '/direct3[23]*/*.json')) + \
        sorted(glob.glob(A + '/brief33*/**/*.json', recursive=True))
    for f in files:
        if f.endswith('index.json'): continue
        try: d = json.load(open(f))
        except Exception: continue
        for i, r in enumerate(d if isinstance(d, list) else [d]):
            if isinstance(r, dict) and 'sets' in r and 'F' in r: yield os.path.relpath(f, A) + '#%d' % i, r

out, seen = [], set()
for src, r in recs():
    key = json.dumps([r['sets'], r['F']])
    if key in seen: continue
    seen.add(key)
    try: m = M(r['sets'], r['F'])
    except Exception: continue
    if not m.W0() or not m.mono(): continue
    out.append({'src': src, 'sets': r['sets'], 'F': r['F']})
print(len(seen), 'distinct;', len(out), 'W0 + monotone')
json.dump(out, open(sys.argv[1], 'w'))
