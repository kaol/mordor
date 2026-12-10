# brief run 35: pool of stored W0 + n1 models (samples only, never evidence). Reads every JSON under the repository's
# experiments/amalgamation tree (read-only), keeps entries with keys sets and F whose model satisfies W0 + n1 (bank.M.w0),
# deduplicates, writes pool_w0.json in the current directory.
import sys, os, json, glob
A = '/home/user/mordor/experiments/amalgamation'
sys.path.insert(0, A); sys.path.insert(0, os.path.join(A, '..', 'separation'))
from bank import M
seen = set(); out = []; nfile = 0
for f in sorted(glob.glob(A + '/**/*.json', recursive=True)):
    try:
        if os.path.getsize(f) > 60_000_000: continue
        d = json.load(open(f))
    except Exception: continue
    ds = d if isinstance(d, list) else [d]
    for x in ds:
        if not isinstance(x, dict) or 'sets' not in x or 'F' not in x: continue
        F = json.loads(x['F']) if isinstance(x['F'], str) else x['F']
        key = (tuple(x['sets']), json.dumps(F))
        if key in seen: continue
        seen.add(key)
        try: m = M(x['sets'], F)
        except Exception: continue
        if m.w0: out.append(dict(sets=x['sets'], F=F, src=os.path.relpath(f, A)))
    nfile += 1
json.dump(out, open('pool_w0.json', 'w'))
print('files', nfile, 'distinct models', len(seen), 'W0+n1', len(out))
