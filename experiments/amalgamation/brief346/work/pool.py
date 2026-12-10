# Collect stored level-k residue models (samples only) from the repo's dumps and bank. Read-only on the repo.
import json, glob, sys, hashlib
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss
A = '/home/user/mordor/experiments/amalgamation/'
files = [f for f in glob.glob(A + 'verdict344/rg2_*.json') + glob.glob(A + 'direct345/rg3_*.json') if 'nodf' not in f]
seen = {}; out = []
for f in files:
    for M in json.load(open(f)):
        if M.get('col') in ('RGo',): continue
        key = hashlib.md5(json.dumps([M['sets'], M['F'], M['k']]).encode()).hexdigest()
        if key in seen: continue
        seen[key] = 1; out.append(dict(sets=M['sets'], F=M['F'], k=M['k'], src=f.split('/')[-1] + ':' + M.get('col', '?')))
for f in glob.glob(A + 'bank/s34[45]_*.json'):
    M = json.load(open(f))
    if 'k' not in M: M['k'] = 2
    key = hashlib.md5(json.dumps([M['sets'], M['F'], M['k']]).encode()).hexdigest()
    if key in seen: continue
    seen[key] = 1; out.append(dict(sets=M['sets'], F=M['F'], k=M['k'], src=f.split('/')[-1]))
json.dump(out, open('pool.json', 'w'))
import collections; print(len(out), collections.Counter(m['k'] for m in out))
