"""samples only: collect distinct stored models in the minimal world (NoFix optional) with a bad pair and no K-edge bad pair."""
import sys, json, glob, mdl, pickle, hashlib
out = []; seen = set()
files = []
for pat in sys.argv[1:]: files += glob.glob(pat, recursive=True)
for fn in sorted(set(files)):
    try: data = json.load(open(fn))
    except Exception: continue
    if isinstance(data, dict): data = [data]
    if not isinstance(data, list): continue
    for d in data:
        if not isinstance(d, dict) or 'F' not in d or 'sets' not in d: continue
        try:
            F = d['F'] if isinstance(d['F'], list) else json.loads(d['F'])
            key = hashlib.md5(json.dumps([d['sets'], F]).encode()).hexdigest()
            if key in seen: continue
            seen.add(key); M = mdl.Mdl(d['sets'], F)
            if M.h[M.top] < 3 or not M.minimal(noNF=True): continue
            if not M.bad() or M.kedge_bad(): continue
            out.append(dict(sets=d['sets'], F=F, src=fn, nf=not any(M.fixed(q) for q in M.atoms)))
        except Exception as e: continue
json.dump(out, open('pool.json', 'w'))
print(len(seen), 'distinct;', len(out), 'in pool;', sum(o['nf'] for o in out), 'with NoFix')
