# Brief run 39: SAMPLES ONLY (stored residue models from the repo's dumps, read-only; brief346/work/pool.py's sources)
# plus the bank. Pre-filter for choosing columns; never evidence.
import sys, json, glob, collections, hashlib, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bf import C
import separator_stages as ss
A = '/home/user/mordor/experiments/amalgamation/'
files = [f for f in glob.glob(A + 'verdict344/rg2_*.json') + glob.glob(A + 'direct345/rg3_*.json') + glob.glob(A + 'direct347/*.json') + glob.glob(A + 'verdict346/*.json') + glob.glob(A + 'brief346/runs/*.json')]
seen = set(); T = collections.Counter(); bad = []
for f in files:
    try: Ms = json.load(open(f))
    except Exception: continue
    if not isinstance(Ms, list): Ms = [Ms]
    for M in Ms:
        if not isinstance(M, dict) or 'sets' not in M: continue
        key = hashlib.md5(json.dumps([M['sets'], M['F']]).encode()).hexdigest()
        if key in seen: continue
        seen.add(key); L = ss.Lat(M['sets'])
        for k in range(1, L.height - 1):
            c = C(M['sets'], M['F'], k, L)
            if not (c.world() and c.diagfree()): continue
            kk = 'k%d' % k; T[kk, 'models'] += 1
            dip = c.DIP(); cu = c.cuts(); ck = [w for w in range(c.n) if c.cutK(w)]
            T[kk, 'DIP fails'] += not dip; T[kk, 'no clean'] += not cu; T[kk, 'no cutK'] += not ck
            T[kk, 'ReduceK(clean) fails'] += not (dip or cu); T[kk, 'ReduceK(cutK) fails'] += not (dip or ck)
            for q in c.ontime():
                v = c.violator(q); d = c.dip(q)
                T[kk, 'viol==dip' if v == d else 'VIOL!=DIP'] += 1
            for w in ck:
                inc, wor, hasg, tr = c.restrict_check(w)
                T['cutK step', inc, wor, tr] += 1
            if not (dip or cu): bad.append(dict(sets=M['sets'], F=M['F'], k=k, src=os.path.basename(f), n=c.n, H=c.H))
for x in sorted(T, key=str): print(T[x], x)
json.dump(bad, open('samples_reducek_fail.json', 'w'))
