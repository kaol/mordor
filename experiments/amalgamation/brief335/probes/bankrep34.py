# Brief run 34 bank replay (definitional check() only; no search): RFX* (W0 drops noCG,noPJ,noUnb) and RDX* (drop noCG)
import sys, json, glob, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
import ks_probe34 as kp
cnt = collections.Counter(); hits = collections.defaultdict(list)
for f in sorted(glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json')):
    try: d = json.load(open(f))
    except Exception: cnt['unreadable'] += 1; continue
    ms = d if isinstance(d, list) else [d]
    for m in ms:
        if not isinstance(m, dict) or 'sets' not in m or 'F' not in m: cnt['noF'] += 1; continue
        F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']; L = kp.ss.Lat(m['sets'])
        if L.rank[L.top] < 3: continue
        F = [[(F[x][y] if L.rank[x] <= 2 else L.top) for y in range(L.n)] for x in range(L.n)]
        a, _ = kp.check(L, F, frozenset({'noCG', 'noPJ', 'noUnb'})); b, _ = kp.check(L, F, frozenset({'noCG'}))
        cnt['models'] += 1
        for c in ('RFX', 'RFXn', 'RFnP'): cnt[c, a[c]] += 1; a[c] and hits[c].append(f.split('/')[-1])
        for c in ('RDX', 'RDXa'): cnt[c, b[c]] += 1; b[c] and hits[c].append(f.split('/')[-1])
for k in sorted(cnt, key=str): print(k, cnt[k])
for c, l in hits.items(): print(c, l[:8])
