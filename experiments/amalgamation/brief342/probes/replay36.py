# brief run 36: definitional replay of the evf36 columns on stored models (SAMPLES ONLY; no SAT).
#   python3 replay36.py FILE.json [drop flags...]     e.g. pool_w0.json noCG noPJ noUnb
import sys, json, collections, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import evf36 as K
drop = frozenset(sys.argv[2:]); cnt = collections.Counter(); ex = collections.defaultdict(list)
for k, x in enumerate(json.load(open(sys.argv[1]))):
    F = json.loads(x['F']) if isinstance(x['F'], str) else x['F']
    L = K.ss.Lat(x['sets'])
    if L.rank[L.top] < 3: continue
    colv, info = K.check(L, F, drop)
    for c in ('EVv', 'EVR', 'EVF', 'EVT', 'EVM', 'MXC', 'AMX', 'RN4'):
        cnt[c, colv[c]] += 1
        if colv[c] and len(ex[c]) < 5: ex[c].append(k)
for kk, v in sorted(cnt.items(), key=str): print(kk, v)
print(dict(ex))
