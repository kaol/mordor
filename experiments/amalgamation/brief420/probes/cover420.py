"""SAMPLES ONLY: chart structure.  For each flat y, E(y) = internal edges p->c of S with j <= a(y).  Report per model:
does every edge lie in some E(y)? max number of distinct edge atoms in an E(y)? are the atoms of E(y) below y?"""
import json, sys, hashlib
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief420/probes')
from lib420 import M
paths = json.load(open('/home/user/mordor/experiments/amalgamation/brief420/runs/hu1models.json'))
seen = set(); st = {}
def bump(k): st[k] = st.get(k, 0) + 1
for p in paths:
    d = json.load(open(p)); d = d[0] if isinstance(d, list) else d
    key = hashlib.md5(json.dumps([d['sets'], d['F'], sorted(d['S'])]).encode()).hexdigest()
    if key in seen: continue
    seen.add(key); L = M(d); le = L.le
    E = L.internal_edges(); flat = [y for y in range(L.n) if L.flat(y)]
    info = {}
    for (a, b) in E:
        j = L.join(L.lam(a), L.lam(b)); m = L.meet(a, b)
        info[(a, b)] = (j, m)
    cov = {y: [e for e in E if le[info[e][0]][L.a(y)]] for y in flat}
    allcov = all(any(e in cov[y] for y in flat) for e in E)
    bump('models'); bump('every edge covered' if allcov else 'some edge uncovered')
    mx = 0; below = True; belowany = False
    for y, es in cov.items():
        if not es: continue
        ats = {info[e][1] for e in es}; mx = max(mx, len(ats))
        if all(le[t][y] for t in ats): belowany = True
        if not any(le[t][y] for t in ats): below = False
    bump(f'max atoms per chart {mx}')
    bump('some chart with all its edge atoms below y' if belowany else 'no chart with atoms below y')
    bump('every chart has an edge atom below y' if below else 'a chart with no edge atom below y')
print(st)
