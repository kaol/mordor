"""§34.3z⁴¹³ SAMPLES ONLY: which families contain a RowFloor witness for every row (closed HO models on file)."""
import json, sys
sys.path.insert(0, '../verdict405'); from vrf405 import load
from vrf412 import check
def fam(m, S):
    L = load(m); F, le, h, n, lam, jn = L['F'], L['le'], L['h'], L['n'], L['lam'], L['join']
    top = max(range(n), key=lambda u: h[u]); ats = [t for t in range(n) if h[t] == 1]
    edge = lambda p, c: c != p and le[c][lam(p)] and lam(c) != lam(p)
    J = 0
    for c in S: J = jn(J, lam(c))
    def wit(c, y): return h[y] >= 4 and le[y][J] and all(le[a][c] for a in ats if all(le[a][F[t][y]] for t in ats))
    res = {}
    for c in S:
        anyjoin = [jn(lam(a), lam(b)) for a in S for b in S if lam(a) != lam(b)]
        edgej = [jn(lam(a), lam(b)) for a in S for b in S if edge(a, b)]
        outj = [jn(lam(c), lam(e)) for e in S if edge(c, e)]
        inj = [jn(lam(p), lam(c)) for p in S if edge(p, c)]
        ownj = [jn(lam(c), lam(b)) for b in S if lam(b) != lam(c)]
        notc = [jn(lam(a), lam(b)) for a in S for b in S if lam(a) != lam(b) and not le[c][jn(lam(a), lam(b))]]
        res[c] = dict(anyjoin=any(wit(c, y) for y in anyjoin), edgej=any(wit(c, y) for y in edgej), outj=any(wit(c, y) for y in outj),
                      inj=any(wit(c, y) for y in inj), ownj=any(wit(c, y) for y in ownj), notc=any(wit(c, y) for y in notc))
    return res
keys = ['anyjoin', 'edgej', 'outj', 'inj', 'ownj', 'notc']
tot = {k: [0, 0] for k in keys}
for f in sys.argv[1:]:
    m = json.load(open(f)); m = m[0] if isinstance(m, list) else m
    if 'S' not in m: continue
    r = check(m, m['S'])
    if not (r['HU0'] and r['closed'] and not r['HO_fail'] and r['J'] != r['n'] - 1): continue
    res = fam(m, m['S'])
    for k in keys:
        tot[k][0] += 1; tot[k][1] += all(d[k] for d in res.values())
    print(f.split('/')[-1][:40], {k: [c for c, d in res.items() if not d[k]] for k in keys})
print('models where every row has a witness in the family:', {k: f'{v[1]}/{v[0]}' for k, v in tot.items()})
