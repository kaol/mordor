"""§34.3z⁴¹³ SAMPLES ONLY: which edges a -> b of S give a floor witness lam_a v lam_b for row c (closed HO models)."""
import json, sys
sys.path.insert(0, '../verdict405'); from vrf405 import load
from vrf412 import check
keys = ['meet<=c', 'end-shares-atom', 'a=c or b=c', 'b->c or c->a (adjacent)', 'meet-atom<=c and adjacent']
tot = {k: [0, 0] for k in keys}
for f in sys.argv[1:]:
    m = json.load(open(f)); m = m[0] if isinstance(m, list) else m
    if 'S' not in m: continue
    r = check(m, m['S'])
    if not (r['HU0'] and r['closed'] and not r['HO_fail'] and r['J'] != r['n'] - 1): continue
    S = m['S']; L = load(m); F, le, h, n, lam, jn = L['F'], L['le'], L['h'], L['n'], L['lam'], L['join']
    ats = [t for t in range(n) if h[t] == 1]
    edge = lambda p, c: c != p and le[c][lam(p)] and lam(c) != lam(p)
    wit = lambda c, y: h[y] >= 4 and all(le[a][c] for a in ats if all(le[a][F[t][y]] for t in ats))
    E = [(a, b) for a in S for b in S if edge(a, b)]
    bad = {k: [] for k in keys}
    for c in S:
        W = [(a, b) for (a, b) in E if wit(c, jn(lam(a), lam(b)))]
        sa = lambda x: any(le[t][x] and le[t][c] for t in ats)
        fam = {'meet<=c': [(a, b) for (a, b) in W if any(le[t][a] and le[t][b] and le[t][c] for t in ats)],
               'end-shares-atom': [(a, b) for (a, b) in W if sa(a) or sa(b)],
               'a=c or b=c': [(a, b) for (a, b) in W if c in (a, b)],
               'b->c or c->a (adjacent)': [(a, b) for (a, b) in W if c in (a, b) or edge(b, c) or edge(c, a)],
               'meet-atom<=c and adjacent': [(a, b) for (a, b) in W if any(le[t][a] and le[t][b] and le[t][c] for t in ats) and (c in (a, b) or edge(b, c) or edge(c, a))]}
        for k in keys:
            if not fam[k]: bad[k].append(c)
    for k in keys: tot[k][0] += 1; tot[k][1] += not bad[k]
    print(f.split('/')[-1][:40], {k: v for k, v in bad.items() if v})
print({k: f'{v[1]}/{v[0]}' for k, v in tot.items()})
