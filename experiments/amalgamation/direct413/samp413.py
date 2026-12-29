"""§34.3z⁴¹³ SAMPLES ONLY (not evidence): on stored models, which witnesses y realize RowFloor at each row c.
floor(c, y): h(y) >= 4, y <= J, and every atom below all F(t,y) (t atoms) lies below c.
Pred: y = lam_p v lam_c for an S-edge p -> c.  Own: y = the last point of c's descent with height >= 4 (if <= J)."""
import json, sys, glob
sys.path.insert(0, '../verdict405'); from vrf405 import load
from vrf412 import check
def anat(m, S):
    L = load(m); F, le, h, n, lam, jn = L['F'], L['le'], L['h'], L['n'], L['lam'], L['join']
    top = max(range(n), key=lambda u: h[u]); ats = [t for t in range(n) if h[t] == 1]
    edge = lambda p, c: c != p and le[c][lam(p)] and lam(c) != lam(p)
    J = 0
    for c in S: J = jn(J, lam(c))
    def floor(c, y):
        if h[y] < 4 or not le[y][J]: return False
        return all(le[a][c] for a in ats if all(le[a][F[t][y]] for t in ats))
    def desc(q):
        ws = [top]
        while h[ws[-1]] > 3: ws.append(F[q][ws[-1]])
        return ws
    out = {}
    for c in S:
        pred = [jn(lam(p), lam(c)) for p in S if edge(p, c)]
        own = [w for w in desc(c) if h[w] >= 4][-1]
        wit = [y for y in range(n) if floor(c, y)]
        out[c] = dict(pred=any(floor(c, y) for y in pred), own=floor(c, own), own_leJ=le[own][J], nwit=len(wit),
                      h4=[y for y in wit if h[y] == 4][:4])
    return J, out
if __name__ == '__main__':
    for f in sys.argv[1:]:
        m = json.load(open(f)); m = m[0] if isinstance(m, list) else m
        if 'S' not in m: continue
        r = check(m, m['S'])
        if not (r['HU0'] and r['closed'] and not r['HO_fail'] and r['J'] != r['n'] - 1): continue
        J, out = anat(m, m['S'])
        bad = [c for c, d in out.items() if not (d['pred'] or d['own'])]
        print(f.split('/')[-1][:44], 'J', J, 'PredOrOwn fails at', bad, {c: (d['pred'], d['own'], d['own_leJ'], d['nwit']) for c, d in out.items()})
