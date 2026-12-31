"""§34.3z⁴²² brute force: for a model {sets, F, S} with S one simple cycle (searched), the CycleGfpARoute witnesses
W = {flat z : J_C <= a(z) or J_C <= a(a(z))} and which named shapes they take (row of C, below a row, <= s_C,
a(z) >= some row, a(z) >= some flat row, both <= s_C and a(z) >= some row)."""
import json, sys, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct422')
from vrf405 import load
def check(m):
    L = load(m); F, le, h, n, R, a, lam, jn, bot = L['F'], L['le'], L['h'], L['n'], L['R'], L['a'], L['lam'], L['join'], L['bot']
    S, sets = m['S'], m['sets']
    meet = lambda x, y: next(z for z in range(n) if sets[z] == (sets[x] & sets[y]))
    HU1 = all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n) if h[B] >= 4 and le[s][B])
    cyc = None
    for perm in itertools.permutations(S[1:]):
        o = [S[0]] + list(perm)
        if all(o[(i + 1) % len(o)] in L['E'][o[i]] for i in range(len(o))): cyc = o; break
    if cyc is None: return dict(HU1=HU1, cycle=None)
    JC = bot
    for c in cyc: JC = jn(JC, lam(c))
    sC = bot
    for i in range(len(cyc)): sC = jn(sC, meet(cyc[i], cyc[(i + 1) % len(cyc)]))
    W = [z for z in R[1] if le[JC][a(z)] or le[JC][a(a(z))]]
    return dict(HU1=HU1, cycle=cyc, JC=JC, sC=sC, W=W, Wh=[h[z] for z in W],
                CWR=any(z in cyc for z in W), CWB=any(le[z][c] for z in W for c in cyc), CWS=any(le[z][sC] for z in W),
                CWA=any(le[c][a(z)] for z in W for c in cyc), CWF=any(le[c][a(z)] and c in R[1] for z in W for c in cyc),
                CWX=any(le[z][sC] and le[c][a(z)] for z in W for c in cyc),
                CWU=any(le[c][z] for z in W for c in cyc), CWE=any(all(le[c][a(z)] for c in cyc) for z in W),
                CWL=any(c in R[1] and le[lam(c)][a(z)] for z in W for c in cyc),
                CWM=any(cyc[i] in R[1] and le[cyc[i]][a(z)] and le[meet(cyc[i - 1], cyc[i])][z] and le[meet(cyc[i], cyc[(i + 1) % len(cyc)])][z]
                        for z in W for i in range(len(cyc))))
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        print(p.split('/')[-1], check(m))
