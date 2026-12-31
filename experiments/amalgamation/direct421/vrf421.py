"""§34.3z⁴²¹ worker's brute force (vrf405.load): S one simple cycle (searched); HU_1; J_C; CGS (y in R_2), CGA (flat y or
J_C <= a(a(z)) for flat z), CGB (y with F(x,y) <= x for a flat x), EAF (edge atoms in R_1), EAB, SRF (some row of S in
R_1), ARF; also every edge c -> e of any two rows (not only S) has c meet e in R_1 (EAX)."""
import json, sys, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct421')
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
    out = dict(HU1=HU1, aBot=a(bot) == bot, cycle=cyc)
    if cyc is None: return out
    JC = bot
    for c in cyc: JC = jn(JC, lam(c))
    atoms = [meet(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))]
    U = lambda y: le[JC][a(y)]
    out.update(CGS=any(U(y) for y in R[2]), CGA=any(U(y) for y in R[1]) or any(U(a(z)) for z in R[1]),
               CGB=any(U(y) for y in range(n) if any(le[F[x][y]][x] for x in R[1])),
               EAF=all(t in R[1] for t in atoms), EAB=all(t in R[1] for t in range(n) if h[t] == 1 and any(le[t][c] for c in cyc)),
               SRF=any(c in R[1] for c in cyc), ARF=all(c in R[1] for c in cyc),
               EAX=all(meet(c, e) in R[1] for c in L['rows'] for e in L['E'][c]))
    return out
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        print(p.split('/')[-1], check(m))
