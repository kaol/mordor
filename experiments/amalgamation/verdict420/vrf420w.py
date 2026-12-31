"""§34.3z⁴²⁰ worker's brute force for brief run 66's models (vrf405.load): S must be one simple cycle under the edge
relation; reports HU_1, a(bot), s_C (join of consecutive edge meets along the cycle) and its stage, J_C, whether some
y in R_1 / R_2 has J_C <= a(y), and J_C <= a(s_C) (CycleAtomGfp)."""
import json, sys, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/verdict420')
from vrf405 import load
def check(m):
    L = load(m); F, le, h, n, R, a, lam, jn, bot = L['F'], L['le'], L['h'], L['n'], L['R'], L['a'], L['lam'], L['join'], L['bot']
    S, sets = m['S'], m['sets']
    meet = lambda x, y: next(z for z in range(n) if sets[z] == (sets[x] & sets[y]))
    HU1 = all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n) if h[B] >= 4 and le[s][B])
    # find a Hamiltonian directed cycle on S under the edge relation (S small)
    cyc = None
    for perm in itertools.permutations(S[1:]):
        order = [S[0]] + list(perm)
        if all(order[(i + 1) % len(order)] in L['E'][order[i]] for i in range(len(order))): cyc = order; break
    out = dict(HU1=HU1, aBot=a(bot) == bot, cycle=cyc)
    if cyc is None: return out
    sC = bot
    for i in range(len(cyc)): sC = jn(sC, meet(cyc[i], cyc[(i + 1) % len(cyc)]))
    JC = bot
    for c in cyc: JC = jn(JC, lam(c))
    out.update(sC=sC, h_sC=h[sC], sC_in_R2=sC in R[2], sC_in_R1=sC in R[1], JC=JC, h_JC=h[JC], top_in_R2=L['top'] in R[2],
               CGS=any(le[JC][a(y)] for y in R[2]), CGS1=any(le[JC][a(y)] for y in R[1]), CAG=le[JC][a(sC)])
    return out
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        print(p.split('/')[-1], check(m))
