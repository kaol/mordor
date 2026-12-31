"""§34.3z⁴¹⁸ worker's brute force for the direct418 columns (vrf405.load; statements from runs.txt):
reports HU_1, S a cycle set, a(bot) = bot, R_1 = flat, the least height of a flat point with high gfp (witness height),
whether AH_1 holds at flat points of height <= 1, <= 2, above a trace atom (TA), above none (NA), and per internal edge
D2 = hinge top T (least F(bot,.)-prefixed z >= lam_c v lam_e) in R_1 or below a(y), y in R_1."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct418')
from vrf405 import load
def check(m):
    L = load(m); F, le, h, n, R, a, lam, jn, bot = L['F'], L['le'], L['h'], L['n'], L['R'], L['a'], L['lam'], L['join'], L['bot']
    S = m['S']
    HU1 = all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n) if h[B] >= 4 and le[s][B])
    okS = bool(S) and all(c in L['rows'] and any(e in S for e in L['E'][c]) for c in S)
    flat = {y for y in range(n) if F[bot][y] == bot}
    low = lambda y: h[a(y)] <= 3
    trs = {t for t in range(n) if h[t] == 1 and any(le[t][c] for c in S)}
    wit = [y for y in R[1] if not low(y)]
    def D2(j):
        pre = [z for z in range(n) if le[j][z] and le[F[bot][z]][z]]
        T = next(z for z in pre if all(le[z][w] for w in pre))
        return T in R[1] or any(le[T][a(y)] for y in R[1])
    edges = [(c, e) for c in S for e in S if e in L['E'][c]]
    d2 = [D2(jn(lam(c), lam(e))) for c, e in edges]
    return dict(HU1=HU1, S_ok=okS, aBot=a(bot) == bot, R1_flat=set(R[1]) == flat,
                wit_hmin=min((h[y] for y in wit), default=None), AH_h1=all(low(y) for y in R[1] if h[y] <= 1),
                AH_h2=all(low(y) for y in R[1] if h[y] <= 2),
                TA=all(low(y) for y in R[1] if any(le[t][y] for t in trs)),
                NA=all(low(y) for y in R[1] if not any(le[t][y] for t in trs)), D2=f'{sum(d2)}/{len(d2)}')
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        print(p.split('/')[-1], check(m))
