"""§34.3z⁴¹⁹ worker's brute force (vrf405.load): per internal edge p -> c of S (j = lam_p v lam_c, m = p meet c,
T_s = least F(s,.)-prefixed z >= j): D2 (flat y, T_bot <= a(y)), D2T (y above a trace atom), D2M (y >= m),
D2S (T_m <= a(y)); counts of edges where each holds; HU_1, S a cycle set, a(bot) = bot; XFA (some flat atom has a high gfp)."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct419')
from vrf405 import load
def check(m):
    L = load(m); F, le, h, n, R, a, lam, jn, bot = L['F'], L['le'], L['h'], L['n'], L['R'], L['a'], L['lam'], L['join'], L['bot']
    S, sets = m['S'], m['sets']
    meet = lambda x, y: next(z for z in range(n) if sets[z] == (sets[x] & sets[y]))
    HU1 = all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n) if h[B] >= 4 and le[s][B])
    okS = bool(S) and all(c in L['rows'] and any(e in S for e in L['E'][c]) for c in S)
    flat = R[1]
    trs = {t for t in range(n) if h[t] == 1 and any(le[t][c] for c in S)}
    def T(s0, j):
        pre = [z for z in range(n) if le[j][z] and le[F[s0][z]][z]]
        return next(z for z in pre if all(le[z][w] for w in pre))
    cnt = dict(D2=0, D2T=0, D2M=0, D2S=0, D2MS=0, D2MST=0); E = 0
    for p in S:
        for c in S:
            if c not in L['E'][p]: continue
            E += 1; j = jn(lam(p), lam(c)); mm = meet(p, c); Tb, Tm = T(bot, j), T(mm, j)
            cnt['D2'] += any(le[Tb][a(y)] for y in flat)
            cnt['D2T'] += any(le[Tb][a(y)] for y in flat if any(le[t][y] for t in trs))
            cnt['D2M'] += any(le[Tb][a(y)] for y in flat if le[mm][y])
            cnt['D2S'] += any(le[Tm][a(y)] for y in flat)
            cnt['D2MS'] += any(le[Tm][a(y)] for y in flat if le[mm][y])
            cnt['D2MST'] += any(le[Tm][a(y)] for y in flat if le[mm][y] and le[y][Tm])
    return dict(HU1=HU1, S_ok=okS, aBot=a(bot) == bot, edges=E, **cnt,
                XFA=any(h[t] == 1 and h[a(t)] >= 4 for t in flat))
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        print(p.split('/')[-1], check(m))
