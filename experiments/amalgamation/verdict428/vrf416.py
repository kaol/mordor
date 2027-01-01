"""§34.3z⁴¹⁶ independent replay for the LB / FlatBelow / ARoute models (stages and lines from vrf405.load, statements
from their definitions): for every internal edge c -> e of S (e != c, e <= lam_c, lam_e != lam_c) with join j:
  LB-witness  = some x ∈ R_1 with x <= j <= a(x)           (LB SAT needs none at every edge)
  JA2-witness = j ∈ R_1, or some x ∈ R_1 with j <= a(x)      (ARoute)
  LR-witness  = some flat y (F(⊥,y) = ⊥) with y <= j <= a(y)  (FlatBelow(2), brief run 64's shape)
  EJ2         = j ∈ R_2                                       (EdgeJoinStage_2 at that edge)
Also: lattice, monotonicity, HU_0/HU_1, S successor-closed, a(⊥), R_1 = flat set?, R_3 tight (h <= 3 on R_3)."""
import json, sys
sys.path.insert(0, '.')
from vrf405 import load
def check(m, S):
    L = load(m); F, le, h, n, R, a, lam, jn, bot = L['F'], L['le'], L['h'], L['n'], L['R'], L['a'], L['lam'], L['join'], L['bot']
    lat = all(sum(1 for z in range(n) if le[x][z] and le[y][z] and all(le[z][w] for w in range(n) if le[x][w] and le[y][w])) == 1
              for x in range(n) for y in range(n))
    mono = all(le[F[x][y]][F[x2][y]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n)) and \
           all(le[F[x][y]][F[x][y2]] for x in range(n) for y in range(n) for y2 in range(n) if le[y][y2])
    HU = lambda j: all(not le[F[s][B]][s] for s in range(n) if h[s] <= j for B in range(n) if h[B] >= 4 and le[s][B])
    okS = bool(S) and all(c in L['rows'] and any(e in S for e in L['E'][c]) for c in S)
    flat = {y for y in range(n) if F[bot][y] == bot}
    edges = [(c, e, jn(lam(c), lam(e))) for c in S for e in S if e != c and le[e][lam(c)] and lam(e) != lam(c)]
    rows = []
    for c, e, j in edges:
        rows.append(dict(c=c, e=e, j=j, hj=h[j], LB=[x for x in R[1] if le[x][j] and le[j][a(x)]],
                         JA2=(j in R[1]) or any(le[j][a(x)] for x in R[1]), LR=[y for y in flat if le[y][j] and le[j][a(y)]],
                         EJ2=j in R[2]))
    return dict(lattice=lat, monotone=mono, HU0=HU(0), HU1=HU(1), S_ok=okS, aBot=a(bot) == bot, R1_is_flat=set(R[1]) == flat,
                R3_tight=all(h[z] <= 3 for z in R[3]), hmaxR2=max(h[z] for z in R[2]), edges=rows,
                LB_holds=any(r['LB'] for r in rows), JA2_holds=any(r['JA2'] for r in rows), LR_holds=any(r['LR'] for r in rows),
                EJ2_holds=any(r['EJ2'] for r in rows))
if __name__ == '__main__':
    m = json.load(open(sys.argv[1])); m = m[0] if isinstance(m, list) else m
    S = json.loads(sys.argv[2]); r = check(m, S); E = r.pop('edges')
    print(r); [print('  ', e) for e in E]
