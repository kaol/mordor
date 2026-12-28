"""§34.3z⁴⁰⁷ brute-force check of brief407's models (uses verdict405/vrf405.load; statements written here):
HU_0, trace HT, J, p, BJ (J ≤ b(J)), PJ (F(⊥,J) ≤ J), JointPrefix (F(t,J) ≤ J for t = ⊥ and every trace atom),
JointPrefix_p (same, t ≤ p), JBridge, ⊤ ∈ R_2, closedness of S."""
import json, sys
sys.path.insert(0, '../verdict405'); from vrf405 import load
def check(m):
    L = load(m); F, le, h, top, bot, R, n = L['F'], L['le'], L['h'], L['top'], L['bot'], L['R'], L['n']
    S = m['S']; E = L['E']
    okS = bool(S) and all(c in L['rows'] and any(e in S for e in E[c]) for c in S)
    closed = okS and all(any(c in E[d] for d in S) for c in S)
    ht = lambda t: all(not le[F[t][B]][t] for B in range(n) if h[B] >= 4 and le[t][B])
    HU0 = ht(bot)
    J = bot
    for c in S: J = L['join'](J, L['lam'](c))
    p = F[bot][J]
    tr = [t for t in range(n) if h[t] == 1 and any(le[t][c] for c in S)]
    bad = [t for t in tr if not ht(t)]
    bJ = L['b'](J)
    return dict(okS=okS, closed=closed, HU0=HU0, J=J, top=top, p=p, trace=tr, traceHTfail=bad,
                BJ=le[J][bJ], bJ=bJ, PJ=le[p][J],
                JointPrefix=all(le[F[t][J]][J] for t in [bot] + tr),
                JointPrefix_p=all(le[F[t][J]][J] for t in [bot] + [t for t in tr if le[t][p]]),
                JBridge=any(F[bot][y] == bot and le[J][F[y][J]] for y in range(n)),
                topR2=top in R[2], FpJ=F[p][J])
if __name__ == '__main__':
    for f in sys.argv[1:]:
        print(f.split('/')[-1][:40], check(json.load(open(f))))
