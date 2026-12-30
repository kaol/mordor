"""§34.3z⁴¹⁷ worker's brute-force replay of brief417's counterexamples (stages, a, lines, edges from vrf405.load;
statements written from brief417/brief.md's definitions, no code shared with brief417/probes):
  FB2   no internal edge c->e of S has a flat y with y <= j <= a(y)          (FlatBelow fails)
  JAA   some internal edge join j is outside R_1 and below no a(x), x in R_1   (ARoute-for-all fails)
  JAC   JAA with the escaping edge on a directed cycle of S's edge graph
  AHP1  every y in R_1 above two distinct rows of S has h(a y) <= 3           (FlatCap fails)
  AHQ1  every y = c v e in R_1 (c != e in S) has h(a y) <= 3                  (FlatCap-join fails)
  AHJ1  every y in R_1 with y <= J (join of the lines of S) has h(a y) <= 3   (FlatGfpJ fails)
  TO2   top not in R_2.     Also: HU_1, S a cycle set, a(bot) = bot, R_3 = L?, FlatGfp hypothesis AH_1 (must be False)."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/verdict417')
from vrf405 import load

def check(m):
    L = load(m); F, le, h, n, R, a, lam, jn, bot, top = L['F'], L['le'], L['h'], L['n'], L['R'], L['a'], L['lam'], L['join'], L['bot'], L['top']
    S = m['S']
    HU1 = all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n) if h[B] >= 4 and le[s][B])
    okS = bool(S) and all(c in L['rows'] and any(e in S for e in L['E'][c]) for c in S)
    edges = [(c, e) for c in S for e in S if e in L['E'][c]]
    flat = R[1]
    def esc(c, e):
        j = jn(lam(c), lam(e))
        return j not in R[1] and not any(le[j][a(x)] for x in R[1])
    def oncycle(c, e):
        seen, st = set(), [e]
        while st:
            x = st.pop()
            if x == c: return True
            if x in seen: continue
            seen.add(x); st += [z for z in S if z in L['E'][x]]
        return False
    J = bot
    for c in S: J = jn(J, lam(c))
    low = lambda y: h[a(y)] <= 3
    return dict(
        HU1=HU1, S_ok=okS, aBot=a(bot) == bot, R3_is_L=len(R[3]) == n, TO2=top not in R[2],
        AH1=all(low(y) for y in flat),
        FB2=not any(le[y][jn(lam(c), lam(e))] and le[jn(lam(c), lam(e))][a(y)] for c, e in edges for y in flat),
        JAA=any(esc(c, e) for c, e in edges),
        JAC=any(esc(c, e) and oncycle(c, e) for c, e in edges),
        AHP1=all(low(y) for y in flat if any(c != e and le[c][y] and le[e][y] for c in S for e in S)),
        AHQ1=all(low(jn(c, e)) for c in S for e in S if c != e and jn(c, e) in flat),
        AHJ1=all(low(y) for y in flat if le[y][J]))

if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        print(p.split('/')[-1], m.get('col'), m.get('flags'), check(m))
