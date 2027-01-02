"""§34.3z⁴²⁹ worker's brute force for the TopCore ablations (vrf405.load; distributive corpus):
simple cycle S (successor = the unique S-row below lam_c with a different line, checked to be a permutation),
J_C = join of lines, HU0, HT at trace atoms (XT), HT at edge atoms (XE), TopCore = some flat z with F(a(z), top) = top."""
import json, sys
sys.path.insert(0, '.')
from vrf405 import load
def check(m):
    L = load(m); F, le, h, n, bot, top = L['F'], L['le'], L['h'], L['n'], L['bot'], L['top']
    def jn(x, y):
        ub = [z for z in range(n) if le[x][z] and le[y][z]]; return next(z for z in ub if all(le[z][w] for w in ub))
    def mt(x, y):
        lb = [z for z in range(n) if le[z][x] and le[z][y]]; return next(z for z in lb if all(le[w][z] for w in lb))
    def lam(q):
        w = top
        while h[w] > 3: w = F[q][w]
        return w
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    S = m['S']; lm = {c: lam(c) for c in S}
    succ = {c: [e for e in S if e != c and le[e][lm[c]] and lm[e] != lm[c]] for c in S}
    simple = all(len(v) == 1 for v in succ.values()) and len({v[0] for v in succ.values()}) == len(S)
    J = bot
    for c in S: J = jn(J, lm[c])
    HT = lambda s: all(not le[F[s][B]][s] for B in range(n) if h[B] >= 4 and le[s][B])
    trace = {t for t in range(n) if h[t] == 1 and any(le[t][c] for c in S)}
    edge = {mt(c, succ[c][0]) for c in S} if simple else set()
    flat = [z for z in range(n) if le[z][a(bot)] or F[bot][z] == bot]
    return dict(simple=simple, N=len(S), Jtop=J == top, HU0=HT(bot), HU1=all(HT(s) for s in range(n) if h[s] <= 1),
                XT=all(HT(t) for t in trace), XE=all(HT(t) for t in edge), edge_atoms_are_atoms=all(h[t] == 1 for t in edge),
                TopCore=any(F[a(z)][top] == top for z in flat), aBot=a(bot) == bot)
if __name__ == "__main__":
  for p in sys.argv[1:]:
    m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
    print(p, check(m))
