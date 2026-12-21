"""§34.3z³⁸¹ vrf381.py: brute-force replay, independent of cc24/ej381. For each simple cycle (vrf380w enumeration):
  all-bare?, meet of its rows (h), atoms below the meet (cycle above an atom?), and per edge c->e the target pins
  (atom a, B with lam_e <= B <= J, h B >= k+2, a <= B, F(a,B) <= a) and hinge pins (target pins with F(bot,B) = a), side pins (λ_c <= B or λ_e <= B), hinge-side pins (side,
  F(⊥,w) = a <= λ_c ⊓ λ_e).
usage: python3 vrf381.py FILE.json ..."""
import json, sys, itertools
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
def check(m):
    k = m['k']; F = m['F']; L = ss.Lat(m['sets']); n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join; mt = L.meet
    bot = [x for x in range(n) if h[x] == 0][0]
    def lam(q):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[q][u]
    rows = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    bridge = [r for r in range(n) if F[bot][r] == bot and F[r][top] == top]
    bare = lambda c, e: not any(le[r][jn[lam(c)][lam(e)]] for r in bridge)
    atoms = [a for a in range(n) if h[a] == 1]
    cyc = set()
    def dfs(p):
        for e in E[p[-1]]:
            if e == p[0] and len(p) >= 2: cyc.add(tuple(p))
            elif e not in p and e > p[0]: dfs(p + [e])
    for s in rows: dfs([s])
    out = []
    for cy in sorted(cyc):
        ed = list(zip(cy, cy[1:] + cy[:1])); ab = all(bare(c, e) for c, e in ed)
        mm = top
        for q in cy: mm = mt[mm][q]
        tp = {}; hp = {}; hs = []; sp = []
        for c, e in ed:
            J = jn[lam(c)][lam(e)]
            T = [(a, B) for B in range(n) if le[lam(e)][B] and le[B][J] and h[B] >= k + 2 for a in atoms if le[a][B] and le[F[a][B]][a]]
            tp[(c, e)] = T; hp[(c, e)] = [(a, B) for a, B in T if F[bot][B] == a]
            hs.append(any(h[w] >= k + 2 and (le[lam(e)][w] or le[lam(c)][w]) and le[w][J] and h[F[bot][w]] == 1
                          and le[F[bot][w]][lam(e)] and le[F[bot][w]][lam(c)] and le[F[F[bot][w]][w]][F[bot][w]] for w in range(n)))
            sp.append(any(h[B] >= k + 2 and (le[lam(e)][B] or le[lam(c)][B]) and le[B][J] and le[a][B] and le[F[a][B]][a]
                          for B in range(n) for a in atoms))
        out.append(dict(cycle=cy, allbare=ab, meet_h=h[mm], atoms_below_meet=[a for a in atoms if le[a][mm]],
                        targetpin=any(tp.values()), hingepin=any(hp.values()), sidepin=any(sp), hingeside=any(hs)))
    return out
for f in sys.argv[1:]:
    ms = json.load(open(f)); ms = ms if isinstance(ms, list) else [ms]
    for m in ms:
      for r in check(m): print(f.split('/')[-1][:50], r)
