"""§34.3z⁴⁰¹ vrf401.py: worker brute force (own code, subset order on the masks) for the hub/bridge/cover claims of
brief run 58: u = F(⊥,⊤), F(u,⊤), a(⊥), b(⊤), rows q < lam_q of height 2, greatest successor-closed set, cycles above
each atom (CycCover), HT at ⊥ (HT_0 = no high B with F(⊥,B) <= ⊥). part2: full rows in R_1 (TopBandA), HB (JTMUB),
HO and JDu (JDO), J over the greatest successor-closed set.
usage: python3 vrf401.py FILE.json ...   |   python3 vrf401.py part2 FILE.json ..."""
import json, sys
def part1(fn):
    m = json.load(open(fn)); S = m['sets']; F = m['F']; n = len(S); k = 2
    le = [[(S[x] & S[y]) == S[x] for y in range(n)] for x in range(n)]
    h = [0] * n
    for x in sorted(range(n), key=lambda x: bin(S[x]).count('1')): h[x] = max([h[y] + 1 for y in range(n) if y != x and le[y][x]] or [0])
    bot = next(x for x in range(n) if all(le[x][y] for y in range(n))); top = next(x for x in range(n) if all(le[y][x] for y in range(n)))
    def a(x):
        u = top
        while F[x][u] != u: u = F[x][u]
        return u
    def b(y):
        u = bot
        while F[u][y] != u: u = F[u][y]
        return u
    def lam(q):
        d = top
        for _ in range(n + 2):
            if h[d] <= k + 1: return d
            d = F[q][d]
        return None
    rows = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    def core(V):
        V = set(V)
        while True:
            T = {c for c in V if any(e in V for e in E[c])}
            if T == V: return sorted(V)
            V = T
    u = F[bot][top]
    hi = [y for y in range(n) if h[y] >= k + 2]
    HT0 = all(F[bot][y] != bot for y in hi)
    HU = [all(not le[F[s][y]][s] for s in range(n) if h[s] <= j for y in hi if le[s][y]) for j in (0, 1)]
    above = {x: core([q for q in rows if le[x][q]]) for x in range(n) if h[x] == 1}
    bridges = [r for r in range(n) if F[bot][r] == bot and F[r][top] == top]
    print(fn.split('/')[-1], f'n={n} HT0={HT0} HU0,1={HU} u={u} h(u)={h[u]} F(u,top)={F[u][top]} top={top} a(bot)={a(bot)} b(top)={b(top)} '
          f'core={core(rows)} cycles above atoms={ {x: c for x, c in above.items() if c} } bridges={bridges}')

# ---- part 2: TopBandA, JTMUB (HB), JDO (HO, JDu) on one model with its cycle set (greatest successor-closed set) ----
def part2(fn):
    m = json.load(open(fn)); S = m['sets']; F = m['F']; n = len(S); k = 2
    le = [[(S[x] & S[y]) == S[x] for y in range(n)] for x in range(n)]
    h = [0] * n
    for x in sorted(range(n), key=lambda x: bin(S[x]).count('1')): h[x] = max([h[y] + 1 for y in range(n) if y != x and le[y][x]] or [0])
    bot = next(x for x in range(n) if all(le[x][y] for y in range(n))); top = next(x for x in range(n) if all(le[y][x] for y in range(n)))
    meet = lambda x, y: max((z for z in range(n) if le[z][x] and le[z][y]), key=lambda z: h[z])
    join = lambda x, y: min((z for z in range(n) if le[x][z] and le[y][z]), key=lambda z: h[z])
    def a(x):
        u = top
        while F[x][u] != u: u = F[x][u]
        return u
    def b(y):
        u = bot
        while F[u][y] != u: u = F[u][y]
        return u
    R = [{w for w in range(n) if le[w][bot]}]
    for _ in range(3):
        D = R[-1]; g = D | {a(x) for x in D} | {y for y in range(n) if b(y) in D}
        R.append({w for w in range(n) if any(le[w][z] for z in g)})
    def lam(q):
        d = top
        for _ in range(n + 2):
            if h[d] <= k + 1: return d
            d = F[q][d]
    rows = [q for q in range(n) if h[q] == k and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    V = set(rows)
    while True:
        T = {c for c in V if any(e in V for e in E[c])}
        if T == V: break
        V = T
    J = bot
    for q in V: J = join(J, lam(q))
    u = F[bot][top]; hi = [y for y in range(n) if h[y] >= k + 2]
    pre = lambda t, T: le[F[t][T]][T]
    edges = [(c, e) for c in V for e in E[c] if e in V]
    fullR1 = [r for r in R[1] if F[r][top] == top]
    HB = all(meet(e, F[bot][T]) != bot for c, e in edges for T in range(n) if pre(bot, T) and le[join(lam(c), lam(e))][T])
    tme = [(c, e, t) for c, e in edges for t in range(n) if h[t] == 1 and le[t][meet(meet(c, e), u)]]
    HO = all(le[e][join(F[t][T], t)] for c, e, t in tme for T in range(n) if pre(t, T) and le[join(lam(c), lam(e))][T])
    tr = sorted({t for _, _, t in tme})
    Tj = min((T for T in range(n) if le[J][T] and all(pre(t, T) for t in tr)), key=lambda T: h[T])
    JDu = True
    for t in tr:
        d = Tj
        for _ in range(n + 2):
            if h[d] >= k + 2 and le[t][d] and le[F[t][d]][t]: JDu = False
            d = F[t][d]
    print(fn.split('/')[-1], f'S={sorted(V)} J={J} top={top} full rows in R_1={fullR1} edges={len(edges)} trace atoms={tr} HB={HB} HO={HO} T_joint={Tj} JDu={JDu}')
if __name__ == '__main__':
    args = sys.argv[1:]
    if args and args[0] == 'part2':
        for fn in args[1:]: part2(fn)
    else:
        for fn in args: part1(fn)
