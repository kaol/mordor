"""§316: independent check of brief run 27's one-defect counterexamples (definitions only).
One-defect world: a(bot) = bot, ZT, n1, h(top) >= 3, every row of Z lands, NoFix, Tb at every row of Z and ColourGain at
every landing row of Z, except at most ONE row of Z (a pair-join) where Tb or ColourGain fails."""
import json, sys, itertools
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import tight_probe as tp
ss = tp.ss
for fn in sys.argv[1:]:
    d = json.load(open(fn)); d = d[0] if isinstance(d, list) else d
    F = json.loads(d['F']) if isinstance(d['F'], str) else d['F']; L = ss.Lat(d['sets']); n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Z = [y for y in range(n) if phi[y] == bot]; Zs = set(Z)
    def desc(x):
        s = [top]
        while F[x][s[-1]] not in s: s.append(F[x][s[-1]])
        return s
    def li(x): return next((j for j, y in enumerate(desc(x)) if h[y] <= 2), None)
    def lam(x): j = li(x); return None if j is None else desc(x)[j]
    hi = [y for y in range(n) if h[y] > 2]
    cols = [a for a in Z if h[a] == 1 and any(phi[w] == a for w in range(n))]
    PJ = {m for m in Z if h[m] == 2 and sum(le[c][m] for c in cols) >= 2}
    tb = lambda x: all(not le[F[x][y]][x] for y in hi)
    cg = lambda x: lam(x) is not None and any(le[e][lam(x)] and not le[e][x] for e in cols)
    mono = all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n) for y2 in range(n) if le[y][y2])
    base = mono and not any(y != bot and le[y][phi[y]] for y in range(n)) and all(h[z] <= 2 for z in Z) and any(h[z] == 2 for z in Z) and h[top] >= 3
    base &= all(lam(z) is not None for z in Z)
    base &= not any(h[q] == 1 and lam(q) not in Zs and phi[lam(q)] == q for q in Z)
    defect = [x for x in Z if x != bot and not (tb(x) and cg(x))]
    pinned = base and len(defect) <= 1 and all(x in PJ for x in defect)
    K = {c: {e for e in cols if le[e][lam(c)]} for c in cols}
    bad = [(c, e) for c, e in itertools.combinations(cols, 2) if not (K[c] & K[e])]
    dp = lambda x: not le[lam(x)][x]
    viol = [m for m in Z if h[m] == 2 and not dp(m)]
    # DD
    joins = [L.join[c][e] for c, e in bad if h[L.join[c][e]] == 2 and L.join[c][e] in Zs]
    plsl = [lam(c0) for c0 in cols if lam(c0) in Zs and h[lam(c0)] == 2 and le[c0][lam(c0)]
            and all(le[c0][lam(t)] for t in cols if t != c0 and le[t][lam(c0)] and any(phi[X] == t for X in hi))]
    dd = (not bad) or any(not dp(m) for m in set(joins) | set(plsl))
    # 2-cycles, frontiers, sinks
    cyc2 = [(c, e) for c, e in itertools.combinations(cols, 2) if lam(c) == e and lam(e) == c]
    def fr(c, e):
        u, w = desc(c)[:li(c) + 1], desc(e)[:li(e) + 1]; out = {lam(c), lam(e)}
        for j in range(1, len(u)):
            for k in range(1, len(w)):
                x = L.meet[u[j]][w[k]]
                if h[x] <= 2 and h[L.meet[u[j-1]][w[k]]] > 2 and h[L.meet[u[j]][w[k-1]]] > 2: out.add(x)
        return out
    print(f"{fn.split('/')[-1]:34s} |L| {n} H {L.height}: pinned-world {pinned} defect-rows {defect} viol {viol} bad {bad} DD-holds {dd}")
    for c, e in cyc2:
        j = L.join[c][e]
        print(f"     2-cycle ({c},{e}): join {j} h{h[j]} inZ {j in Zs}; frontier {sorted(fr(c, e))} clean {all(dp(x) for x in fr(c, e) if x in PJ)}")
