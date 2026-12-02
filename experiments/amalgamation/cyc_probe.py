r"""§34.3z³¹¹ (worker): the 2-cycle of atom landings, in a minimal world (one SAT call per lattice, selector over the
ordered atom pair; every SAT model replayed from the definitions).
Configuration: atoms c != d with lambda(c) = d and lambda(d) = c (both rows land at the other atom); z = c v d.
Base world (always): F monotone (rows of height <= 2 free variables, higher rows = top: WLOG), a(bot) = bot
  (no y != bot with y <= phi(y)), ZT (phi(y) = bot -> h(y) <= 2), h(top) >= 3, c, d in Z.
Flags (extra hypotheses):
  Tb     Tb at rows c and d (F(x, y) not <= x at every high y)
  col    c and d are phi-values (colours)
  Zz     z in Z
  Dp     if z in Z and h(z) = 2: row z lands and lambda(z) not <= z (D_p at the join)
  TbZ    Tb at row z (full Tb, W0's form at a height-2 row of Z)
  ZT2    Tb at row bot is ZT (already); n1: some height-2 element of Z (no-op if Zz)
  colRows every colour row (atom of Z that is a phi-value) lands, with Tb and ColourGain (a colour e != x below lambda(x))
  NF     NoFix (no atom q of Z landing at p outside Z with phi(p) = q)
  CGz    ColourGain at row z (a colour e below lambda(z), e not <= z; z lands)
  PJs    every height-2 element of Z above two atoms lands with D_p (all pair-join rows; PairSelf-like, a sanity mutant)
SAT = the configuration exists with the flags.
  python3 cyc_probe.py corpus... [flags]"""
import sys, itertools, json, collections, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'separation'))
from pysat.solvers import Cadical153
from planted_lat import lattices
FLAGS = ('Tb', 'col', 'Zz', 'Dp', 'TbZ', 'PJs', 'colRows', 'NF', 'CGz')
FL = {a for a in sys.argv[1:] if a in FLAGS}; args = [a for a in sys.argv[1:] if a not in FL]
assert args[0] != 'planted' or len(args) == 6, ('unknown arguments', args)
print(f'cyc_probe flags {sorted(FL)} corpus {args} | per lattice: exists F, c, d | SAT = 2-cycle exists with the flags', flush=True)

def replay(L, F, c, d):
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Z = {y for y in range(n) if phi[y] == bot}
    def desc(x):
        s = [top]
        while F[x][s[-1]] not in s: s.append(F[x][s[-1]])
        return s
    def lam(x): return next((y for y in desc(x) if h[y] <= 2), None)
    hi = [y for y in range(n) if h[y] > 2]; z = L.join[c][d]
    tb = lambda x: all(not le[F[x][y]][x] for y in hi)
    dp = lambda x: lam(x) is not None and not le[lam(x)][x]
    ok = all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n) for y2 in range(n) if le[y][y2])
    ok &= not any(y != bot and le[y][phi[y]] for y in range(n)) and all(h[y] <= 2 for y in Z) and h[top] >= 3
    ok &= h[c] == 1 and h[d] == 1 and c != d and c in Z and d in Z and lam(c) == d and lam(d) == c
    if 'Tb' in FL: ok &= tb(c) and tb(d)
    if 'col' in FL: ok &= any(phi[w] == c for w in range(n)) and any(phi[w] == d for w in range(n))
    if 'Zz' in FL: ok &= z in Z
    if 'Dp' in FL and z in Z and h[z] == 2: ok &= dp(z)
    if 'TbZ' in FL: ok &= tb(z)
    cols = [a for a in range(n) if h[a] == 1 and a in Z and any(phi[w] == a for w in range(n))]
    cg = lambda x: lam(x) is not None and any(le[e][lam(x)] and not le[e][x] for e in cols)
    if 'colRows' in FL: ok &= all(lam(a) is not None and tb(a) and cg(a) for a in cols)
    if 'NF' in FL: ok &= not any(h[q] == 1 and lam(q) is not None and lam(q) not in Z and phi[lam(q)] == q for q in Z)
    if 'CGz' in FL: ok &= cg(z)
    if 'PJs' in FL: ok &= all(dp(m) for m in Z if h[m] == 2 and sum(1 for a in range(n) if h[a] == 1 and le[a][m]) >= 2)
    return ok, dict(z=z, hz=h[z], zInZ=z in Z, lamz=lam(z), descc=desc(c), descd=desc(d))

tot = collections.Counter(); dump = []
for L in lattices(args):
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    if h[top] < 3: continue
    low = [x for x in range(n) if h[x] <= 2]; hi = [y for y in range(n) if h[y] > 2]; h3 = [y for y in range(n) if h[y] == 3]
    atoms = [x for x in range(n) if h[x] == 1]; NJ = h[top]
    S = Cadical153(); V = {}
    def v(*k):
        if k not in V: V[k] = len(V) + 1
        return V[k]
    add = S.add_clause; T = v('T'); add([T])
    def f(x, y, u):                                  # one-hot value F(x,y) = u (this probe: one-hot, unlike uc_probe)
        if h[x] > 2: return T if u == top else -T
        return v('f', x, y, u)
    for x in low:
        for y in range(n):
            ls = [f(x, y, u) for u in range(n)]; add(ls)
            for p, q in itertools.combinations(ls, 2): add([-p, -q])
            for y2 in L.covers_up[y]:
                for u in range(n): add([-f(x, y, u)] + [f(x, y2, w) for w in range(n) if le[u][w]])
            for x2 in L.covers_up[x]:
                for u in range(n): add([-f(x, y, u)] + [f(x2, y, w) for w in range(n) if le[u][w]])
    Z = lambda y: f(bot, y, bot)
    for y in range(n):
        if y != bot:
            for u in range(n):
                if le[y][u]: add([-f(bot, y, u)])              # a(bot) = bot
        if h[y] > 2: add([-Z(y)])                            # ZT
    # descents of rows x (only rows that are used): it(x, j, w) one-hot
    def it(x, j, w): return v('it', x, j, w)
    built = set()
    def build(x):
        if x in built: return
        built.add(x)
        for w in range(n): add([it(x, 0, w)] if w == top else [-it(x, 0, w)])
        for j in range(NJ):
            for w in range(n):
                for u in range(n): add([-it(x, j, w), -f(x, w, u), it(x, j + 1, u)])
            for w, w2 in itertools.combinations(range(n), 2): add([-it(x, j + 1, w), -it(x, j + 1, w2)])
    def lam(x, p):                                   # lambda(x) = p (p low): first low iterate equals p
        k = ('lam', x, p)
        if k not in V:
            build(x); w = v(*k); ts = []
            for j in range(1, NJ + 1):
                t = v('lt', x, j, p); ts.append(t); add([-t, it(x, j, p)]); add([-t] + [it(x, j - 1, q) for q in hi])
                for q in hi: add([t, -it(x, j, p), -it(x, j - 1, q)])
                add([-t, w])
            add([-w] + ts)
        return V[k]
    def lands(x): return [lam(x, p) for p in low]
    sel = []
    for c, d in itertools.permutations(atoms, 2):
        if c > d: continue
        s = v('sel', c, d); sel.append(s); z = L.join[c][d]
        add([-s, Z(c)]); add([-s, Z(d)]); add([-s, lam(c, d)]); add([-s, lam(d, c)])
        if 'Tb' in FL:
            for x in (c, d):
                for y in hi:
                    for u in range(n):
                        if le[u][x]: add([-s, -f(x, y, u)])
        if 'col' in FL:
            for x in (c, d): add([-s] + [f(bot, w, x) for w in range(n)])
        if 'Zz' in FL: add([-s, Z(z)])
        if 'Dp' in FL and h[z] == 2:
            add([-s, -Z(z)] + lands(z))
            for p in low:
                if le[p][z]: add([-s, -Z(z), -lam(z, p)])
        if 'TbZ' in FL:
            for y in hi:
                for u in range(n):
                    if le[u][z]: add([-s, -f(z, y, u)])
    col = {}
    for a in atoms:
        col[a] = v('col', a); ws = [f(bot, w, a) for w in range(n)]
        add([-col[a], Z(a)]); add([-col[a]] + ws); [add([col[a], -Z(a), -w]) for w in ws]
    def KK(x, e):                                    # colour e below lambda(x)
        k = ('K', x, e)
        if k not in V:
            w = v(*k); ps = [lam(x, p) for p in low if le[e][p]]; add([-w, col[e]]); add([-w] + ps)
            for p_ in ps: add([w, -col[e], -p_])
        return V[k]
    if 'colRows' in FL:
        for a in atoms:
            add([-col[a]] + lands(a))
            for y in hi:
                for u in range(n):
                    if le[u][a]: add([-col[a], -f(a, y, u)])
            add([-col[a]] + [KK(a, e) for e in atoms if e != a])
    if 'NF' in FL:
        for q in atoms:
            for p in low: add([-Z(q), -lam(q, p), Z(p), -f(bot, p, q)])
    if 'CGz' in FL:
        for c, d in itertools.combinations(atoms, 2):
            z = L.join[c][d]; add([-v('sel', c, d)] + lands(z)); add([-v('sel', c, d)] + [KK(z, e) for e in atoms if not le[e][z]])
    if 'PJs' in FL:
        for m in low:
            if h[m] == 2 and sum(1 for a in atoms if le[a][m]) >= 2:
                add([-Z(m)] + lands(m))
                for p in low:
                    if le[p][m]: add([-Z(m), -lam(m, p)])
    add(sel)
    if S.solve():
        M = set(l for l in S.get_model() if l > 0)
        F = [[(next(u for u in range(n) if V[('f', x, y, u)] in M) if h[x] <= 2 else top) for y in range(n)] for x in range(n)]
        c, d = next((c, d) for (k, c, d) in [kk for kk in V if kk[0] == 'sel'] if V[('sel', c, d)] in M)
        ok, info = replay(L, F, c, d); assert ok, ('SAT/replay mismatch', info)
        tot['SAT'] += 1; dump.append(dict(sets=L.S, F=F, c=c, d=d, info=repr(info)))
        print(f'  n={n} H={L.height}: SAT c={c} d={d} {info}', flush=True)
    else:
        tot['UNSAT'] += 1; print(f'  n={n} H={L.height}: UNSAT', flush=True)
    S.delete()
print('TOTAL', sorted(FL), args, dict(tot))
if dump: json.dump(dump, open(f'cyc_{"_".join(args)}_{"_".join(sorted(FL)) or "base"}.json', 'w'))
