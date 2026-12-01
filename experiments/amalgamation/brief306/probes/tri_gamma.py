"""Brief run 31, second formulation (closure form).  Uses two paper lemmas proved in brief.md sec. 3:
  FreeRow : in NoTriangle's minimal world each colour row's landing ranges independently over Lam(phi);
  GammaLand: for p of height 2, p is in Lam(phi) iff p = Gamma(p) := gfp(y -> phi(y) v p), i.e. iff
             NO y with y not<= p satisfies y <= phi(y) v p   (Gamma is a closure operator).
Statement tested (TriGamma, the sharpened NoTriangle-min): there are no atoms x, y, z whose pairwise joins
p1 = x v y, p2 = x v z, p3 = y v z are distinct, of height 2, and Gamma-closed.   (Colours, Z, n1, pair-join,
a(bot) = bot and landing of other rows are NOT assumed; flags add them back.)
Encoding: phi as principal down-sets D[y][u] <-> u <= phi(y) (monotone, join-closed);  closedness of p:
clauses  -sel | -D[y][u]  for every y not<= p and u with y <= u v p.
Hypothesis flags:  ZT (default: phi(w) != bot for every w of height >= 3), ZTJ (only for w >= J = x v y v z),
  ZTJ1 (only at w = J), ZTP (only for w >= some p_k), ZTP1 (only for w >= p1 = x v y), noZT (none), ZTnJ (only for high w NOT >= J);
  col (x, y, z colours: atoms of Z that are phi-values), inZ (p1, p2, p3 in Z), A (a(bot) = bot).
Modes (per lattice EXISTS phi; SAT = counterexample / mutant model):
  tri   : TriGamma fails
  path  : MUTANT: atoms x, y, z, w distinct; x v y, x v z, y v w distinct, height 2, closed, no common atom
          (one of the three pairwise meetings dropped: the nearest relative)
  hint  : two closed height-2 elements with no common atom (hint-min fails, refuted relative on file)
usage: python3 tri_gamma.py MODE [flags] corpus... [maxn N] [out FILE]"""
import sys, itertools, json, time
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from pysat.solvers import Cadical153
from planted_lat import lattices

MODE = sys.argv[1]
KN = ('ZTJ', 'ZTJ1', 'ZTP', 'ZTP1', 'noZT', 'ZTnJ', 'col', 'inZ', 'A')
FLAGS = {a for a in sys.argv[2:] if a in KN}
args = [a for a in sys.argv[2:] if a not in FLAGS]
MAXN = None; OUT = None
if 'maxn' in args: k = args.index('maxn'); MAXN = int(args[k + 1]); args = args[:k] + args[k + 2:]
if 'out' in args: k = args.index('out'); OUT = args[k + 1]; args = args[:k] + args[k + 2:]
ZTK = next((f for f in ('ZTJ', 'ZTJ1', 'ZTP', 'ZTP1', 'noZT', 'ZTnJ') if f in FLAGS), 'ZT')
MEAN = {'tri': 'atoms x,y,z with x v y, x v z, y v z distinct, height 2 and Gamma-closed (TriGamma fails)',
        'path': 'MUTANT path: x v y, x v z, y v w (x,y,z,w distinct) distinct, height 2, closed, no common atom',
        'hint': 'two Gamma-closed height-2 elements with no common atom (hint-min fails)'}[MODE]
print(f'tri_gamma {MODE} | quantifier: per lattice EXISTS phi | SAT = {MEAN} | ZT form {ZTK} | extra {sorted(FLAGS - set(("ZTJ","ZTJ1","ZTP","ZTP1","noZT","ZTnJ"))) or "none"} | corpus {args} maxn {MAXN}', flush=True)

def gamma(L, phi, p):
    y = L.top
    while True:
        y2 = L.join[phi[y]][p]
        if y2 == y: return y
        y = y2

def run(L):
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    if h[top] < 3: return None
    hi = [y for y in range(n) if h[y] > 2]; atoms = [y for y in range(n) if h[y] == 1]
    J2 = L.join
    confs = []
    if MODE == 'tri':
        for x, y, z in itertools.combinations(atoms, 3):
            ps = (J2[x][y], J2[x][z], J2[y][z])
            if len(set(ps)) == 3 and all(h[p] == 2 for p in ps): confs.append(((x, y, z), ps))
    elif MODE == 'path':
        for x, y in itertools.permutations(atoms, 2):
            if x > y: continue
            for z in atoms:
                for w in atoms:
                    if len({x, y, z, w}) < 4: continue
                    ps = (J2[x][y], J2[x][z], J2[y][w])
                    if len(set(ps)) == 3 and all(h[p] == 2 for p in ps) and not any(all(le[a][p] for p in ps) for a in atoms):
                        confs.append(((x, y, z, w), ps))
    elif MODE == 'hint':
        h2 = [p for p in range(n) if h[p] == 2]
        for p, q in itertools.combinations(h2, 2):
            if L.meet[p][q] == bot: confs.append(((), (p, q)))
    if not confs: return ('noroom', 0)
    S = Cadical153(); V = {}
    def v(*k):
        if k not in V: V[k] = len(V) + 1
        return V[k]
    add = S.add_clause; D = lambda y, u: v('D', y, u)
    for y in range(n):
        add([D(y, bot)])
        for u in range(n):
            for w in L.covers_dn[u]: add([-D(y, u), D(y, w)])
            for y2 in L.covers_up[y]: add([-D(y, u), D(y2, u)])
        for u, w in itertools.combinations(range(n), 2):
            if not le[u][w] and not le[w][u]: add([-D(y, u), -D(y, w), D(y, J2[u][w])])
    if 'A' in FLAGS:
        for y in range(n):
            if y != bot: add([-D(y, y)])
    def nz(w): return [D(w, a) for a in atoms]         # phi(w) != bot
    if ZTK == 'ZT':
        for w in hi: add(nz(w))
    zv = {}
    def Z(y):
        if y not in zv:
            zv[y] = v('Z', y)
            for a in atoms: add([-zv[y], -D(y, a)])
            add([zv[y]] + [D(y, a) for a in atoms])
        return zv[y]
    def colour(c):
        k = ('col', c)
        if k not in V:
            cv = v(*k); add([-cv, Z(c)]); eqs = []
            for w in range(n):
                e = v('eq', w, c); eqs.append(e); add([-e, D(w, c)])
                for u in L.covers_up[c]: add([-e, -D(w, u)])
            add([-cv] + eqs)
        return V[k]
    sels = []
    for ats, ps in confs:
        s = v('sel', ats, ps); sels.append(s)
        for p in ps:
            for y in range(n):
                if le[y][p]: continue
                for u in range(n):
                    if le[y][J2[u][p]]: add([-s, -D(y, u)])
            if 'inZ' in FLAGS: add([-s, Z(p)])
        if 'col' in FLAGS:
            for a in ats: add([-s, colour(a)])
        if MODE == 'tri':
            Jx = J2[ps[0]][ps[1]]
            for w in hi:
                need = {'ZTJ': le[Jx][w], 'ZTJ1': w == Jx, 'ZTP': any(le[p][w] for p in ps), 'ZTP1': le[ps[0]][w], 'ZTnJ': not le[Jx][w]}.get(ZTK, False)
                if need: add([-s] + nz(w))
        elif ZTK != 'ZT' and ZTK != 'noZT':
            raise SystemExit('restricted ZT only in mode tri')
    add(sels)
    t0 = time.time(); res = S.solve(); dt = time.time() - t0
    if not res: S.delete(); return (False, dt, len(confs))
    M = set(l for l in S.get_model() if l > 0)
    phi = []
    for y in range(n):
        ds = [u for u in range(n) if V[('D', y, u)] in M]
        mx = [u for u in ds if all(le[w][u] for w in ds)]; assert len(mx) == 1; phi.append(mx[0])
    ats, ps = next((a, p) for a, p in confs if V[('sel', a, p)] in M)
    S.delete()
    # replay from the definitions
    for y in range(n):
        for y2 in L.covers_up[y]: assert le[phi[y]][phi[y2]], 'phi not monotone'
    for p in ps:
        assert gamma(L, phi, p) == p, 'not closed'
        # landing check: row G = phi v p, descent from top, first element of height <= 2 is p
        z = top; seen = []
        while h[z] > 2 and z not in seen: seen.append(z); z = J2[phi[z]][p]
        assert z == p, 'landing mismatch'
    Jx = J2[ps[0]][ps[1]] if MODE != 'hint' else None
    bad = [w for w in hi if phi[w] == bot]
    if ZTK == 'ZT': assert not bad
    if ZTK == 'ZTJ': assert not [w for w in bad if le[Jx][w]]
    if 'col' in FLAGS:
        for a in ats: assert phi[a] == bot and any(phi[w] == a for w in range(n))
    if 'inZ' in FLAGS: assert all(phi[p] == bot for p in ps)
    g = top
    while phi[g] != g: g = phi[g]
    return (True, dt, len(confs), dict(phi=phi, ats=list(ats), ps=list(ps), J=Jx, abot=g, zt_fail=bad,
                                       hJ=(h[Jx] if Jx is not None else None)))

tot = {'SAT': 0, 'UNSAT': 0, 'noroom': 0}; dump = []
for i, L in enumerate(lattices(args)):
    if MAXN is not None and L.n > MAXN: continue
    w = max(sum(1 for j in range(L.n) if L.rank[j] == r) for r in range(L.height + 1))
    r = run(L)
    if r is None: continue
    if r[0] == 'noroom':
        tot['noroom'] += 1; print(f'  [{i}] n={L.n} H={L.height} w={w}: no room (no configuration in the lattice)', flush=True); continue
    if r[0]:
        tot['SAT'] += 1; info = r[3]; dump.append(dict(sets=L.S, n=L.n, H=L.height, width=w, **info))
        print(f'  [{i}] n={L.n} H={L.height} w={w} confs={r[2]}: SAT ({r[1]:.1f}s) atoms {info["ats"]} ps {info["ps"]} J {info["J"]} h(J) {info["hJ"]} a(bot) {info["abot"]} ZT-fails {info["zt_fail"]}', flush=True)
    else:
        tot['UNSAT'] += 1; print(f'  [{i}] n={L.n} H={L.height} w={w} confs={r[2]}: UNSAT ({r[1]:.1f}s)', flush=True)
print(MODE, ZTK, sorted(FLAGS), args, tot, flush=True)
if dump:
    fn = OUT or f'trig_{MODE}_{"_".join(sorted(FLAGS)) or "ZT"}_{"_".join(args)}.json'
    json.dump(dump, open(fn, 'w')); print('saved', fn)
