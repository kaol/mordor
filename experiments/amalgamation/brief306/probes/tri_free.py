"""Brief run 31 (briefer's encoding, written from the statement, not from cgall_probe.py).

REDUCTION (FreeRow, paper, proof in brief.md sec. 3): in NoTriangle's minimal world the colour rows carry no constraint
except G := F(c, .) monotone and G >= phi (Tb, ColourGain, NoFix dropped; rows of height >= 2 may be top).  A row
G >= phi lands at p iff there is a decreasing chain  top = a_0 >= a_1 >= ... >= a_J  of HIGH elements (height > 2) with
phi(a_j) <= a_{j+1}, and phi(a_J) <= p <= a_J, p low (height <= 2).  (=>: the descent of G.  <=: G(y) = phi(y) v
V{a_{j+1} : a_j <= y} realises the chain.)  So the landing of each colour row ranges INDEPENDENTLY over
    Lam(phi) = { p low : some phi-chain from top through high elements ends at u with phi(u) <= p <= u }.
This tester therefore encodes only phi (as principal down-sets D[y][u] <-> u <= phi(y), monotone, join-closed) and one
chain per landing.  J = h(top) - 3 steps (stalls allowed).

World (default = NoTriangle-min): a(bot) = bot (no y != bot with y <= phi(y)); ZT (phi(y) != bot for every high y);
colours = atoms c with phi(c) = bot and c = phi(w) for some w; K(p) = colours below p.
Flags drop hypotheses:  noA (a(bot)=bot), noZT, noCol (K(p) = atoms of Z below p), noZ (K(p) = all atoms below p).
n1 / pair-join are implied by a triangle in Z (see report).
Modes (per lattice: EXISTS phi and chains; SAT = counterexample / mutant model):
  tri    : three landings with K pairwise meeting and no common member        (NoTriangle-min FAILS)
  path   : MUTANT: K1^K2 != {}, K1^K3 != {}, K1^K2^K3 = {}   (one pairwise meeting dropped)
  nouniv : MUTANT (reduced UnivCol, the refuted relative): for every colour d some landing avoids d (one chain per atom)
  hint   : two landings with no common member                                  (hint-min FAILS)
  vac    : the world alone (some colour, some pair-join in Z)                  (vacuity)
usage: python3 tri_free.py MODE [flags] corpus...  [maxn N]
"""
import sys, itertools, json, time
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from pysat.solvers import Cadical153
from planted_lat import lattices

MODE = sys.argv[1]
FLAGS = {a for a in sys.argv[2:] if a in ('noA', 'noZT', 'noCol', 'noZ', 'k3')}
args = [a for a in sys.argv[2:] if a not in FLAGS]
MAXN = None
if 'maxn' in args:
    k = args.index('maxn'); MAXN = int(args[k + 1]); args = args[:k] + args[k + 2:]
OUT = None
if 'out' in args:
    k = args.index('out'); OUT = args[k + 1]; args = args[:k] + args[k + 2:]
MEAN = {'tri': 'three colour-row landings whose colour sets K pairwise meet with no common member (NoTriangle-min fails)',
        'path': 'MUTANT path: K1^K2, K1^K3 nonempty, K1^K2^K3 empty',
        'nouniv': 'MUTANT nouniv: no colour lies below every landing (one chain per atom)',
        'hint': 'two landings with disjoint colour sets (hint-min fails)',
        'vac': 'world alone: a colour and a pair-join in Z exist'}[MODE]
print(f'tri_free {MODE} | quantifier: per lattice EXISTS phi + chains | SAT = {MEAN} | dropped: {sorted(FLAGS) or "none"} | corpus {args} maxn {MAXN}', flush=True)


def run(L):
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    H = h[top]
    if H < 3: return None
    hi = [y for y in range(n) if h[y] > 2]; low = [y for y in range(n) if h[y] <= 2]; atoms = [y for y in range(n) if h[y] == 1]
    J = max(0, H - 3)
    S = Cadical153(); V = {}
    def v(*k):
        if k not in V: V[k] = len(V) + 1
        return V[k]
    add = S.add_clause
    D = lambda y, u: v('D', y, u)
    for y in range(n):
        add([D(y, bot)])
        for u in range(n):
            for w in L.covers_dn[u]: add([-D(y, u), D(y, w)])
            for y2 in L.covers_up[y]: add([-D(y, u), D(y2, u)])
        for u, w in itertools.combinations(range(n), 2):
            if not le[u][w] and not le[w][u]: add([-D(y, u), -D(y, w), D(y, L.join[u][w])])
    if 'noA' not in FLAGS:
        for y in range(n):
            if y != bot: add([-D(y, y)])
    zv = {}
    for y in range(n):
        zv[y] = v('Z', y)
        for a in atoms: add([-zv[y], -D(y, a)])
        add([zv[y]] + [D(y, a) for a in atoms])
    if 'noZT' not in FLAGS:
        for y in hi: add([-zv[y]])
    col = {}
    for c in atoms:
        col[c] = v('col', c)
        if 'noZ' in FLAGS: add([col[c]]); continue
        add([-col[c], zv[c]])
        if 'noCol' in FLAGS: add([-zv[c], col[c]]); continue
        eqs = []
        for w in range(n):
            e = v('eq', w, c); eqs.append(e)
            add([-e, D(w, c)])
            for u in L.covers_up[c]: add([-e, -D(w, u)])
            add([e, -D(w, c)] + [D(w, u) for u in L.covers_up[c]])
        add([-col[c]] + eqs)
        for e in eqs: add([-zv[c], -e, col[c]])
    nch = [0]
    def chain():
        k = nch[0]; nch[0] += 1
        X = lambda j, u: v('X', k, j, u); E = lambda j, w: v('E', k, j, w); P = lambda p: v('P', k, p)
        for j in range(J + 1):
            add([X(j, u) for u in hi])
            for u, u2 in itertools.combinations(hi, 2): add([-X(j, u), -X(j, u2)])
        add([X(0, top)])
        for j in range(J + 1):
            for u in hi:
                for w in range(n): add([-X(j, u), -D(u, w), E(j, w)])
            if j < J:
                for u in hi:
                    for u2 in hi:
                        if not le[u2][u]: add([-X(j, u), -X(j + 1, u2)])
                for w in range(n):
                    for u2 in hi:
                        if not le[w][u2]: add([-E(j, w), -X(j + 1, u2)])
        add([P(p) for p in low])
        for p, p2 in itertools.combinations(low, 2): add([-P(p), -P(p2)])
        for p in low:
            for u in hi:
                if not le[p][u]: add([-P(p), -X(J, u)])
            for w in range(n):
                if not le[w][p]: add([-P(p), -E(J, w)])
        rb = {}
        for d in atoms:                                   # rb[d] <-> d <= landing
            rb[d] = v('rb', k, d); ls = [P(p) for p in low if le[d][p]]
            add([-rb[d]] + ls)
            for l in ls: add([-l, rb[d]])
        return dict(k=k, P=P, X=X, rb=rb)
    def meet(cs):                                         # some colour below every landing of cs
        ws = []
        for d in atoms:
            w = v('mt', tuple(c['k'] for c in cs), d); ws.append(w)
            add([-w, col[d]])
            for c in cs: add([-w, c['rb'][d]])
        return ws
    def nocommon(cs):
        for d in atoms: add([-col[d]] + [-c['rb'][d] for c in cs])
    chs = []
    if MODE in ('tri', 'path'):
        chs = [chain() for _ in range(3)]
        add(meet([chs[0], chs[1]])); add(meet([chs[0], chs[2]]))
        if MODE == 'tri': add(meet([chs[1], chs[2]]))
        nocommon(chs)
    elif MODE == 'hint':
        chs = [chain() for _ in range(2)]; nocommon(chs); add([col[d] for d in atoms])
    elif MODE == 'nouniv':
        add([col[d] for d in atoms])
        for d in atoms:
            c = chain(); chs.append(c); add([-col[d], -c['rb'][d]])
    if 'noZ' not in FLAGS or MODE == 'vac':       # world: some pair-join in Z (n1 follows)
        pjs = []
        for m in low:
            if h[m] != 2: continue
            for c1, c2 in itertools.combinations([a for a in atoms if le[a][m]], 2):
                t = v('pj', m, c1, c2); pjs.append(t); add([-t, zv[m]]); add([-t, col[c1]]); add([-t, col[c2]])
        add(pjs)
    t0 = time.time(); res = S.solve(); dt = time.time() - t0
    if not res:
        S.delete(); return False, dt, None
    M = set(l for l in S.get_model() if l > 0)
    phi = []
    for y in range(n):
        ds = [u for u in range(n) if V[('D', y, u)] in M]
        mx = [u for u in ds if all(le[w][u] for w in ds)]; assert len(mx) == 1, 'D not principal'; phi.append(mx[0])
    chains = []
    for c in chs:
        xs = [next(u for u in hi if V[('X', c['k'], j, u)] in M) for j in range(J + 1)]
        p = next(q for q in low if V[('P', c['k'], q)] in M); chains.append((xs, p))
    S.delete()
    rep = replay(L, phi, chains)
    return True, dt, rep

def replay(L, phi, chains):
    """Rebuild every colour row from its chain (G = phi v ...), simulate descents, check the world and the mode."""
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    J = L.join
    for y in range(n):
        for y2 in L.covers_up[y]: assert le[phi[y]][phi[y2]], 'phi not monotone'
    # a(bot) = gfp phi
    g = top
    while phi[g] != g: g = phi[g]
    if 'noA' not in FLAGS: assert g == bot, 'a(bot) != bot'
    Zs = [y for y in range(n) if phi[y] == bot]
    if 'noZT' not in FLAGS: assert all(h[y] <= 2 for y in Zs), 'ZT'
    atoms = [y for y in range(n) if h[y] == 1]
    if 'noZ' in FLAGS: cols = atoms
    elif 'noCol' in FLAGS: cols = [a for a in atoms if a in Zs]
    else: cols = sorted({phi[w] for w in range(n) if h[phi[w]] == 1 and phi[w] in Zs})
    lands = []
    for xs, p in chains:
        seq = []
        for u in xs:
            if not seq or seq[-1] != u: seq.append(u)
        nxt = seq[1:] + [p]
        def G(y, seq=seq, nxt=nxt):
            r = phi[y]
            for a, b in zip(seq, nxt):
                if le[a][y]: r = J[r][b]
            return r
        for y in range(n):
            for y2 in L.covers_up[y]: assert le[G(y)][G(y2)], 'row not monotone'
            assert le[phi[y]][G(y)]
        z = top; lam = None; seen = []
        while z not in seen:
            seen.append(z)
            if h[z] <= 2: lam = z; break
            z = G(z)
        assert lam == p, f'landing mismatch {lam} {p}'
        lands.append(p)
    K = [frozenset(c for c in cols if le[c][p]) for p in lands]
    if MODE == 'tri': assert K[0] & K[1] and K[0] & K[2] and K[1] & K[2] and not (K[0] & K[1] & K[2])
    if MODE == 'path': assert K[0] & K[1] and K[0] & K[2] and not (K[0] & K[1] & K[2])
    if MODE == 'hint': assert not (K[0] & K[1])
    if MODE == 'nouniv': assert not any(all(c in k for k in K[:]) for c in cols) or not cols
    if 'noZ' not in FLAGS: assert any(h[m] == 2 and m in Zs and sum(le[c][m] for c in cols) >= 2 for m in range(n))
    return dict(phi=phi, lands=lands, K=[sorted(k) for k in K], cols=cols, Z=Zs)

tot = {'SAT': 0, 'UNSAT': 0}; dump = []
for i, L in enumerate(lattices(args)):
    if MAXN is not None and L.n > MAXN: continue
    w = max(sum(1 for j in range(L.n) if L.rank[j] == r) for r in range(L.height + 1))
    m3 = max((sum(1 for a in range(L.n) if L.rank[a] == 1 and L.le[a][z]) for z in range(L.n) if L.rank[z] == 2), default=0)
    tri_room = sum(1 for x, y, z in itertools.combinations([a for a in range(L.n) if L.rank[a] == 1], 3)
                   if len({L.join[x][y], L.join[x][z], L.join[y][z]}) == 3 and all(L.rank[L.join[a][b]] == 2 for a, b in ((x, y), (x, z), (y, z))))
    r = run(L)
    if r is None: continue
    sat, dt, rep = r
    tot['SAT' if sat else 'UNSAT'] += 1
    extra = ''
    if sat:
        dump.append(dict(sets=L.S, n=L.n, H=L.height, width=w, **rep)); extra = f' lands {rep["lands"]} K {rep["K"]} cols {rep["cols"]}'
    print(f'  [{i}] n={L.n} H={L.height} w={w} atoms-under-h2={m3} atom-triangles={tri_room}: {"SAT" if sat else "UNSAT"} ({dt:.1f}s){extra}', flush=True)
print(MODE, sorted(FLAGS), args, tot, flush=True)
if dump:
    fn = OUT or f'trifree_{MODE}_{"_".join(sorted(FLAGS))}_{"_".join(args)}.json'
    json.dump(dump, open(fn, 'w')); print('saved', fn)
