"""brief run 31: definitional replay of a kfl_probe model (plain Python over the full table F; written from the
statements, not from the clauses).  check31(L, F, col) -> dict(ok=bool, wit=...): ok iff the model lies in the
column's world AND has the column's configuration (so a SAT answer is genuine)."""
import itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kan import analyse
from frfix import frontier

def inner_and_ends(A, c, d):
    """frontier PJ candidates as in uhb_probe UHB: landings + low meets u_j^v_k, j,k>=1, u_j,v_k high, parents high"""
    L, h, lam = A['L'], A['h'], A['lam']; u, w = A['desc'](c), A['desc'](d)
    I = next(j for j, y in enumerate(u) if h[y] <= 2); J = next(j for j, y in enumerate(w) if h[y] <= 2)
    out = {lam[c], lam[d]}
    for j in range(1, I):
        for k in range(1, J):
            z = L.meet[u[j]][w[k]]
            if h[z] <= 2 and h[L.meet[u[j - 1]][w[k]]] > 2 and h[L.meet[u[j]][w[k - 1]]] > 2: out.add(z)
    return out

def check31(L, F, col):
    A = analyse(L.S, F); n, le, h, bot, top, phi, Z, lam = A['n'], A['le'], A['h'], A['bot'], A['top'], A['phi'], A['Z'], A['lam']
    cols = A['cols']; hi = [y for y in range(n) if h[y] > 2]
    PJ = {m for m in Z if h[m] == 2 and sum(le[c][m] for c in cols) >= 2}
    mono = all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n) for y2 in range(n) if le[y][y2])
    tb = lambda x: all(not le[F[x][y]][x] for y in hi)
    cgx = lambda x: lam[x] is not None and any(le[e][lam[x]] and not le[e][x] for e in cols)
    base = (mono and not any(y != bot and le[y][phi[y]] for y in range(n)) and all(h[y] <= 2 for y in Z)
            and any(h[y] == 2 for y in Z) and h[top] >= 3 and not any(all(le[c][z] for c in cols) for z in Z) and bool(PJ)
            and all(lam[c] is not None and tb(c) for c in cols) and all(lam[m] is not None for m in PJ))
    if not base: return dict(ok=False, world=False, W={}, wit=[], fixed=[], lam={})
    W = dict(base=base,
             w0=all(lam[x] is not None for x in Z) and all(tb(x) for x in Z if x != bot),
             cg=all(any(d != c and le[d][lam[c]] for d in cols) for c in cols),
             nf=A['nofix'],
             wp=all(lam[x] is not None for x in Z) and all(tb(x) for x in Z if x != bot and x not in PJ) and all(cgx(x) for x in Z if x not in PJ),
             nst=not A['stars'])
    need = dict(V0K=['w0'], KFL=['w0'], KFLc=['w0', 'cg'], FLA=['w0'], KFH=['w0'],
                V0P=['wp', 'nf', 'nst', 'cg'], KUP=['wp', 'nf', 'nst', 'cg'], UP=['wp', 'nf', 'nst', 'cg'],
                V2C=['w0'], TCF=['w0'], TCJ=['w0'], V2S=['wp', 'nf', 'nst', 'cg'], SKUL=['wp', 'nf', 'nst', 'cg'], SKC=['wp', 'nf', 'nst', 'cg'], SKU=['wp', 'nf', 'nst', 'cg'], KP=['wp', 'nf', 'nst', 'cg'], KJ=['wp', 'nf', 'nst', 'cg'])[col]
    world = base and all(W[k] for k in need)
    fixed = set(A['fixed']); kb = {frozenset(e) for e in A['badk']}
    if col in ('V2C', 'TCF', 'TCJ'):
        L_ = A['L']; wit = []
        cert1 = lambda z: z in Z and z != bot and lam[z] is not None and lam[z] not in Z and le[phi[lam[z]]][z]
        for c in cols:
            for d in cols:
                if c < d and lam[c] == d and lam[d] == c:
                    inner = inner_and_ends(A, c, d) - {c, d}
                    if col == 'V2C' or (col == 'TCF' and not any(cert1(z) for z in inner)) or \
                       (col == 'TCJ' and not (h[L_.join[c][d]] == 2 and cert1(L_.join[c][d]))): wit.append((c, d, sorted(inner)))
        return dict(ok=world and bool(wit), world=world, W=W, wit=wit)
    if col == 'V2S':
        clo = []
        for c0 in cols:
            S_ = {c0}; st = [c0]
            while st:
                x = st.pop()
                for y in A['K'][x]:
                    if y not in S_: S_.add(y); st.append(y)
            clo.append(frozenset(S_))
        wit = [(sorted(a), sorted(b)) for a in clo for b in clo if not (a & b)]
        return dict(ok=world and bool(wit), world=world, W=W, wit=wit[:1])
    if col in ('SKC', 'SKU', 'KP', 'KJ', 'SKUL'):
        L_ = A['L']; jn = lambda P: L_.join[min(P)][max(P)]
        dpj = lambda P: not (h[jn(P)] == 2 and jn(P) in Z) or A['dp'](jn(P))
        dpfr = lambda P: all(A['dp'](z) for z in inner_and_ends(A, min(P), max(P)) if z in PJ)
        dpfl = lambda P: dpfr(P) and all(A['dp'](lam[z]) for z in inner_and_ends(A, min(P), max(P)) if z in PJ and lam[z] in PJ)
        if col == 'KJ': return dict(ok=world and bool(A['bad']) and all(dpj(P) for P in kb), world=world, W=W, wit=sorted(map(sorted, kb)))
        if col == 'KP':
            wit = [sorted(P) for P in kb if dpj(P)]; return dict(ok=world and bool(A['bad']) and bool(wit), world=world, W=W, wit=wit)
        wit = []
        for c0 in cols:                                  # closures of single colours = the minimal closed sets above them
            S_ = {c0}; st = [c0]
            while st:
                x = st.pop()
                for y in A['K'][x]:
                    if y not in S_: S_.add(y); st.append(y)
            inside = [P for P in kb if P <= S_]
            if all({'SKC': dpj, 'SKU': dpfr, 'SKUL': dpfl}[col](P) for P in inside): wit.append((sorted(S_), sorted(map(sorted, inside))))
        return dict(ok=world and bool(wit), world=world, W=W, wit=wit[:2])
    wit = []
    for P in A['bad']:
        c, d = sorted(P); isk = P in kb
        fr, links = frontier(A, c, d)
        nl = not (fixed & links)
        nfe = not any(le[q][lam[x]] for q in fixed for x in (c, d))
        dpf = all(A['dp'](z) for z in inner_and_ends(A, c, d) if z in PJ)
        ok = dict(V0K=isk, KFL=isk and nl, KFLc=isk and nl, FLA=nl, KFH=isk and nfe, V0P=isk, KUP=isk and dpf, UP=dpf)[col]
        if ok: wit.append((c, d, 'K' if isk else '', sorted(links)))
    return dict(ok=world and bool(wit), world=world, W=W, wit=wit, fixed=sorted(fixed), lam={c: lam[c] for c in cols})
