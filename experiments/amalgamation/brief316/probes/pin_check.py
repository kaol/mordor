r"""Brief run 27 (briefer): definitional checker for the ONE-DEFECT world (plain Python on the full table F; no SAT).

Written from the definitions in frontier §1, independently of uc_probe.check.

  profile(sets, F) returns a dict with
    base     : F monotone, a(bot) = bot, ZT (phi(y) != bot for every y of height >= 3), n1 (Z has a height-2 element),
               h(top) >= 3, every row of Z lands (Ta on Z)
    TbDef    : rows x in Z, x != bot, with a lower cell F(x, y) <= x at some column y of height >= 3 (Tb fails at x)
    DpDef    : height-2 rows m in Z with lambda(m) <= m (D_p fails)
    CGDef    : rows x in Z whose landing has no colour d with d not <= x
    nofix    : no atom q of Z with lambda(q) outside Z and phi(lambda(q)) = q
    unb, pj  : colours unbounded in Z; some pair-join
    bad      : bad pairs (colours c != c' with K(c), K(c') disjoint);  hint = no bad pair
    closedHint : some sink of the colour digraph K (c -> e iff colour e <= lambda(c)) contains no bad pair
    selfc    : self-colours (c <= lambda(c));  selfbad: self-colours lying in a bad pair
  The k-defect world W0^(k): base, nofix, |TbDef| <= k with TbDef inside the height-2 rows of Z (atom rows keep Tb).
  W0^(0) is W0 + NoFix (expected empty: CertAtom).
  python3 pin_check.py FILE.json [FILE.json ...]     prints the profile of every stored model (key 'sets', 'F')."""
import sys, json, itertools, glob, os
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
import tight_probe as tp
ss = tp.ss

def profile(sets, F, L=None):
    L = L or ss.Lat(sets)
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Z = [y for y in range(n) if phi[y] == bot]; Zs = set(Z)
    hi = [y for y in range(n) if h[y] > 2]; atoms = [x for x in range(n) if h[x] == 1]
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lidx(x): return next((j for j, z in enumerate(desc(x)) if h[z] <= 2), None)
    def lam(x):
        j = lidx(x); return None if j is None else desc(x)[j]
    mono = all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n) for y2 in range(n) if le[y][y2])
    abot = not any(y != bot and le[y][phi[y]] for y in range(n))
    zt = all(phi[y] != bot for y in hi)
    n1 = any(h[z] == 2 for z in Z)
    land = all(lam(x) is not None for x in Z)
    base = mono and abot and zt and n1 and h[top] >= 3 and land
    cols = [c for c in atoms if c in Zs and any(phi[w] == c for w in range(n))]
    TbDef = [x for x in Z if x != bot and any(le[F[x][y]][x] for y in hi)]
    DpDef = [m for m in Z if h[m] == 2 and lam(m) is not None and le[lam(m)][m]]
    CGDef = [x for x in Z if lam(x) is None or not any(le[d][lam(x)] and not le[d][x] for d in cols)]
    nofix = not any(h[q] == 1 and q in Zs and lam(q) is not None and lam(q) not in Zs and phi[lam(q)] == q for q in range(n))
    unb = not any(all(le[c][z] for c in cols) for z in Z)
    PJ = [m for m in Z if h[m] == 2 and sum(le[c][m] for c in cols) >= 2]
    out = dict(base=base, mono=mono, abot=abot, zt=zt, n1=n1, land=land, TbDef=TbDef, DpDef=DpDef, CGDef=CGDef, nofix=nofix,
               unb=unb, PJ=PJ, cols=cols, n=n, H=h[top], width=max(sum(1 for j in range(n) if h[j] == r) for r in range(h[top] + 1)))
    if not all(lam(c) is not None for c in cols):
        out.update(bad=None, hint=None, closedHint=None); return out
    K = {c: {d for d in cols if le[d][lam(c)]} for c in cols}
    bad = [(c, d) for c, d in itertools.combinations(cols, 2) if not (K[c] & K[d])]
    def clos(X):
        X = set(X); ch = True
        while ch:
            ch = False
            for c in list(X):
                if not K[c] <= X: X |= K[c]; ch = True
        return X
    sinks = {frozenset(clos({c})) for c in cols if all(c in clos({e}) for e in clos({c}))}
    closedHint = any(not any(c in S and d in S for c, d in bad) for S in sinks)
    selfc = [c for c in cols if le[c][lam(c)]]
    selfbad = sorted({x for P in bad for x in P if x in selfc})
    out.update(lam={c: lam(c) for c in cols}, K={c: sorted(K[c]) for c in cols}, bad=bad, hint=not bad, closedHint=closedHint,
               sinks=[sorted(S) for S in sinks], selfc=selfc, selfbad=selfbad,
               lamZ={x: lam(x) for x in Z}, h={x: h[x] for x in range(n)})
    return out

def kdef(p):
    """number of Tb-defective rows if the model is in some W0^(k) (defects only at height-2 rows of Z), else None"""
    if not (p['base'] and p['nofix']): return None
    if any(p['h'][x] != 2 for x in p['TbDef']) if 'h' in p else False: return None
    return len(p['TbDef'])

if __name__ == '__main__':
    for fn in sys.argv[1:]:
        try: Ms = json.load(open(fn))
        except Exception as e: print(fn, 'unreadable', e); continue
        Ms = Ms if isinstance(Ms, list) else [Ms]
        for i, m in enumerate(Ms):
            if not isinstance(m, dict) or 'sets' not in m or 'F' not in m: continue
            F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
            p = profile(m['sets'], F)
            print(f"{os.path.basename(fn)}#{i} |L| {p['n']} H {p['H']} w {p['width']} base {p['base']} nofix {p['nofix']} k={kdef(p)} "
                  f"TbDef {p['TbDef']} DpDef {p['DpDef']} CGDef {len(p['CGDef'])} hint {p['hint']} closedHint {p['closedHint']} "
                  f"selfbad {p.get('selfbad')} unb {p['unb']} PJ {len(p['PJ'])}", flush=True)

def frontier(L, F, c, c2, lam):
    """frontier of the pair (c, c'): the two landings + the interior corners d_j(c) meet d_k(c') with 1 <= j < i(c),
    1 <= k < i(c') whose two meet parents d_{j-1}(c) meet d_k(c'), d_j(c) meet d_{k-1}(c') are high (as uc_probe.check)"""
    h = L.rank; top = L.top
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lidx(x): return next(j for j, z in enumerate(desc(x)) if h[z] <= 2)
    u = desc(c)[:lidx(c)]; v = desc(c2)[:lidx(c2)]
    fr = {lam[c], lam[c2]}
    for j in range(1, len(u)):
        for k in range(1, len(v)):
            if h[L.meet[u[j - 1]][v[k]]] > 2 and h[L.meet[u[j]][v[k - 1]]] > 2: fr.add(L.meet[u[j]][v[k]])
    return fr
