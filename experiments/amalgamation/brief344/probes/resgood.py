"""Brief run 37 probe: BackGood1 at level k on its DIAGONAL-FREE RESIDUE (DiagBackGood.lean), plus BackGood(k-1, 2).

World (all columns), level k >= 2:
  T  : ⊤ ∉ R_{k+1};  every z ∈ R_{k+1} has h(z) ≤ k+1  (BackGood1 at k hypotheses)
  N  : R_k NOT tight (some z ∈ R_k with h(z) > k)       (the open case: R_k tight is proved, RestartGood(k-1)/tower)
  DF : DiagFree(k): no r ∈ R_i, 1 ≤ i < k, with h(r) ≥ i and r ≤ F(r, r)   (flag nodf drops DF)
Good(g) := g ≤ a(g)  or  the row-g descent from ⊤ meets g.
Columns (one encoding per lattice, each column a separate solve under a selector):
  vac : the world only                                  SAT = the residue has a model here
  RG  : no g ∈ R_k, g ≠ ⊤, h(g) ≥ k is Good             SAT = REFUTES the lead candidate ResGood(k) (= BackGood1(k) on the residue)
  RGa : no g ∈ R_k, g ≠ ⊤, h(g) ≥ k has g ≤ a(g)        SAT = refutes the MUTANT "some such g is a-good" (descent alternative dropped)
  BG  : no g ∈ R_{k-1}, g ≠ ⊤, h(g) ≥ k-1 is Good       SAT = refutes BackGood(k-1, 2) on the residue (programme C)
  BGa : no such g ∈ R_{k-1} has g ≤ a(g)                SAT = refutes its mutant (a-good only)
  DT  : no g ∈ R_k, g ≠ ⊤, h(g) ≥ k has g ≤ F(g, g)     SAT = refutes DiagTopK (an on-time-or-ahead diagonal element of R_k)
  C2  : no q ∈ R_k, h(q) = k, and r ∈ R_{k-1}, r ≤ q, with F(r, λ_k(q)) = q, where λ_k(q) = first element of height
        ≤ k+1 on the row-q descent from ⊤ (the landing)  SAT = refutes CertAtomK (route C's certificate at level k)
  C2b : the same with r = ⊥ only                         SAT = refutes the mutant CertAtomK⊥ (base row fixed at ⊥)
Every SAT model is replayed in Python with rstages.stages / a_of and an explicit descent; mismatch aborts.
Anatomy (vac models; SAMPLES ONLY, not evidence): stage pattern of R_1..R_{k+1}, and for the vac model the kinds
of good elements of R_k (a-good / descent-good / diagonal).
  python3 resgood.py k (closure K M SEED CNT | tall K M SEED CNT | sweep N MAX | file ...) [part i n] [nodf] [cols C1,C2]
"""
import sys, collections, json, time
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation')
sys.path.insert(0, '/home/user/mordor/experiments/separation')
from amalg_sat import Enc
from tight_probe import lattices
from rstages import stages, a_of

argv = sys.argv[1:]
k = int(argv[0]); rest = argv[1:]
FL = set(); part = None; COLS = ['vac', 'RG', 'RGa', 'BG', 'BGa']
ALL = {'vac', 'RG', 'RGa', 'BG', 'BGa', 'DT', 'C2', 'C2b'}
i = 0; args = []
while i < len(rest):
    if rest[i] == 'part': part = (int(rest[i + 1]), int(rest[i + 2])); i += 3
    elif rest[i] == 'cols': COLS = rest[i + 1].split(','); i += 2
    elif rest[i] in ('nodf',): FL.add(rest[i]); i += 1
    else: args.append(rest[i]); i += 1
assert k >= 2 and all(c in ALL for c in COLS), 'usage'
SEM = {'vac': 'world has a model', 'RG': 'REFUTES ResGood(k): no good g in R_k with h>=k',
       'RGa': 'refutes mutant: no a-good g in R_k with h>=k', 'BG': 'refutes BackGood(k-1,2) on residue',
       'BGa': 'refutes mutant: no a-good g in R_{k-1} with h>=k-1',
       'DT': 'refutes DiagTopK: no diagonal g in R_k with h>=k',
       'C2': 'refutes CertAtomK: no q in R_k (h=k), r in R_{k-1}, r<=q, F(r, land_k(q)) = q',
       'C2b': 'refutes mutant CertAtomK-bot: no q in R_k (h=k) with F(bot, land_k(q)) = q'}
print('level k =', k, 'flags', sorted(FL), 'corpus', args, 'part', part, flush=True)
for c in COLS: print('  column', c, ': SAT =', SEM[c], flush=True)
TOT = {c: collections.Counter() for c in COLS}; PAT = collections.Counter(); KIND = collections.Counter()
best = {}
for idx, L in enumerate(lattices(args)):
    if part and idx % part[1] != part[0]: continue
    n = L.n; le = L.le; h = L.rank; top = L.top; NO = L.height + 1
    if L.height < k + 2: continue
    t0 = time.time()
    K = k + 1
    E = Enc(L, K); f = lambda a, b, u: E.v('f', a, b, u); r = lambda i, z: E.v('r', i, z); add = E.S.add_clause
    A = lambda x, g: E.v('A', x, g)
    add([-r(K, top)])
    for z in range(n):
        if h[z] > K: add([-r(K, z)])
    add([r(k, z) for z in range(n) if h[z] > k])
    if 'nodf' not in FL:
        for i in range(1, k):
            for x in range(n):
                if h[x] >= i and x != top: add([-r(i, x)] + [f(x, x, v) for v in range(n) if not le[x][v]])
    DV = {}
    def descvars(p):
        if p in DV: return DV[p]
        D = lambda i, z: E.v('DD', p, i, z)
        for z in range(n): add([D(0, z)] if z == top else [-D(0, z)])
        for i in range(NO):
            for z in range(n):
                lits = []
                for v in range(n): o = E.v('DDs', p, i, v, z); E.iff_and(o, [D(i, v), f(p, v, z)]); lits.append(o)
                E.iff_or(D(i + 1, z), lits)
        DV[p] = D; return D
    sel = {c: E.v('SEL', c) for c in COLS}
    def nogood(c, lvl, aonly):
        s = sel[c]
        for g in range(n):
            if g == top or h[g] < lvl: continue
            for v in range(n):
                if le[g][v]: add([-s, -r(lvl, g), -A(g, v)])
            if not aonly:
                D = descvars(g)
                for i in range(NO + 1): add([-s, -r(lvl, g), -D(i, g)])
    if 'RG' in COLS: nogood('RG', k, False)
    if 'RGa' in COLS: nogood('RGa', k, True)
    if 'BG' in COLS: nogood('BG', k - 1, False)
    if 'BGa' in COLS: nogood('BGa', k - 1, True)
    if 'DT' in COLS:
        for g in range(n):
            if g != top and h[g] >= k: add([-sel['DT'], -r(k, g)] + [f(g, g, v) for v in range(n) if not le[g][v]])
    def landvar(q, z):                         # z is the landing of row q: first descent element of height <= k+1
        D = descvars(q); o = E.v('LAND', q, z); lits = []
        for i in range(1, NO + 1):
            for w in range(n):
                if h[w] > k + 1:
                    t = E.v('LANDi', q, z, i, w); E.iff_and(t, [D(i - 1, w), D(i, z)]); lits.append(t)
        E.iff_or(o, lits); return o
    for c in ('C2', 'C2b'):
        if c not in COLS: continue
        for q in range(n):
            if q == top or h[q] != k: continue
            for z in range(n):
                if h[z] > k + 1: continue
                lz = landvar(q, z)
                for rr in range(n):
                    if not le[rr][q] or (c == 'C2b' and rr != L.bot): continue
                    add([-sel[c], -r(k, q), -r(k - 1, rr), -lz, -f(rr, z, q)])
    line = []
    for c in COLS:
        ok = E.S.solve(assumptions=[sel[c]] + [-sel[d] for d in COLS if d != c])
        if not ok: TOT[c]['UNSAT'] += 1; line.append(f'{c}:U'); continue
        F = E.decode(); st = stages(L, F); inR = lambda x, i: st[x] is not None and st[x] <= i
        def desc(p):
            v = top; seen = []
            while v not in seen: seen.append(v); v = F[p][v]
            return seen
        good = lambda g: le[g][a_of(L, F, g)] or g in desc(g)
        agood = lambda g: le[g][a_of(L, F, g)]
        tight = lambda i: all(h[z] <= i for z in range(n) if inR(z, i))
        assert not inR(top, K) and tight(K) and not tight(k), 'world mismatch'
        if 'nodf' not in FL:
            assert not any(inR(x, i) and h[x] >= i and x != top and le[x][F[x][x]] for i in range(1, k) for x in range(n)), 'DF mismatch'
        if c == 'RG': assert not any(inR(g, k) and g != top and h[g] >= k and good(g) for g in range(n)), 'RG mismatch'
        if c == 'RGa': assert not any(inR(g, k) and g != top and h[g] >= k and agood(g) for g in range(n)), 'RGa mismatch'
        if c == 'BG': assert not any(inR(g, k - 1) and g != top and h[g] >= k - 1 and good(g) for g in range(n)), 'BG mismatch'
        def land(q):
            for v in desc(q):
                if h[v] <= k + 1: return v
            return None
        if c == 'DT': assert not any(inR(g, k) and g != top and h[g] >= k and le[g][F[g][g]] for g in range(n)), 'DT mismatch'
        if c in ('C2', 'C2b'):
            assert not any(inR(q, k) and q != top and h[q] == k and land(q) is not None and inR(rr, k - 1) and le[rr][q]
                           and F[rr][land(q)] == q and (c == 'C2' or rr == L.bot) for q in range(n) for rr in range(n)), c + ' mismatch'
        if c == 'BGa': assert not any(inR(g, k - 1) and g != top and h[g] >= k - 1 and agood(g) for g in range(n)), 'BGa mismatch'
        TOT[c]['SAT'] += 1; line.append(f'{c}:S')
        if c == 'vac':
            PAT[''.join('T' if tight(i) else 'n' for i in range(1, K + 1))] += 1
            for g in range(n):
                if inR(g, k) and g != top and h[g] >= k and good(g):
                    KIND[('a' if agood(g) else '') + ('d' if g in desc(g) else '') + ('D' if le[g][F[g][g]] else '')
                         + ('-ontime' if h[g] == k else '-ahead')] += 1
        if c not in best or n < best[c][0]:
            best[c] = (n, dict(sets=L.S, F=F, statement=f'resgood.py column {c} at level {k}: {SEM[c]}',
                               coords=dict(L=n, H=L.height, k=k, flags=sorted(FL))))
    width = max(len(ac) for ac in [[z for z in range(n) if h[z] == lv] for lv in range(L.height + 1)])
    print(f'  #{idx} |L|={n} H={L.height} rank-width={width} ' + ' '.join(line) + f'  {time.time() - t0:.0f}s', flush=True)
    E.S.delete()
print('TOTAL', {c: dict(TOT[c]) for c in COLS}, flush=True)
print('vac stage patterns R_1..R_{k+1} (samples):', dict(PAT), flush=True)
print('kinds of good g in R_k, h>=k, on vac models (samples; a=a-good d=descent D=diagonal):', dict(KIND), flush=True)
for c, (nn, M) in best.items():
    if c != 'vac':
        fn = f'resgood_k{k}_{c}{"_nodf" if "nodf" in FL else ""}_min{nn}.json'; json.dump(M, open(fn, 'w')); print('  stored', fn)
