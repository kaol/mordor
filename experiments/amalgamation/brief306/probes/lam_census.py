"""Brief run 31, FREE analysis (no search): for every stored model (sets, F) under experiments/amalgamation whose row
bot satisfies the world (a(bot) = bot, ZT; flags may drop them), compute EXACTLY the landing set
    Lam(phi) = { p low : some phi-chain top = a_0 >= ... >= a_J = u of high elements, phi(a_j) <= a_{j+1}, phi(u) <= p <= u }
(by FreeRow this is the set of all possible colour-row landings in the minimal world) and test
    tri   : three members of Lam with colour sets K pairwise meeting, no common colour     (NoTriangle-min fails for this phi)
    hint  : two members of Lam with disjoint K                                              (hint-min fails for this phi)
Variants of K: col (colours = atoms of Z that are phi-values), zat (atoms of Z), all (all atoms).
Quantifier: per stored phi, FOR ALL choices of colour-row landings (exact over Lam).  SAT-like output = some phi fails.
usage: python3 lam_census.py [noA] [noZT]"""
import sys, json, glob, os, itertools
A = '/home/user/mordor/experiments/amalgamation'
FL = set(sys.argv[1:])
print(f'lam_census | per stored phi: FOR ALL landing choices in Lam(phi) | reports phis where NoTriangle-min / hint-min fail | dropped {sorted(FL) or "none"}', flush=True)
seen = set(); models = []
for f in sorted(glob.glob(A + '/**/*.json', recursive=True)):
    try: D = json.load(open(f))
    except Exception: continue
    items = D if isinstance(D, list) else [D]
    if isinstance(D, dict) and 'models' in D and isinstance(D['models'], list): items = D['models']
    for d in items:
        if not isinstance(d, dict) or 'sets' not in d or 'F' not in d: continue
        try:
            b0 = min(range(len(d['sets'])), key=lambda i: bin(d['sets'][i]).count('1')); ph = d['F'][b0]
            key = json.dumps([d['sets'], ph])
        except Exception: continue
        if key in seen: continue
        seen.add(key); models.append((d['sets'], ph, os.path.relpath(f, A)))
print(len(models), 'distinct (lattice, phi) pairs', flush=True)

def analyse(sets, phi):
    n = len(sets)
    le = [[(sets[i] & ~sets[j]) == 0 for j in range(n)] for i in range(n)]
    bot = min(range(n), key=lambda i: bin(sets[i]).count('1')); top = max(range(n), key=lambda i: bin(sets[i]).count('1'))
    order = sorted(range(n), key=lambda i: bin(sets[i]).count('1'))
    h = [0] * n
    for j in order:
        h[j] = max([h[i] + 1 for i in range(n) if i != j and le[i][j]] or [0]) if j != bot else 0
    # h computed as longest chain: fix by DP over strict predecessors
    for j in order:
        h[j] = max([h[i] + 1 for i in range(n) if i != j and le[i][j]] or [0])
    if any(not le[phi[y]][phi[y2]] for y in range(n) for y2 in range(n) if le[y][y2]): return 'nonmono'
    g = top
    while phi[g] != g: g = phi[g]
    if 'noA' not in FL and g != bot: return 'world'
    if h[top] < 3: return 'world'
    Z = [y for y in range(n) if phi[y] == bot]
    if 'noZT' not in FL and any(h[y] > 2 for y in Z): return 'world'
    hi = [y for y in range(n) if h[y] > 2]; low = [y for y in range(n) if h[y] <= 2]
    R = {top}; st = [top]
    while st:
        u = st.pop()
        for w in hi:
            if w not in R and le[phi[u]][w] and le[w][u]: R.add(w); st.append(w)
    Lam = sorted({p for p in low for u in R if le[phi[u]][p] and le[p][u]})
    atoms = [y for y in range(n) if h[y] == 1]
    cols = {'col': sorted({phi[w] for w in range(n) if h[phi[w]] == 1 and phi[w] in Z}),
            'zat': [a for a in atoms if a in Z], 'all': atoms}
    pj = any(h[m] == 2 and m in Z and sum(le[c][m] for c in cols['col']) >= 2 for m in range(n))
    out = dict(n=n, H=h[top], nLam=len(Lam), Lam=Lam, pj=pj, lamZ2=sum(1 for p in Lam if p in Z and h[p] == 2))
    for kk, cs in cols.items():
        K = {p: frozenset(c for c in cs if le[c][p]) for p in Lam}
        Ks = sorted(set(K.values()), key=len)
        out['tri_' + kk] = [(sorted(a), sorted(b), sorted(c)) for a, b, c in itertools.combinations(Ks, 3)
                            if a & b and a & c and b & c and not (a & b & c)][:3]
        out['hint_' + kk] = [(sorted(a), sorted(b)) for a, b in itertools.combinations(Ks, 2) if not (a & b)][:3]
        out['room_' + kk] = sum(1 for a, b, c in itertools.combinations(Ks, 3) if a & b and a & c and b & c)
    return out

from collections import Counter
C = Counter(); fails = []
for i, (sets, phi, src) in enumerate(models):
    try: r = analyse(sets, phi)
    except Exception as e: C['err'] += 1; continue
    if isinstance(r, str): C[r] += 1; continue
    C['world'+'_ok'] += 1
    if r['pj']: C['pj'] += 1
    for kk in ('col', 'zat', 'all'):
        if r['room_' + kk]: C['room_' + kk] += 1
        if r['tri_' + kk]: C['TRI_' + kk] += 1; fails.append(('tri_' + kk, src, i, r['tri_' + kk], r['n'], r['H']))
        if r['hint_' + kk] and r['pj']: C['HINTFAIL_' + kk] += 1
    if i % 500 == 0: print(f'  progress {i}/{len(models)} {dict(C)}', flush=True)
print(dict(C))
for f in fails[:40]: print('  ', f)
json.dump([dict(kind=a, src=b, idx=c, ex=d, n=e, H=g) for a, b, c, d, e, g in fails], open('lam_census_fails_' + '_'.join(sorted(FL)) + '.json', 'w'))
