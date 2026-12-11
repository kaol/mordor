# §352 samples only: anatomy of cell-carrying (good) on-time rows over stored W(k) ∧ DiagFree models.
import sys, json, glob, collections, functools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
st = collections.Counter(); seen = set(); nm = 0
fs = [f for f in glob.glob('/home/user/mordor/experiments/amalgamation/**/*.json', recursive=True) if '/bank/' not in f]
for fn in fs:
    try: D = json.load(open(fn))
    except Exception: continue
    if isinstance(D, dict): D = [D]
    if not isinstance(D, list): continue
    for M in D:
        if not isinstance(M, dict) or 'F' not in M or 'sets' not in M or M.get('k', 0) < 2: continue
        key = (tuple(M['sets']), str(M['F']), M['k'])
        if key in seen: continue
        seen.add(key)
        try: c = ctx(M)
        except Exception: continue
        if not (c['world'] and c['df']): continue
        nm += 1
        L, F, h, top, k, R, le, n, A, B = c['L'], c['F'], c['h'], c['top'], c['k'], c['R'], c['le'], c['n'], c['A'], c['B']
        good = lambda g: le[g][A[g]] or g in c['desc'](g)
        lam = c['lam']
        phi = lambda q, z: functools.reduce(lambda a, r: L.join[a][F[r][z]], L.covers_dn[q], 0)
        Q = [q for q in R[k] if q != top and h[q] == k]
        G = [q for q in Q if good(q)]
        lams = {q: lam(q) for q in Q}
        exits = {q for q in Q if lams[q] not in R[k]}
        st['models'] += 1
        st[('good on-time count', min(len(G), 3))] += 1
        minl = [q for q in Q if not any(lams[p] != lams[q] and le[lams[p]][lams[q]] for p in Q)]
        maxl = [q for q in Q if not any(lams[p] != lams[q] and le[lams[q]][lams[p]] for p in Q)]
        st[('some good has minimal landing', any(q in minl for q in G))] += 1
        st[('every minimal-landing q good', all(q in G for q in minl))] += 1
        st[('some good has maximal landing', any(q in maxl for q in G))] += 1
        st[('every exiting q good', all(q in G for q in exits))] += 1
        st[('some exiting q', bool(exits))] += 1
        st[('good q = b(λ_q) for some good', any(B[lams[q]] == q for q in G))] += 1
        maxq = [q for q in Q if not any(x != q and le[q][x] and x in R[k] for x in range(n))]
        st[('every R_k-maximal on-time q good', all(q in G for q in maxq))] += 1
        st[('some R_k-maximal on-time q good', any(q in G for q in maxq))] += 1
        # exiting landing values: for each exiting landing λ, is there a good q with λ_q = λ?
        ex_l = {lams[q] for q in exits}
        st[('every exiting landing is a good row\'s landing', all(any(lams[g] == l for g in G) for l in ex_l))] += 1
        st[('some exiting landing has b(λ) on-time', any(B[l] in Q for l in ex_l))] += 1
        maxL = {lams[q] for q in maxl}
        st[('every maximal landing is a good row landing', all(any(lams[g] == l for g in G) for l in maxL))] += 1
        st[('every maximal-landing q good', all(q in G for q in maxl))] += 1
        st[('#maximal landings', min(len(maxL), 3))] += 1
        st[('every good q has maximal landing', all(q in maxl for q in G))] += 1
        st[('some good landing is the top landing (all landings below it)', any(all(le[lams[p]][lams[g]] for p in Q) for g in G))] += 1
        st[('good landing above every exiting landing', any(all(le[lams[p]][lams[g]] for p in exits) for g in G))] += 1
        cell = [q for q in Q if le[q][F[q][lams[q]]]]
        st[('cell rows == good rows', set(cell) == set(G))] += 1
        st[('every exiting landing: all on-time rows landing there good', all(all(q in G for q in Q if lams[q] == l) for l in ex_l))] += 1
print('models', nm)
for kk, v in sorted(st.items(), key=str): print(v, kk)
