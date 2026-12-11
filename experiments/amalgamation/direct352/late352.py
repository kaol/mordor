# §352 samples only: late elements x ∈ R_k (h x > k) as producers of a good on-time q.
import sys, json, glob, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
st = collections.Counter(); seen = set()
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
        L, F, h, top, k, R, le, n, A, B = c['L'], c['F'], c['h'], c['top'], c['k'], c['R'], c['le'], c['n'], c['A'], c['B']
        lam = c['lam']
        good = lambda g: le[g][A[g]] or g in c['desc'](g)
        Q = [q for q in R[k] if q != top and h[q] == k]
        G = [q for q in Q if good(q)]
        late = [x for x in R[k] if h[x] > k]
        mlate = [x for x in late if not any(y != x and le[x][y] for y in late)]
        # source of late x: x ≤ a(r) for r ∈ R_{k-1}, or x ≤ some y with b(y) ∈ R_{k-1}
        srcA = lambda x: any(le[x][A[r]] for r in R[k - 1])
        srcB = lambda x: any(le[x][y] and B[y] in R[k - 1] for y in range(n))
        st['models'] += 1
        st[('every late x has a good q below', all(any(le[q][x] for q in G) for x in late))] += 1
        st[('some late x has a good q below', any(any(le[q][x] for q in G) for x in late))] += 1
        st[('every maximal late x has a good q below', all(any(le[q][x] for q in G) for x in mlate))] += 1
        st[('every good q below some late x', all(any(le[q][x] for x in late) for q in G))] += 1
        st[('late from a only', all(srcA(x) for x in late))] += 1
        st[('late from b only', all(srcB(x) and not srcA(x) for x in late))] += 1
        st[('good q ≤ a(r) for some r in R_{k-1}', any(any(le[q][A[r]] for r in R[k - 1]) for q in G))] += 1
        st[('some good q: lam_q in R_{k+1}', any(lam(q) in R[k + 1] for q in G))] += 1
        st[('every good q: b(lam_q) in R_k', all(B[lam(q)] in R[k] for q in G))] += 1
        st[('some good q: b(lam_q) in R_{k-1}', any(B[lam(q)] in R[k - 1] for q in G))] += 1
        st[('some good q: lam_q late? (lam in R_k)', any(lam(q) in R[k] for q in G))] += 1
        # a-late: late x = a(r) exactly with r in R_{k-1}
        st[('some late x = a(r), r∈R_{k-1}', any(A[r] == x for x in late for r in R[k - 1]))] += 1
        st[('every good q below a late x that is a(r)', all(any(le[q][A[r]] and h[A[r]] > k for r in R[k - 1]) for q in G))] += 1
for kk, v in sorted(st.items(), key=str): print(v, kk)
