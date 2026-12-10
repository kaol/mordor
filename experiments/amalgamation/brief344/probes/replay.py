"""Bank replay (brief run 37): evaluate the level-k statements on every stored model {sets, F} (no search).
For each model and each level k >= 2 where the hypotheses hold, report:
  BG1(k)   : R_{k+1} tight, top not in R_{k+1}  =>  good g in R_k, h(g) >= k        (BackGood1)
  RES(k)   : the same restricted to DiagFree(k) and R_k non-tight                   (lead candidate ResGood)
  BGm(j,m) : R_{j+m} tight, top not in R_{j+m} =>  good g in R_j, h(g) >= j, m >= 2  (BackGood(j, m))
  RSG(k)   : RestartGood at index k (k >= 1)
  CK(k)    : CertAtomK on the residue: q in R_k, h(q)=k, r in R_{k-1}, r <= q, F(r, land_k(q)) = q
  python3 -I replay.py FILE_OR_DIR ..."""
import sys, json, os, glob
files = []
for a in sys.argv[1:]:
    files += sorted(glob.glob(os.path.join(a, '*.json'))) if os.path.isdir(a) else [a]
tot = {}
def bump(key, ok):
    t = tot.setdefault(key, [0, 0]); t[0] += 1; t[1] += (not ok)
for fn in files:
    try: Ms = json.load(open(fn))
    except Exception: continue
    Ms = Ms if isinstance(Ms, list) else [Ms]
    for M in Ms:
        if not isinstance(M, dict) or 'sets' not in M or 'F' not in M: continue
        S = M['sets']; F = M['F']; n = len(S)
        if not (isinstance(F, list) and len(F) == n): continue
        le = [[(S[i] & ~S[j]) == 0 for j in range(n)] for i in range(n)]
        bot = min(range(n), key=lambda i: bin(S[i]).count('1')); top = max(range(n), key=lambda i: bin(S[i]).count('1'))
        h = [0] * n
        for i in sorted(range(n), key=lambda i: bin(S[i]).count('1')):
            h[i] = max([h[j] + 1 for j in range(n) if le[j][i] and j != i] or [0])
        def a(x):
            y = top
            while F[x][y] != y: y = F[x][y]
            return y
        def b(y):
            x = bot
            while F[x][y] != x: x = F[x][y]
            return x
        def desc(p):
            v = top; seen = []
            while v not in seen: seen.append(v); v = F[p][v]
            return seen
        good = lambda g: le[g][a(g)] or g in desc(g)
        R = [{z for z in range(n) if le[z][bot]}]
        for _ in range(h[top] + 3):
            D = R[-1]; gen = D | {a(x) for x in D} | {y for y in range(n) if b(y) in D}
            R.append({z for z in range(n) if any(le[z][g] for g in gen)})
        tight = lambda k: all(h[z] <= k for z in R[k])
        KK = len(R) - 1
        for k in range(2, KK):
            if top in R[k + 1] or not tight(k + 1): continue
            ok = any(g != top and h[g] >= k and good(g) for g in R[k]); bump(f'BG1({k})', ok)
            df = not any(z in R[i] and h[z] >= i and z != top and le[z][F[z][z]] for i in range(1, k) for z in range(n))
            if df and not tight(k):
                bump(f'RES({k})', ok)
                def land(q):
                    for v in desc(q):
                        if h[v] <= k + 1: return v
                ck = any(q != top and h[q] == k and rr in R[k - 1] and le[rr][q] and F[rr][land(q)] == q
                         for q in R[k] for rr in range(n))
                bump(f'CK({k})', ck)
        for j in range(1, KK):
            for m in range(2, KK - j):
                if top in R[j + m] or not tight(j + m): continue
                ok = any(g != top and h[g] >= j and good(g) for g in R[j]); bump(f'BGm({j},{m})', ok)
                if not ok: print('  BackGood', (j, m), 'fails on', fn)
        for k in range(1, KK - 1):
            if top not in R[k + 2] and tight(k + 1) and not tight(k):
                bump(f'RSG({k})', any(h[p] == k + 1 and good(p) for p in R[k + 1]))
print('files', len(files), '| statement: [models where hypotheses hold, failures]')
for key in sorted(tot): print(' ', key, tot[key])
