"""§312: independent replay of brief run 26's refuting models (statements from brief312/brief.md §9/§10, definitions
via uc_probe.check).  NStep: some sink S with a bad pair P inside, and D_p at every frontier pair-join of every bad pair
inside N(P) = {c, c'} u K(c) u K(c').  MaxSumAll: some sink with bad pairs whose landing-height-sum maximiser is clean."""
import json, sys, itertools
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import uc_probe as U
for fn in sys.argv[1:]:
    for m in (lambda d: d if isinstance(d, list) else [d])(json.load(open(fn))):
        F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']; L = U.ss.Lat(m['sets']); n, le, h = L.n, L.le, L.rank
        colv, info = U.check(L, F)
        phi = F[0]; Z = {y for y in range(n) if phi[y] == 0}
        def desc(x):
            s = [L.top]
            while F[x][s[-1]] not in s: s.append(F[x][s[-1]])
            return s
        def li(x): return next((j for j, y in enumerate(desc(x)) if h[y] <= 2), None)
        def lam(x): j = li(x); return None if j is None else desc(x)[j]
        cols = info['cols']; PJ = set(info['PJ']); bad = info['bad']
        Kg = {c: {e for e in cols if le[e][lam(c)]} for c in cols}
        def clos(X):
            X = set(X); ch = True
            while ch:
                ch = False
                for c in list(X):
                    if not Kg[c] <= X: X |= Kg[c]; ch = True
            return X
        sinks = {frozenset(clos({c})) for c in cols if all(c in clos({e}) for e in clos({c}))}
        def fr(c, d):
            u = desc(c)[:li(c) + 1]; w = desc(d)[:li(d) + 1]; out = {lam(c), lam(d)}
            for j in range(1, len(u)):
                for k in range(1, len(w)):
                    x = L.meet[u[j]][w[k]]
                    if h[x] <= 2 and h[L.meet[u[j-1]][w[k]]] > 2 and h[L.meet[u[j]][w[k-1]]] > 2: out.add(x)
            return out
        dp = lambda x: lam(x) is not None and not le[lam(x)][x]
        clean = lambda P: all(dp(x) for x in fr(*P) if x in PJ)
        nstep = any(all(clean(Q) for Q in bad if set(Q) <= ({P[0], P[1]} | Kg[P[0]] | Kg[P[1]]))
                    for S in sinks for P in bad if set(P) <= S)
        msa = False
        for S in sinks:
            inS = [P for P in bad if set(P) <= S]
            if not inS: continue
            mx = max(h[lam(P[0])] + h[lam(P[1])] for P in inS)
            if any(clean(P) for P in inS if h[lam(P[0])] + h[lam(P[1])] == mx): msa = True
        sinkB = [S for S in sinks if any(set(P) <= S for P in bad)]
        sinkall = bool(sinkB) and all(clean(P) for S in sinks for P in bad if set(P) <= S) and \
            all(dp(lam(c)) for S in sinks if not any(set(P) <= S for P in bad) for c in S if lam(c) in PJ)
        sinkclose = any(all(clean(P) for P in bad if set(P) <= S) for S in sinkB)
        print(f"   SinkClose-cex {colv['V0'] and sinkclose}  SinkAll-cex {colv['V0'] and sinkall}")
        print(f"{fn.split('/')[-1]:26s} |L| {n} H {L.height}: W&hintfail {colv['V0']}  NStep-cex {colv['V0'] and nstep}  MaxSumAll-cex {colv['V0'] and msa}  SC {colv['SC']} sinks {[sorted(S) for S in sinks]}")
