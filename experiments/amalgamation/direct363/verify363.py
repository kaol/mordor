"""§34.3z³⁶³: independent brute-force re-check of the refuting models of this round's candidate proof lemmas for NB.
Recomputes a, b by Kleene iteration, the stages R_j from their definition, the Kleene chain of each b-fixed column,
and evaluates each statement from its wording (not from ex7's encoding). Prints the smallest model per statement."""
import json, sys, glob
import tight_probe as tp; ss = tp.ss

def analyse(M):
    L = ss.Lat(M['sets']); F = M['F']; n = L.n; le = L.le; h = L.rank; top = L.top
    for x in range(n):
        for y in range(n):
            for z in range(n):
                if le[x][z]: assert le[F[x][y]][F[z][y]] and le[F[y][x]][F[y][z]], 'monotone'
    def a(x):
        v = top
        while F[x][v] != v: v = F[x][v]
        return v
    def b(y):
        v = 0
        while F[v][y] != v: v = F[v][y]
        return v
    A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
    R = [{0}]
    for _ in range(L.height + 2):
        D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
        R.append({w for w in range(n) if any(le[w][g] for g in gen)})
    bfix = [u for u in range(n) if u != 0 and B[u] == u]
    below = lambda u: [x for x in range(n) if le[x][u] and x != u]
    chain = {}
    for u in bfix:
        c = [0]
        while c[-1] != u: c.append(F[c[-1]][u])
        chain[u] = c
    st = {}
    # CHi: some chain element x_i of a b-fixed column with x_i ∉ R_i
    st['CHi'] = [(u, i, w) for u in bfix for i, w in enumerate(chain[u]) if w not in R[i]]
    # CHs: a chain step w -> c (c ≠ w) with c ≰ a(w) and b(c) ≰ w
    st['CHs'] = [(u, w, c) for u in bfix for w, c in zip(chain[u], chain[u][1:]) if not le[c][A[w]] and not le[B[c]][w]]
    # CHh: chain element x ≠ ⊥ with x ∉ R_{h x}
    st['CHh'] = [(u, w) for u in bfix for w in chain[u] if w != 0 and w not in R[h[w]]]
    # NBA: b-fixed u, x < u minimal with u <= F(x,u), x ≠ ⊥, x ∉ R_{h x}
    st['NBA'] = [(u, x) for u in bfix for x in below(u) if x != 0 and le[u][F[x][u]] and x not in R[h[x]]
                 and not any(le[u][F[x2][u]] for x2 in L.covers_dn[x])]
    # NBE: b-fixed u with no x < u, u <= F(x,u), (x = ⊥ or F(x,x) <= x)
    st['NBE'] = [u for u in bfix if not any(le[u][F[x][u]] and (x == 0 or le[F[x][x]][x]) for x in below(u))]
    # G4: t ≠ ⊥ with t <= F(t,t) and t ∉ R_{h t}
    st['G4'] = [t for t in range(n) if t != 0 and le[t][F[t][t]] and t not in R[h[t]]]
    # sanity: NB itself (expected to hold: these are heights where OHAt is a theorem)
    st['NB'] = [u for u in bfix if u not in R[h[u]]]
    return L, st

best = {}
for fn in sys.argv[1:]:
    for M in json.load(open(fn)):
        if 'sets' not in M or 'F' not in M: continue
        L, st = analyse(M)
        for key, wit in st.items():
            if wit and (key not in best or L.n < best[key][0]):
                best[key] = (L.n, L.height, fn, M.get('idx'), M.get('col'), wit[:3], M)
for key in sorted(best):
    n_, H_, fn, idx, col, wit, _ = best[key]
    print(key, 'n', n_, 'H', H_, fn.split('/')[-1], 'idx', idx, 'col', col, 'witness', wit)
if '--bank' in sys.argv[0:0] or True:
    json.dump({k: dict(sets=v[6]['sets'], F=v[6]['F'], src=v[2].split('/')[-1], idx=v[3]) for k, v in best.items()}, open('best363.json', 'w'))
