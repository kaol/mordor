"""§34.3z³⁷² brute force from the statements (not from ej3.py/tg3.py). For each model, enumerate every chordless
exit-up cycle Z (length 3..7) of height-k rows with t = ⨅Z of height k-2 and NO triple (em_i != em_{i+1}), and report:
  JG  HT at t holds at every consecutive join J_i = λ(z_i) ⊔ λ(z_{i+1}) of height >= k+2   (refutes JoinGap)
  JH  the same, only joins of height exactly k+2                                              (refutes JoinGap2)
  J0  HT at t holds at J_0 for some rotation (some single consecutive join)                   (refutes SingleJoin)
  LB  HT at t at every high column above some cycle line                                      (refutes LineGap)
  TF  the same, only columns of height exactly k+2                                             (refutes LineGap2)
plus the HT witnesses at t (y >= t, h y >= k+2, F(t,y) <= t)."""
import json, sys
sys.path.insert(0, '..'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
import tight_probe as tp; ss = tp.ss
for fn in sys.argv[1:]:
    for M in json.load(open(fn)):
        F = M['F']; k = M.get('k'); L = ss.Lat(M['sets']); n = L.n; le = L.le; h = L.rank; top = L.top; mt = L.meet; jn = L.join
        if k is None: k = int(fn.split('_')[-6]) if False else M['kk']
        def desc(x):
            u = top; ds = [u]
            for _ in range(n + 2):
                if h[u] <= k + 1: return ds
                u = F[x][u]; ds.append(u)
            return None
        lam = lambda x: (desc(x) or [None])[-1]
        X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
        E = {c: {e for e in X if e != c and le[e][lam(c)] and lam(e) != lam(c)} for c in X}
        out = []
        def dfs(p):
            for e in E[p[-1]]:
                if e == p[0] and len(p) >= 3:
                    if all(p[j] not in E[p[i]] for i in range(len(p)) for j in range(len(p)) if j not in (i, (i + 1) % len(p))): out.append(p)
                elif e > p[0] and e not in p and len(p) < 7: dfs(p + [e])
        for s in X: dfs([s])
        for Z in out:
            m = len(Z); t = Z[0]
            for q in Z: t = mt[t][q]
            if h[t] != k - 2: continue
            em = [mt[Z[i]][Z[(i + 1) % m]] for i in range(m)]
            if any(em[i] == em[(i + 1) % m] for i in range(m)): continue
            J = [jn[lam(Z[i])][lam(Z[(i + 1) % m])] for i in range(m)]
            flat = lambda y: le[F[t][y]][t]
            jg = all(not flat(y) for y in J if h[y] >= k + 2)
            jh = all(not flat(y) for y in J if h[y] == k + 2)
            j0 = any(h[y] >= k + 2 and not flat(y) for y in J)
            wit = [y for y in range(n) if h[y] >= k + 2 and le[t][y] and flat(y)]
            abv = [y for y in range(n) if h[y] >= k + 2 and any(le[lam(q)][y] for q in Z)]
            lb = all(not flat(y) for y in abv); tf = all(not flat(y) for y in abv if h[y] == k + 2)
            print(fn.split('/')[-1][:44], M.get('col'), M.get('idx'), 'Z', Z, 'lam', [lam(q) for q in Z], 't', t, 'em', em,
                  'J', [(y, h[y], flat(y)) for y in J], '| JG', jg, 'JH', jh, 'J0', j0, 'LB', lb, 'TF', tf, '| flat high cols at t', [(y, h[y]) for y in wit])
