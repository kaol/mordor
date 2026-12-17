"""brief370/probes/bf370.py — independent brute force written from the statements (no import of the testers).

Model = JSON with 'sets' (a closure system: list of bitmasks, closed under intersection, containing the full set),
'F' (n x n table, F[x][y]), 'k'.  Everything is recomputed from scratch:
  lattice: le = subset, meet = intersection, join = least member containing the union, h = longest chain from ⊥.
  row descent d_0 = ⊤, d_{i+1} = F(q, d_i); landing λ_q = first d_i with h ≤ k+1.
  node: h q = k, q < λ_q.  edge c → e: e ≤ λ_c and λ_e ≠ λ_c.  cycle = nonempty successor-closed node set.
  core(V) = largest successor-closed subset of V (empty iff no cycle inside V).
  HT at x (upward): no high y ≥ x (h y ≥ k+2) with F(x, y) ≤ x.
  a(x) = gfp of row x (Kleene from ⊤), b(y) = lfp of column y (Kleene from ⊥); stages R_0 = {⊥},
  R_{j+1} = ↓(R_j ∪ a(R_j) ∪ b^{-1}(R_j)).
Library functions are imported by the probe scripts; run as a script it prints a report per model file.
"""
import json, sys, itertools

class Model:
    def __init__(self, sets, F, k):
        self.sets = sets; n = self.n = len(sets); self.F = F; self.k = k
        le = self.le = [[(sets[i] & ~sets[j]) == 0 for j in range(n)] for i in range(n)]
        idx = {s: i for i, s in enumerate(sets)}
        full = max(sets, key=lambda s: bin(s).count('1')); self.top = idx[full]
        self.bot = min(range(n), key=lambda i: bin(sets[i]).count('1'))
        self.meet = [[idx[sets[i] & sets[j]] for j in range(n)] for i in range(n)]
        def jn(i, j):
            u = sets[i] | sets[j]
            c = [t for t in range(n) if (u & ~sets[t]) == 0]
            return min(c, key=lambda t: bin(sets[t]).count('1'))
        self.join = [[jn(i, j) for j in range(n)] for i in range(n)]
        lt = [[le[i][j] and i != j for j in range(n)] for i in range(n)]
        order = sorted(range(n), key=lambda i: bin(sets[i]).count('1'))
        h = [0] * n
        for j in order:
            h[j] = max([h[i] + 1 for i in range(n) if lt[i][j]] or [0])
        self.h = h; self.H = h[self.top]
        for x in range(n):                      # monotone in both arguments
            for z in range(n):
                if le[x][z]:
                    for y in range(n):
                        assert le[F[x][y]][F[z][y]] and le[F[y][x]][F[y][z]], 'F not monotone'
        self._lam = {}

    def desc(self, q):
        out = [self.top]
        for _ in range(self.H + 2): out.append(self.F[q][out[-1]])
        return out

    def lam(self, q):
        if q not in self._lam:
            self._lam[q] = next((d for d in self.desc(q) if self.h[d] <= self.k + 1), None)
        return self._lam[q]

    def nodes(self):
        k = self.k
        return [q for q in range(self.n) if self.h[q] == k and q != self.top and self.lam(q) is not None
                and self.le[q][self.lam(q)] and self.lam(q) != q]

    def edge(self, c, e):
        return c != e and self.le[e][self.lam(c)] and self.lam(e) != self.lam(c)

    def core(self, V):
        V = set(V)
        while True:
            T = {c for c in V if any(self.edge(c, e) for e in V)}
            if T == V: return sorted(V)
            V = T

    def ht_up(self, x):
        k = self.k
        return not any(self.h[y] >= k + 2 and self.le[x][y] and self.le[self.F[x][y]][x] for y in range(self.n))

    def ht_full(self, x):
        k = self.k
        return not any(self.h[y] >= k + 2 and self.le[self.F[x][y]][x] for y in range(self.n))

    def meet_of(self, xs):
        m = self.top
        for x in xs: m = self.meet[m][x]
        return m

    def join_of(self, xs):
        m = self.bot
        for x in xs: m = self.join[m][x]
        return m

    def a(self, x):
        v = self.top
        while self.F[x][v] != v: v = self.F[x][v]
        return v

    def b(self, y):
        v = self.bot
        while self.F[v][y] != v: v = self.F[v][y]
        return v

    def stages(self, J):
        A = [self.a(x) for x in range(self.n)]; B = [self.b(y) for y in range(self.n)]
        R = [{self.bot}]
        for _ in range(J):
            D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(self.n) if B[y] in D}
            R.append({w for w in range(self.n) if any(self.le[w][g] for g in gen)})
        return R

    def simple_cycles(self, V, maxlen=12):
        """chordless directed simple cycles among V (edge relation), as tuples starting at their least element."""
        V = sorted(V); out = []
        adj = {c: [e for e in V if self.edge(c, e)] for c in V}
        def dfs(path):
            c = path[-1]
            for e in adj[c]:
                if e == path[0] and len(path) >= 3:
                    cyc = tuple(path)
                    m = len(cyc)
                    chordless = all(not self.edge(cyc[i], cyc[j]) for i in range(m) for j in range(m)
                                    if j != (i + 1) % m and j != i)
                    if chordless: out.append(cyc)
                elif e > path[0] and e not in path and len(path) < maxlen:
                    dfs(path + [e])
        for s in V: dfs([s])
        return out

def load(fn):
    M = json.load(open(fn)); Ms = M if isinstance(M, list) else [M]
    return [Model(m['sets'], m['F'], m.get('k', 3)) for m in Ms]

if __name__ == '__main__':
    for fn in sys.argv[1:]:
        for M in load(fn):
            k = M.k; n = M.n; h = M.h
            X = M.nodes(); C = M.core(X)
            print(fn.split('/')[-1], 'n', n, 'H', M.H, 'k', k, 'core', C)
            print('  HT-up fails at heights', sorted({h[x] for x in range(n) if h[x] <= k - 1 and not M.ht_up(x)}))
            for cyc in M.simple_cycles(C):
                mt = M.meet_of(cyc); m = len(cyc)
                em = [M.meet[cyc[i]][cyc[(i + 1) % m]] for i in range(m)]
                print('  chordless', cyc, 'lam', [M.lam(c) for c in cyc], 'meet', mt, 'h', h[mt],
                      'edge meets', em, 'h', [h[e] for e in em])
