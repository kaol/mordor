"""brief438 independent brute force, written from the statements (not from vrf4xx).
Model: {'sets': [bitmask per element], 'F': n x n table of element indices, 'k': 2, 'S': rows, 'sigma': {c: succ}}.
Order = inclusion of the sets; meet/join = glb/lub by search; h = longest chain from bottom (edge-height).
a(x) = gfp of F(x,.) by descent from top; b(y) = lfp of F(.,y) by ascent from bottom.
R_0 = down(bot); R_{j+1} = down(R_j u a(R_j) u {y : b(y) in R_j}).
lam_q = first element of height <= 3 on (F q)^i top.  Row edge b0 -> b1: b1 != b0, b1 <= lam_b0, lam_b1 != lam_b0.
HT at s: F(s,B) not <= s for every B >= s with h(B) >= 4.  u = F(bot,top), d = F(bot,u).
hingeTop(s, L0, L1) = least T >= L0 v L1 with F(s,T) <= T (meet of all such T; checked prefixed)."""
import json
from functools import lru_cache

class Lat:
    def __init__(self, m):
        self.m = m
        S = m['sets']; n = len(S); self.n = n
        self.le = [[(S[x] & ~S[y]) == 0 for y in range(n)] for x in range(n)]
        le = self.le
        self.bot = next(x for x in range(n) if all(le[x][y] for y in range(n)))
        self.top = next(x for x in range(n) if all(le[y][x] for y in range(n)))
        order = sorted(range(n), key=lambda x: bin(S[x]).count('1'))
        h = [0] * n
        for x in order:
            h[x] = max([h[y] + 1 for y in range(n) if le[y][x] and y != x] or [0])
        self.h = h
        self.F = m['F']
        self.up = [[y for y in range(n) if le[x][y]] for x in range(n)]
    def meet(self, xs):
        le = self.le; lb = [z for z in range(self.n) if all(le[z][x] for x in xs)]
        g = [z for z in lb if all(le[w][z] for w in lb)]; assert len(g) == 1; return g[0]
    def join(self, xs):
        le = self.le; ub = [z for z in range(self.n) if all(le[x][z] for x in xs)]
        g = [z for z in ub if all(le[z][w] for w in ub)]; assert len(g) == 1; return g[0]
    def a(self, x):
        w = self.top
        while self.F[x][w] != w: w = self.F[x][w]
        return w
    def b(self, y):
        x = self.bot
        while self.F[x][y] != x: x = self.F[x][y]
        return x
    def down(self, G):
        le = self.le; return {x for x in range(self.n) if any(le[x][g] for g in G)}
    def stages(self, J=3):
        R = [self.down({self.bot})]
        for j in range(J):
            G = set(R[j]) | {self.a(x) for x in R[j]} | {y for y in range(self.n) if self.b(y) in R[j]}
            R.append(self.down(G))
        return R
    def lam(self, q):
        w = self.top
        while self.h[w] > 3: w = self.F[q][w]
        return w
    def isrow(self, q):
        return self.h[q] == 2 and self.le[q][self.lam(q)] and q != self.lam(q)
    def edge(self, b0, b1):
        return b1 != b0 and self.isrow(b0) and self.isrow(b1) and self.le[b1][self.lam(b0)] and self.lam(b1) != self.lam(b0)
    def pins(self, s):
        le, F, h = self.le, self.F, self.h
        return [B for B in range(self.n) if h[B] >= 4 and le[s][B] and le[F[s][B]][s]]
    def HT(self, s): return not self.pins(s)
    def hingeTop(self, s, L0, L1):
        le, F = self.le, self.F
        Ts = [T for T in range(self.n) if le[L0][T] and le[L1][T] and le[F[s][T]][T]]
        U = self.meet(Ts); assert le[F[s][U]][U]; return U

def analyse(m):
    L = Lat(m); le, F, h, n = L.le, L.F, L.h, L.n
    bot, top = L.bot, L.top
    R = L.stages(3)
    sig = {int(k): v for k, v in m['sigma'].items()}
    pred = {e: c for c, e in sig.items()}
    c0 = next(iter(sig)); cyc = [c0]; c = sig[c0]
    while c != c0 and c not in cyc: cyc.append(c); c = sig[c]
    simple = (c == c0 and sorted(cyc) == sorted(m['S']))
    edges_ok = all(L.edge(c, sig[c]) for c in sig)
    lines = {c: L.lam(c) for c in sig}
    JC = L.join(list(lines.values()))
    eatoms = {c: L.meet([c, sig[c]]) for c in sig}
    u = F[bot][top]; d = F[bot][u]
    HU0 = L.HT(bot)
    HU1 = all(L.HT(s) for s in range(n) if h[s] <= 1)
    XE = all(L.HT(eatoms[c]) for c in sig)
    rows_d = [c for c in sig if le[d][c]]
    r = dict(n=n, simple=simple, edges_ok=edges_ok, Jtop=(JC == top), u=u, d=d, hu=h[u], hd=h[d], HU0=HU0, HU1=HU1,
             XE=XE, rows_d=rows_d, HubStage=(u in R[2]), R=R, L=L, sig=sig, pred=pred, lines=lines, eatoms=eatoms, cyc=cyc)
    U = {}; out = {}
    if h[d] == 1:
        for c in rows_d:
            U[c] = L.hingeTop(d, lines[c], lines[pred[c]])
            out[c] = not le[L.meet([lines[c], F[d][U[c]]])][d]
    r['U'] = U; r['out'] = out
    r['HO2'] = not (h[d] == 1 and len(rows_d) >= 2) or all(out.values())
    return r

def load(p):
    m = json.load(open(p)); return m[0] if isinstance(m, list) else m

def simple_cycles(L, rows, limit=200000):
    """all simple directed cycles of the row graph restricted to `rows` (each as a list starting at its least row)."""
    rows = sorted(rows); E = {c: [e for e in rows if L.edge(c, e)] for c in rows}
    out = []
    for s in rows:
        stack = [(s, [s])]
        while stack:
            v, path = stack.pop()
            for w in E[v]:
                if w == s and len(path) >= 2: out.append(path[:])
                elif w > s and w not in path: stack.append((w, path + [w]))
            if len(out) > limit: return out
    return out

def with_sigma(m, cyc):
    m2 = dict(m); m2['S'] = sorted(cyc); m2['sigma'] = {str(cyc[i]): cyc[(i + 1) % len(cyc)] for i in range(len(cyc))}
    return m2

def EG(r, anchor=None):
    """EdgeGfp on the chosen sigma: some sigma-edge c -> e and flat z (z in R_1) with lam_c v lam_e <= a(z)."""
    L = r['L']; le = L.le; R = r['R']
    for c, e in r['sig'].items():
        j = L.join([r['lines'][c], r['lines'][e]])
        for z in R[1]:
            if anchor and not anchor(c, e, z): continue
            if le[j][L.a(z)]: return (c, e, z)
    return None
