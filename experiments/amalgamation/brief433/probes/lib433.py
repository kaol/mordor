"""brief433 independent brute force (written from the definitions in the commission; shares no code with the
worker's vrf4xx or brief431's lib431).

Model file: {'sets': [bitmask per element], 'F': n x n table F[x][y], 'k': 2, 'S': rows, 'sigma': {c: successor}}.
Order: x <= y iff sets[x] subset of sets[y] (the corpus lattices are rings of sets; join/meet are computed from the
order, not from set operations, so a non-distributive file would still be handled if it is a lattice).
Definitions (level k = 2):
  h = height (longest chain from bot);  a(x) = gfp of F(x,.) (descent from top);  b(y) = lfp of F(.,y) (ascent from bot)
  R_0 = down(bot), R_{j+1} = down(R_j u a(R_j) u {y : b(y) in R_j})  (exact)
  lam(q) = first element of height <= 3 on (F q)^i top;  rows: h(q) = 2, q < lam(q)
  edge b0 -> b1: b1 != b0, b1 <= lam(b0), lam(b1) != lam(b0)
  HT at s: every B >= s with h(B) >= 4 has F(s,B) not <= s
  HU_j: HT at every s with h(s) <= j;  XE: HT at the edge atoms c ^ sigma(c);  XDA: d atom => HT at d
  u = F(bot,top), d = F(bot,u), U = {y : F(y,top) = top}
"""
import json


def load_model(p):
    m = json.load(open(p))
    return m[0] if isinstance(m, list) else m


class Lat:
    def __init__(self, m):
        self.m = m
        sets = m['sets']
        self.n = n = len(sets)
        self.F = F = m['F']
        self.le = le = [[(sets[i] & sets[j]) == sets[i] for j in range(n)] for i in range(n)]
        order = sorted(range(n), key=lambda i: bin(sets[i]).count('1'))
        h = [0] * n
        for i in order:
            below = [j for j in range(n) if j != i and le[j][i]]
            h[i] = 1 + max(h[j] for j in below) if below else 0
        self.h = h
        self.bot = next(i for i in range(n) if all(le[i][j] for j in range(n)))
        self.top = next(i for i in range(n) if all(le[j][i] for j in range(n)))
        # monotonicity check
        self.mono = all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2]
                        for y in range(n) for y2 in range(n) if le[y][y2]) if n <= 40 else None
        self._a = {}
        self._b = {}

    def join(self, x, y):
        le = self.le
        ub = [z for z in range(self.n) if le[x][z] and le[y][z]]
        return next(z for z in ub if all(le[z][w] for w in ub))

    def meet(self, x, y):
        le = self.le
        lb = [z for z in range(self.n) if le[z][x] and le[z][y]]
        return next(z for z in lb if all(le[w][z] for w in lb))

    def a(self, x):
        if x not in self._a:
            w = self.top
            while self.F[x][w] != w:
                w = self.F[x][w]
            self._a[x] = w
        return self._a[x]

    def b(self, y):
        if y not in self._b:
            w = self.bot
            while self.F[w][y] != w:
                w = self.F[w][y]
            self._b[y] = w
        return self._b[y]

    def down(self, G):
        return {x for x in range(self.n) if any(self.le[x][g] for g in G)}

    def stages(self, J=3):
        R = [self.down({self.bot})]
        for _ in range(J):
            G = set(R[-1]) | {self.a(x) for x in R[-1]} | {y for y in range(self.n) if self.b(y) in R[-1]}
            R.append(self.down(G))
        return R

    def lam(self, q):
        w = self.top
        for _ in range(self.n + 2):
            if self.h[w] <= 3:
                return w
            w = self.F[q][w]
        return None

    def is_row(self, q):
        l = self.lam(q)
        return self.h[q] == 2 and l is not None and self.le[q][l] and l != q

    def edge(self, b0, b1):
        return (b0 != b1 and self.is_row(b0) and self.is_row(b1) and self.le[b1][self.lam(b0)]
                and self.lam(b1) != self.lam(b0))

    def HT(self, s):
        F, le, h = self.F, self.le, self.h
        return all(not le[F[s][B]][s] for B in range(self.n) if h[B] >= 4 and le[s][B])

    def pins(self, s):
        F, le, h = self.F, self.le, self.h
        return [B for B in range(self.n) if h[B] >= 4 and le[s][B] and le[F[s][B]][s]]


def cycle_info(L, m):
    sig = {int(k): int(v) for k, v in (m.get('sigma') or {}).items()}
    S = sorted(m['S'])
    ok_perm = sorted(sig) == S and sorted(sig.values()) == S
    c0 = S[0]
    seq = [c0]
    c = sig.get(c0)
    while c is not None and c != c0 and c not in seq:
        seq.append(c)
        c = sig.get(c)
    one_cycle = ok_perm and c == c0 and len(seq) == len(S)
    edges_ok = all(L.edge(c, sig[c]) for c in sig)
    J = L.bot
    for c in S:
        J = L.join(J, L.lam(c))
    eatoms = [L.meet(c, sig[c]) for c in seq] if one_cycle else []
    return dict(sig=sig, seq=seq, one_cycle=one_cycle, edges_ok=edges_ok, J=J, Jtop=(J == L.top),
                eatoms=eatoms, eatoms_atoms=all(L.h[t] == 1 for t in eatoms))


def analyse(m):
    L = Lat(m)
    ci = cycle_info(L, m)
    R = L.stages(3)
    F, le, h, bot, top, n = L.F, L.le, L.h, L.bot, L.top, L.n
    u = F[bot][top]
    d = F[bot][u]
    U = [y for y in range(n) if F[y][top] == top]
    R1, R2 = R[1], R[2]
    flat = sorted(R1)
    HU0 = L.HT(bot)
    HU1 = all(L.HT(s) for s in range(n) if h[s] <= 1)
    XE = all(L.HT(t) for t in ci['eatoms'])
    XDA = (h[d] != 1) or L.HT(d)
    AU = [z for z in flat if le[u][L.a(z)]]
    BU = L.b(u) in R1
    r = dict(L=L, ci=ci, R=R, u=u, d=d, U=U, HU0=HU0, HU1=HU1, XE=XE, XDA=XDA, hu=h[u], hd=h[d],
             u_R1=u in R1, u_R2=u in R2, AU=AU, BU=BU, UF=(F[u][top] == top),
             top_R2=top in R2, UR2=[y for y in U if y in R2], R3tight=all(h[z] <= 3 for z in R[3]))
    return r


if __name__ == '__main__':
    import sys
    for p in sys.argv[1:]:
        m = load_model(p)
        r = analyse(m)
        ci = r['ci']
        print(p.split('/')[-1], dict(one_cycle=ci['one_cycle'], edges_ok=ci['edges_ok'], Jtop=ci['Jtop'],
                                     HU0=r['HU0'], HU1=r['HU1'], XE=r['XE'], XDA=r['XDA'], hu=r['hu'], hd=r['hd'],
                                     UF=r['UF'], u_R2=r['u_R2'], AU=len(r['AU']), BU=r['BU'], CGStop=len(r['UR2']) > 0))
