"""§34.3z³⁸⁸ vrf390.py (worker): brute-force check of brief run 53's refuting models on the stored S, written from the
brief's definitions (k = 2). Lattice from separator_stages.Lat on the stored bitmask sets.
Flags printed per model (True = the property holds on S):
  HU0  F(0,B) != 0 at every B with h B >= 4.          HJ  the same only at B >= J.
  JTM  no pin (t,B), h B >= 4, B >= lam_c, for every trace-meet edge (c,e,t) of S (t atom <= c ^ e ^ u).
  JTMb the same only at B >= lam_c v lam_e.           JTMU the same only at lam_c <= B <= U = hingeTop t lam_c lam_e.
  HO   e <= F(t,T) v t at every F_t-prefixed T >= lam_c v lam_e, every trace-meet edge.
  HOW  (the brief's) every trace-meet edge has w with lam_c <= w <= U, h w >= 4, F(t,w) <= lam_c, t < F(t,w) v t <= e
       (the conclusion of hingeK_gen_w at T = U).  HOWmin (stricter, worker's first reading): a w of least height among
       the region columns with F(t,w) v lam_c <= w has no pin.
  LP   no pin (t,P_c) for every row c of S and trace atom t <= c, P_c = last point of height >= 4 on c's descent.
  JD / JDu  no pin (t,B), h B >= 4 (JDu: and B >= t), on the F_t-descent from T_joint, every trace atom t of S.
  T_joint = least T >= J with F(t,T) <= T for all trace atoms; T_u = least T >= J with F(u,T) <= T.
"""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
def run(fn):
    m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
    L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join; mt = L.meet
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n): assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'monotone'
    def desc(q):
        z, out = top, [top]
        for _ in range(n + 2):
            if h[z] <= 3: return out
            z = F[q][z]; out.append(z)
        return None
    lam = lambda q: desc(q)[-1] if desc(q) else None
    X = [q for q in range(n) if h[q] == 2 and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [x for x in X if x != c and le[x][lam(c)] and lam(x) != lam(c)] for c in X}
    S = list(m['S']); assert all(q in X for q in S) and all(any(e in S for e in E[c]) for c in S), 'S successor-closed rows'
    u = F[0][top]; J = 0
    for c in S: J = jn[J][lam(c)]
    pin = lambda t, B: h[B] >= 4 and le[F[t][B]][t]
    def lpb(t, lo):
        cand = [T for T in range(n) if le[lo][T] and le[F[t][T]][T]]; x = top
        for T in cand: x = mt[x][T]
        assert x in cand; return x
    tr = [t for t in range(n) if h[t] == 1 and le[t][u] and any(le[t][c] for c in S)]
    ed = [(c, e, t) for c in S for e in E[c] if e in S for t in tr if le[t][c] and le[t][e]]
    Hs = [B for B in range(n) if h[B] >= 4]
    fl = {}
    fl['HU0'] = all(F[0][B] != 0 for B in Hs)
    fl['HJ'] = all(F[0][B] != 0 for B in Hs if le[J][B])
    fl['JTM'] = not any(pin(t, B) and le[lam(c)][B] for (c, e, t) in ed for B in Hs)
    fl['JTMb'] = not any(pin(t, B) and le[jn[lam(c)][lam(e)]][B] for (c, e, t) in ed for B in Hs)
    fl['JTMU'] = not any(pin(t, B) and le[lam(c)][B] and le[B][lpb(t, jn[lam(c)][lam(e)])] for (c, e, t) in ed for B in Hs)
    fl['HO'] = all(le[e][jn[F[t][T]][t]] for (c, e, t) in ed for T in range(n) if le[jn[lam(c)][lam(e)]][T] and le[F[t][T]][T])
    def how(c, e, t):
        U = lpb(t, jn[lam(c)][lam(e)])
        W = [w for w in Hs if le[lam(c)][w] and le[w][U] and le[jn[F[t][w]][lam(c)]][w]]
        hm = min(h[w] for w in W)
        return any(not pin(t, w) for w in W if h[w] == hm)
    def howo(c, e, t):   # the conclusion of hingeK_gen_w at T = U (the brief's HOW)
        U = lpb(t, jn[lam(c)][lam(e)])
        return any(le[lam(c)][w] and le[w][U] and le[F[t][w]][lam(c)] and not le[F[t][w]][t] and le[jn[F[t][w]][t]][e] for w in Hs)
    fl['HOWmin'] = all(how(*x) for x in ed)
    fl['HOW'] = all(howo(*x) for x in ed)
    def P(c):
        hi = [z for z in desc(c) if h[z] >= 4]; return hi[-1]
    fl['LP'] = not any(pin(t, P(c)) for c in S for t in tr if le[t][c])
    cand = [T for T in range(n) if le[J][T] and all(le[F[t][T]][T] for t in tr)]; TJ = top
    for T in cand: TJ = mt[TJ][T]
    assert TJ in cand
    candu = [T for T in range(n) if le[J][T] and le[F[u][T]][T]]; Tu = top
    for T in candu: Tu = mt[Tu][T]
    def tdesc(t):
        x, seen = TJ, []
        while x not in seen: seen.append(x); x = F[t][x]
        return seen
    fl['JD'] = not any(pin(t, B) for t in tr for B in tdesc(t))
    fl['JDu'] = not any(pin(t, B) and le[t][B] for t in tr for B in tdesc(t))
    print(fn.split('/')[-1], 'n', n, 'S', S, 'J', J, 'top', top, 'u', u, 'h(u)', h[u], 'trace', tr, 'T_joint', TJ, 'T_u', Tu, 'edges', len(ed))
    print('   ', ' '.join(f'{k}={int(v)}' for k, v in fl.items()))
for fn in sys.argv[1:]: run(fn)
