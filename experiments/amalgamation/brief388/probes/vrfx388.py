"""brief388 vrfx388.py: independent brute-force checker for the brief's counterexample files (own lattice code from the
bitmask sets; shares nothing with separator_stages, vrf388 or the SAT testers). Written from the statements.

Input JSON: {"sets": [...bitmasks...], "F": n x n, "k": 2, "S": [rows], "claims": [names]}.
Elements are closed sets (bitmasks); x <= y iff x is a subset of y; meet = intersection (closure system); join = least
member containing the union; height = longest chain from the empty set. S must be a nonempty set of height-k rows
q < lam_q (lam_q = first point of height <= k+1 on the descent F(q,.)^i(top)) in which every row has an S-successor
(edge c -> e iff e != c, e <= lam_c, lam_e != lam_c). The candidate counterexample property: J = join of the lines of S
is not top. Each claim name is a hypothesis that must HOLD on (F, S):
  HU0   F(bot,B) != bot for every B of height >= k+2.
  HJ    the same only for B >= J.
  HB    for every S-edge c -> e and T >= lam_c v lam_e with F(bot,T) <= T: e ^ F(bot,T) != bot.
  HO    for every S-edge c -> e, atom t <= c ^ e ^ u (u = F(bot,top)), T >= lam_c v lam_e with F(t,T) <= T: e <= F(t,T) v t.
  HOW   for every such (c,e,t): some w, lam_c <= w <= U (U = least T >= lam_c v lam_e with F(t,T) <= T), h w >= k+2,
        F(t,w) <= lam_c, t < F(t,w) v t <= e.
  LP    for every such (c,e,t): F(t,P_c) not <= t, P_c = last descent point of c of height >= k+2.
  JTMb  for every such (c,e,t): F(t,B) not <= t at every B >= lam_c v lam_e of height >= k+2.
  JTM   the same at every B >= lam_c.     JTMU  the same at every B with lam_c <= B <= U, h B >= k+2.
  JD    HT at every trace atom t (atom <= u below a row of S) at the high points of the F_t-descent from T_joint (least
        T >= J with F(t,T) <= T for all trace atoms t).  JDu: the same only at descent points >= t.
  HPTu  NEGATED-CONCLUSION check: some T >= J, T != top, with F(u,T) <= T (HubPrefixTop fails).
usage: python3 -I vrfx388.py cex.json ..."""
import json, sys

def check(fn):
    m = json.load(open(fn))
    sets = m['sets']; F = m['F']; k = m['k']; S = m['S']; claims = m['claims']
    n = len(sets)
    le = lambda a, b: sets[a] & ~sets[b] == 0
    full = max(sets, key=lambda x: bin(x).count('1'))
    top = sets.index(full); bot = sets.index(min(sets, key=lambda x: bin(x).count('1')))
    assert all(le(bot, x) and le(x, top) for x in range(n))
    def meet(a, b):
        r = [x for x in range(n) if sets[x] == sets[a] & sets[b]]
        assert r, 'not meet-closed'; return r[0]
    def join(a, b):
        ups = [x for x in range(n) if le(a, x) and le(b, x)]
        lo = [x for x in ups if all(le(x, y) for y in ups)]
        assert len(lo) == 1; return lo[0]
    hgt = {}
    def h(x):
        if x not in hgt:
            below = [y for y in range(n) if y != x and le(y, x)]
            hgt[x] = 0 if not below else 1 + max(h(y) for y in below)
        return hgt[x]
    for x in range(n):
        for x2 in range(n):
            if le(x, x2):
                for y in range(n): assert le(F[x][y], F[x2][y]) and le(F[y][x], F[y][x2]), 'F not monotone'
    def desc(q):
        z = top; out = [z]
        for _ in range(n + 2):
            if h(z) <= k + 1: return out
            z = F[q][z]; out.append(z)
        return None
    def lam(q):
        d = desc(q); return d[-1] if d else None
    for q in S:
        assert h(q) == k and lam(q) is not None and le(q, lam(q)) and q != lam(q), ('not a row', q)
    edge = lambda c, e: e != c and le(e, lam(c)) and lam(e) != lam(c)
    Ss = set(S)
    for c in S: assert any(edge(c, e) for e in Ss), ('no S-successor', c)
    J = bot
    for c in S: J = join(J, lam(c))
    u = F[bot][top]
    high = [B for B in range(n) if h(B) >= k + 2]
    atoms = [t for t in range(n) if h(t) == 1]
    ed = [(c, e) for c in S for e in S if edge(c, e)]
    tme = [(c, e, t) for (c, e) in ed for t in atoms if le(t, c) and le(t, e) and le(t, u)]
    def U(c, e, t):
        Jce = join(lam(c), lam(e))
        P = [T for T in range(n) if le(Jce, T) and le(F[t][T], T)]
        lo = [T for T in P if all(le(T, T2) for T2 in P)]; assert len(lo) == 1; return lo[0]
    pin = lambda t, B: le(F[t][B], t)
    res = {'J': J, 'top': top, 'J!=top': J != top, 'u': u, 'trace-meet edges': tme}
    for cl in claims:
        if cl == 'HU0': ok = all(F[bot][B] != bot for B in high)
        elif cl == 'HJ': ok = all(F[bot][B] != bot for B in high if le(J, B))
        elif cl == 'HB': ok = all(meet(e, F[bot][T]) != bot for (c, e) in ed for T in range(n) if le(join(lam(c), lam(e)), T) and le(F[bot][T], T))
        elif cl == 'HO': ok = all(le(e, join(F[t][T], t)) for (c, e, t) in tme for T in range(n) if le(join(lam(c), lam(e)), T) and le(F[t][T], T))
        elif cl == 'HOW':
            ok = all(any(le(lam(c), w) and le(w, U(c, e, t)) and h(w) >= k + 2 and le(F[t][w], lam(c)) and join(F[t][w], t) != t and le(join(F[t][w], t), e) for w in range(n)) for (c, e, t) in tme)
        elif cl == 'LP': ok = all(not pin(t, desc(c)[-2]) for (c, e, t) in tme)
        elif cl == 'JTMb': ok = all(not pin(t, B) for (c, e, t) in tme for B in high if le(join(lam(c), lam(e)), B))
        elif cl == 'JTM': ok = all(not pin(t, B) for (c, e, t) in tme for B in high if le(lam(c), B))
        elif cl == 'JTMU': ok = all(not pin(t, B) for (c, e, t) in tme for B in high if le(lam(c), B) and le(B, U(c, e, t)))
        elif cl in ('JD', 'JDu'):
            tr = sorted(set(t for c in S for t in atoms if le(t, c) and le(t, u)))
            jp = [T for T in range(n) if le(J, T) and all(le(F[t][T], T) for t in tr)]
            Tj = [T for T in jp if all(le(T, T2) for T2 in jp)]; assert len(Tj) == 1; Tj = Tj[0]; res['T_joint'] = Tj
            ok = True
            for t in tr:
                z, seen = Tj, set()
                while z not in seen:
                    seen.add(z)
                    if h(z) >= k + 2 and (cl == 'JD' or le(t, z)) and pin(t, z): ok = False
                    z = F[t][z]
        elif cl == 'HPTu': ok = any(T != top and le(J, T) and le(F[u][T], T) for T in range(n))
        else: raise ValueError(cl)
        res[cl] = ok
    print(fn.split('/')[-1], res)
    return res

if __name__ == '__main__':
    for fn in sys.argv[1:]: check(fn)
