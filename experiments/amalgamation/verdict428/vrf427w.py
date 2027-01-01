"""§34.3z⁴²³ worker's brute force (vrf405.load only; written from brief run 67's statements, shares no code with
brief423/probes). Model {sets, F, S, sigma}: sigma = successor map of one simple cycle C over S (edges checked).
m_i = c_i meet c_{i+1}, J = join of lam(c_i).  diag(y): y <= F(y, J v y).  covJ(y) = y v join{b1 : b0 -> b1 an edge of
the full row graph, b0 meet b1 an atom <= y, lam(b0) v lam(b1) <= J v y}.  hc(y) = y v join{c_{i+1} : m_i <= y}.
  HJ2: some y in R_2, diag(y), J <= covJ(y).   HJA: some flat z, z <= a(z), J <= covJ(a(z)).   HJF: flat y, diag, cover.
  GOA: flat z <= a(z), no two consecutive m_i both outside a(z).  GO2: y in R_2, y <= F(y,y), same gap.  AJD: gap 0.
  HCA: flat z <= a(z), J <= hc(a(z)).  HC2: y in R_2, y <= F(y,y), J <= hc(y).  HCF: flat y, y <= F(y,y), J <= hc(y).
  DOM(y): for all i F(m_i, T) <= F(y, T), T = least F(y,.)-prefixed point >= J.  DMA: flat z, DOM(z) or DOM(a(z)).  DMZ: flat z, DOM(z).
  CGS: y in R_2 with J <= a(y).  CGA: flat z with J <= a(z) or J <= a(a(z)).
  lem: every diag y with J <= covJ(y) has J <= a(y)  (hingeCoverX_gfp instance, reported)."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/verdict428')
from vrf405 import load
def check(m):
    L = load(m); F, le, h, n, R, a, lam, jn, bot, top = L['F'], L['le'], L['h'], L['n'], L['R'], L['a'], L['lam'], L['join'], L['bot'], L['top']
    sets = m['sets']; E = L['E']; rows = L['rows']
    meet = lambda x, y: next(z for z in range(n) if sets[z] == (sets[x] & sets[y]))
    HU1 = all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n) if h[B] >= 4 and le[s][B])
    if 'sigma' in m: sig = {int(k): v for k, v in m['sigma'].items()}
    else:                                   # no stored order: first Hamiltonian cycle of S along real edges
        import itertools
        S0 = m['S']; sig = None
        for perm in itertools.permutations(S0[1:]):
            o_ = [S0[0]] + list(perm)
            if all(o_[(i + 1) % len(o_)] in E[o_[i]] for i in range(len(o_))): sig = {o_[i]: o_[(i + 1) % len(o_)] for i in range(len(o_))}; break
        assert sig is not None, 'no Hamiltonian cycle on S'
    cyc = [m['S'][0]]
    while sig[cyc[-1]] != cyc[0]: cyc.append(sig[cyc[-1]])
    assert sorted(cyc) == sorted(m['S']) and all(sig[c] in E[c] for c in cyc), 'sigma not a cycle of real edges'
    N = len(cyc); nx = lambda i: cyc[(i + 1) % N]
    atoms = [meet(cyc[i], nx(i)) for i in range(N)]
    J = bot
    for c in cyc: J = jn(J, lam(c))
    def bigjoin(xs):
        r = bot
        for x in xs: r = jn(r, x)
        return r
    def covJ(y):
        e = jn(J, y)
        return bigjoin([y] + [b1 for b0 in rows for b1 in E[b0] if h[meet(b0, b1)] == 1 and le[meet(b0, b1)][y]
                              and le[lam(b0)][e] and le[lam(b1)][e]])
    diag = lambda y: le[y][F[y][jn(J, y)]]
    hj = lambda y: diag(y) and le[J][covJ(y)]
    gap1 = lambda y: all(le[atoms[i]][y] or le[atoms[(i + 1) % N]][y] for i in range(N))
    gap0 = lambda y: all(le[t][y] for t in atoms)
    hc = lambda y: le[J][bigjoin([y] + [nx(i) for i in range(N) if le[atoms[i]][y]])]
    def T(y):
        ps = [w for w in range(n) if le[J][w] and le[F[y][w]][w]]
        t = [w for w in ps if all(le[w][u] for u in ps)]; assert len(t) == 1; return t[0]
    def dom(y):
        t = T(y); return all(le[F[mi][t]][F[y][t]] for mi in atoms)
    def Tn(y):                              # least F(y,.)-prefixed point >= J v y
        e = jn(J, y); ps = [w for w in range(n) if le[e][w] and le[F[y][w]][w]]
        t = [w for w in ps if all(le[w][u] for u in ps)]; assert len(t) == 1; return t[0]
    cyce = {(cyc[i], nx(i)) for i in range(N)}
    def hjd(y, mode='all'):                 # §34.3z⁴²⁵ HJDa data at y: D1 and D2 (dominated cover); §⁴²⁶ edge modes
        t = Tn(y); g = F[y][t]
        if not le[y][g]: return False
        adm = [b1 for b0 in rows for b1 in E[b0] if h[meet(b0, b1)] == 1 and le[lam(b0)][t] and le[lam(b1)][t]
               and le[jn(meet(b0, b1), F[meet(b0, b1)][t])][g]
               and (mode == 'all' or (mode == 'cyc' and (b0, b1) in cyce) or (mode == 'into' and b1 in cyc))]
        return le[J][bigjoin([y] + adm)]
    def hjt(y):                             # HJ2AT data: y <= F(y,T_y), J <= y v join b1 (atom <= y, lines <= T_y)
        t = Tn(y)
        if not le[y][F[y][t]]: return False
        return le[J][bigjoin([y] + [b1 for b0 in rows for b1 in E[b0] if h[meet(b0, b1)] == 1 and le[meet(b0, b1)][y]
                                    and le[lam(b0)][t] and le[lam(b1)][t]])]
    def hxm(z):                             # every cycle row not below a(z) has its incoming edge atom dominated
        y = a(z); t = Tn(y); g = F[y][t]
        return all(le[nx(i)][y] or le[jn(atoms[i], F[atoms[i]][t])][g] for i in range(N))
    R1, R2 = sorted(R[1]), sorted(R[2])
    flat = [z for z in R1]
    sd = lambda y: le[y][F[y][y]]
    out = dict(HU1=HU1, aBot=a(bot) == bot, N=N, cycle=cyc, atoms=atoms, J=J, hJ=h[J], H=h[top],
               HJ2=any(hj(y) for y in R2), HJA=any(le[z][a(z)] and le[J][covJ(a(z))] for z in flat), HJF=any(hj(y) for y in flat),
               GOA=any(le[z][a(z)] and gap1(a(z)) for z in flat), GO2=any(sd(y) and gap1(y) for y in R2),
               AJD=any(le[z][a(z)] and gap0(a(z)) for z in flat),
               HCA=any(le[z][a(z)] and hc(a(z)) for z in flat), HC2=any(sd(y) and hc(y) for y in R2), HCF=any(sd(y) and hc(y) for y in flat),
               DMA=any(dom(z) or dom(a(z)) for z in flat), DMZ=any(dom(z) for z in flat),
               CGS=any(le[J][a(y)] for y in R2), CGA=any(le[J][a(z)] or le[J][a(a(z))] for z in flat),
               lem=all(le[J][a(y)] for y in range(n) if hj(y)),
               HXd=all(diag(y) for y in R2 if le[J][a(y)]), HXc=all(le[J][covJ(y)] for y in R2 if le[J][a(y)]),
               HXb=all(hj(y) for y in R2 if le[J][a(y)]),
               HJ2A=any(hj(y) for z in R1 for y in range(n) if le[y][a(z)]),
               HJ2AT=any(hjt(y) for z in R1 for y in range(n) if le[y][a(z)]),
               HDA=any(hjd(a(z)) for z in R1),
               HDR=any(hjd(a(z)) for z in R1 if le[z][a(z)]),
               HDM=any(hjd(a(z)) for z in R1 if not any(w in R[1] and w != z and le[z][w] for w in range(n))),
               HDC=any(hjd(a(z), 'cyc') for z in R1), HDI=any(hjd(a(z), 'into') for z in R1),
               HDX=any(hjd(a(z), 'cyc') for z in R1 if le[z][a(z)] and not any(w in R[1] and w != z and le[z][w] for w in range(n))),
               HXM=any(hxm(z) for z in R1 if le[z][a(z)] and not any(w in R[1] and w != z and le[z][w] for w in range(n))),
               HDU=all(hjd(a(z)) for z in R1 if not any(w in R[1] and w != z and le[z][w] for w in range(n))), HDF=any(hjd(y) for y in R1), HDlem=all(le[J][a(y)] for y in range(n) if hjd(y)),
               HJ2w=[y for y in R2 if hj(y)])
    return out
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        r = check(m); w = r.pop('HJ2w')
        print(p.split('/')[-1], r, 'HJ2 witnesses', w[:12])
