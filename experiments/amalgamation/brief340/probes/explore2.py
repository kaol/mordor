# brief run 35 (samples only): repair of the violator rows of F_w and the lift of G's certificates.
# G on [bot, w]: G(x, y) = F(x, y) ^ w, except at a violator atom c (some high y <= w with F(c,y) ^ w <= c), whose row is
#   REP=meet : G(c, y) = meet of F(m, y) ^ w over the lines m of Z below w above c (w if none)
# Reports, per (model, cut with violators): G monotone; G in W0-flat (Z_w rows land in G; Tb_G at the atom rows);
# the mu-fixed atoms of G and whether each is mu-fixed in F; self-landing lines of G and whether each is a Cert1 row of F.
import sys, collections
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else '.')
from cutlib import C, load_pool
REP = sys.argv[2] if len(sys.argv) > 2 else 'meet'
st = collections.Counter(); bad = []
def build(s, w, V):
    n, le, meet, h, F = s.n, s.le, s.meet, s.h, s.F
    G = [[(meet[F[x][y]][w] if x in s.Zs else w) for y in range(n)] for x in range(n)]
    for c in V:
        lines = [m for m in s.m.M2 if le[c][m] and le[m][w]]
        for y in range(n):
            if not le[y][w]: continue
            if REP == 'meet':
                v = w
                for m in lines: v = meet[v][meet[F[m][y]][w]]
                G[c][y] = v
    return G
for idx, (x, m) in enumerate(load_pool()):
    s = C(m); n, le, h, bot, meet, F = s.n, s.le, s.h, s.bot, s.meet, s.F
    fxF = set(q for q in m.atoms if m.fixed(q))
    for w in s.cuts:
        vs = s.viol(w)
        if not vs: continue
        V = sorted(set(c for c, _ in vs)); st['cut with violators'] += 1
        G = build(s, w, V)
        dn = [u for u in range(n) if le[u][w]]
        mono = all(le[G[a][y]][G[b][y]] for a in dn for b in dn if le[a][b] for y in dn) and \
               all(le[G[a][y]][G[a][y2]] for a in dn for y in dn for y2 in dn if le[y][y2])
        if not mono: st['G not monotone'] += 1; continue
        Zw = [z for z in m.Z if le[z][w]]
        lands = all(s.rlam(z, w, G) is not None for z in Zw)
        tbA = all(not le[G[c][y]][c] for c in m.atoms if le[c][w] for y in s.hi if le[y][w])
        if not lands: st['G: some Z_w row does not land'] += 1
        if not tbA:
            st['G: Tb fails at an atom row'] += 1
            if all(not le[G[c][y]][c] for c in V for y in s.hi if le[y][w]): st['  ... only at unrepaired atoms (impossible)'] += 1
        if not (lands and tbA): continue
        st['G in W0-flat'] += 1
        fxG = [q for q in m.atoms if le[q][w] and (lambda p: p is not None and F[bot][p] != bot and F[bot][p] == q)(s.rlam(q, w, G))]
        sl = [l for l in m.M2 if le[l][w] and s.rlam(l, w, G) == l]
        if fxG: st['G has mu-fixed atom'] += 1
        for q in fxG:
            st['fixedG ' + ('repaired' if q in V else 'unrepaired') + (' LIFTS' if q in fxF else ' NO LIFT')] += 1
            if q not in fxF: bad.append((idx, x['src'], w, q, 'fixedG', V))
        for l in sl:
            lam = m.lam(l); cert = lam is not None and F[bot][lam] != bot and le[F[bot][lam]][l]
            below = [c for c in V if le[c][l]]
            st['selfland line ' + ('above violator' if below else 'clean') + (' CERT1' if cert else ' NOT CERT1')] += 1
            if not cert: bad.append((idx, x['src'], w, l, 'selfline', V))
        if not fxG and not sl: st['G: neither (CertAtom/GoodTop on [bot,w] would fail?)'] += 1
print(REP, dict(st))
for b in bad[:25]: print(b)
