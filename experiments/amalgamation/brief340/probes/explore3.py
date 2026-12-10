# brief run 35 (samples only): which candidate cuts are REPAIRABLE (meet repair of the violator rows gives G in W0-flat:
# every violator c has a line of Z_w above it, and meet_{m in M_c} F(m,y) ^ w is not <= c at every high y <= w).
# Per model: atom cut exists / repair cut exists / some maximal cut repairable / every cut repairable.
# Also L2 (repaired mu-fixed atom c of G is mu-fixed in F) and L3 (restricted self-landing line m above a violator is a
# Cert1 row of F) over every repairable cut, and L3' over EVERY cut (no repairability needed).
import sys, collections
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else '.')
from cutlib import C, load_pool
st = collections.Counter(); bad = []
def repair(s, w, V):
    n, le, meet, F = s.n, s.le, s.meet, s.F
    G = [[(meet[F[x][y]][w] if x in s.Zs else w) for y in range(n)] for x in range(n)]
    ok = True; Mc = {}
    for c in V:
        lines = [m for m in s.m.M2 if le[c][m] and le[m][w]]; Mc[c] = lines
        if not lines: ok = False
        for y in range(n):
            if not le[y][w]: continue
            v = w
            for m in lines: v = meet[v][meet[F[m][y]][w]]
            G[c][y] = v
            if s.h[y] > 2 and le[v][c]: ok = False
    return G, ok, Mc
for idx, (x, m) in enumerate(load_pool()):
    s = C(m); n, le, h, bot, F = s.n, s.le, s.h, s.bot, s.F
    if not s.cuts: continue
    fxF = set(q for q in m.atoms if m.fixed(q))
    nb = 'N>=2' if (m.N or 0) >= 2 else 'N1'
    st[nb + ' models with a cut'] += 1
    atomc = []; repc = []
    for w in s.cuts:
        vs = s.viol(w); V = sorted(set(c for c, _ in vs))
        G, ok, Mc = repair(s, w, V)
        if not V: atomc.append(w)
        if ok: repc.append(w)
        # L3' : every restricted self-landing line of Z_w (in F_w) is a Cert1 row of F (no Tb_w assumption)
        for l in m.M2:
            if le[l][w] and s.rlam(l, w) == l:
                lam = m.lam(l); cert = lam is not None and F[bot][lam] != bot and le[F[bot][lam]][l]
                below = any(le[c][l] for c in V)
                st["L3' selfland " + ('above viol' if below else 'clean') + (' cert1' if cert else ' NOT')] += 1
                if not cert: bad.append(('L3', idx, x['src'], w, l))
        if ok and V:
            for c in V:
                p = s.rlam(c, w, G)
                if p is not None and F[bot][p] != bot and F[bot][p] == c:
                    st['L2 repaired fixed ' + ('lifts' if c in fxF else 'NOLIFT') + f' |M_c|={len(Mc[c])}'] += 1
                    if c not in fxF: bad.append(('L2', idx, x['src'], w, c))
    maxc = [w for w in s.cuts if not any(s.le[w][w2] and w2 != w for w2 in s.cuts)]
    st[nb + ' atom cut'] += bool(atomc); st[nb + ' repair cut'] += bool(repc)
    st[nb + ' some maximal cut repairable'] += any(w in repc for w in maxc)
    st[nb + ' every maximal cut repairable'] += all(w in repc for w in maxc)
    st[nb + ' every cut repairable'] += len(repc) == len(s.cuts)
    if s.h[s.phT] > 2: st[nb + ' phi(top) high: phi(top) repairable'] += s.phT in repc; st[nb + ' phi(top) high'] += 1
print(dict(sorted(st.items())))
for b in bad[:20]: print(b)
