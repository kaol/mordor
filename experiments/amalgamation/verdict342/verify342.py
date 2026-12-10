# §342 verdict: definitional re-check of brief run 36's counterexamples (bank.M + envelopes written from the Lean defs
# envE / upLines / envNv in RaiseLift.lean; no SAT encoding).
import sys, os, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import bank
def envE(m, x, y):
    if m.h[y] <= 2: return m.F[x][y]
    d = m.desc(x); r = m.top
    for j, u in enumerate(d):                       # meet of u_{j+1} over j with y <= u_j (descent is periodic at its end)
        if m.le[y][u]: r = m.L.meet[r][m.F[x][u]]
    return r
def lines(m, c): return [l for l in m.M2 if m.le[c][l]]
def envN(m, c, y, T=False):
    ls = lines(m, c); r = m.top
    for l in (ls or [c]): r = m.L.meet[r][m.F[l][y] if T else envE(m, l, y)]
    return r
def cuts(m): return [w for w in range(m.n) if m.h[w] > 2 and w != m.top and m.le[m.F[m.bot][m.top]][w]]
def viol(m, w, T=False):
    return [(c, y) for c in m.atoms if m.le[c][w] for y in range(m.n) if m.h[y] > 2 and m.le[y][w]
            and m.le[m.L.meet[envN(m, c, y, T)][w]][c]]
def colours(m): return sorted({m.F[m.bot][x] for x in range(m.n)} & set(m.atoms))
for f in sys.argv[1:]:
    d = json.load(open(f)); m = bank.M(d['sets'], d['F'])
    cs = cuts(m); V = {w: viol(m, w) for w in cs}; VT = {w: viol(m, w, True) for w in cs}
    fx = [q for q in m.atoms if m.fixed(q)]
    maxc = [w for w in cs if all(not (m.le[w][z] and z != w) or z == m.top for z in range(m.n))]
    print(os.path.basename(f), dict(n=m.n, H=m.h[m.top], w0=m.w0, N=m.N, colours=colours(m), fixed=fx, cuts=cs,
          envN_atom_cuts=[w for w in cs if not V[w]], envN_viol_nonfixed=sorted({(w, c) for w in cs for c, y in V[w] if c not in fx}),
          FT_viol_nonfixed_2lines=sorted({(w, c) for w in cs for c, y in VT[w] if c not in fx and len(lines(m, c)) >= 2}),
          maxcuts=maxc, maxcut_clean=[w for w in maxc if not V[w]]))
    if 'c' in d:
        c = d['c']; L = [m.lam(l) for l in lines(m, c)]
        print('   c', c, 'lines', lines(m, c), 'landings', L, 'landings^w<=c at cuts', [w for w in cs if all(m.le[m.L.meet[p][w]][c] for p in L)], 'c fixed', c in fx)
