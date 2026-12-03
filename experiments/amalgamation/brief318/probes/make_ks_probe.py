"""Build ks_probe.py from uc_probe.py @ ec35dbc (brief run 28).  Every anchor must match exactly once.
New world/columns (see the docstring block NEW in the output):
  star(m): m in Z, h(m) = 2, S(m) = {atoms q <= m : lambda(q) = m} nonempty, and every high-column phi-atom t <= m outside
           S(m) has some q in S(m) below lambda(t).   (selfStar_land / star_W0, SelfStar.lean: impossible with D_p at m)
  KS   W+, hint fails, D_p at the joins (h 2, in Z) of K-edge bad pairs (c' <= lambda(c) or c <= lambda(c')) and at every
       star landing                          (SAT = KS fails; LEAD)
  KAS  KS with the K-edge joins restricted to lambda(c) = c' (one colour lands at the other)   (mutant)
  KJS  KS with the K-edge joins restricted to lambda(c) = c' or lambda(c) = c v c'            (narrowing)
  SL   W+, hint fails, D_p at every star landing only                                          (mutant)
  STX  W+, some star landing m with D_p at m   (Lean: selfStar_land => UNSAT on every lattice; encoding self-test)
  VW   W0 + ColourGain at every row of Z, NoFix DROPPED (hypothesis models of programme C)
  HW   VW + hint fails                      (SAT = 'W0 + CG-everywhere => hint' fails; programme C)
  HWc  W0 (CG only at colour rows, as in W), NoFix dropped, hint fails   (mutant of HW)
  FH   W0 + W extras, NoFix DROPPED, some bad pair (c, c') with NO mu-fixed atom below lambda(c) or lambda(c')
       (SAT = FixHint fails; programme C')
  FHp  W0 + W extras, NoFix dropped, some bad pair (c, c') with neither c nor c' mu-fixed   (mutant of FH)
  FR   W0 + W extras, NoFix dropped, some bad pair (c, c') from which (c, c' included) NO mu-fixed atom is reachable in
       the colour digraph K   (SAT = FixReach fails; programme C'' -- repair of FixHint; mutant FH)
  KE   W+, NoFix, hint fails, NO star configuration, and NO K-edge bad pair   (SAT = KEdge fails; programme B)
  KEm  W+, NoFix, hint fails, no star configuration, some bad pair that is not a K-edge  (mutant: 'every bad pair is a K-edge')
  guard NF: NoFix is now guarded; every old column assumes it, VW/HW/HWc do not."""
import sys, os
SRC = '/home/user/mordor/experiments/amalgamation/uc_probe.py'
s = open(SRC).read()
def rep(old, new):
    global s
    assert s.count(old) == 1, ('anchor count', s.count(old), old[:80])
    s = s.replace(old, new)

rep('''import sys, itertools, json, time, collections, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)''',
'''import sys, itertools, json, time, collections, os
HERE = '/home/user/mordor/experiments/amalgamation'; sys.path.insert(0, HERE)''')
# ---- checker: split NoFix out of W
rep('''         and ('noNF' in drop or not any(h[q] == 1 and lam(q) is not None and lam(q) not in Zs and phi[lam(q)] == q for q in Z)))''',
'''         )
    _nofix = not any(h[q] == 1 and lam(q) is not None and lam(q) not in Zs and phi[lam(q)] == q for q in Z)
    Wbase = W; W = Wbase and ('noNF' in drop or _nofix)''')
rep('''    viol = [m for m in Z if h[m] == 2 and lam(m) is not None and le[lam(m)][m]]
    tb_ = desc(bot)''',
'''    hcs = {t for t in atoms if any(phi[X_] == t for X_ in hi)}
    def star(m):
        if not (m in Zs and h[m] == 2): return False
        S_ = [q for q in atoms if le[q][m] and lam(q) == m]
        return bool(S_) and all(lam(t) is not None and any(le[q][lam(t)] for q in S_) for t in hcs if le[t][m] and t not in S_)
    stars = [m for m in Z if star(m)]
    STok = all(dp(m) for m in stars)
    JKok2 = all(dp(L.join[c][c2]) for c, c2 in bad if h[L.join[c][c2]] == 2 and L.join[c][c2] in Zs and (le[c2][lam(c)] or le[c][lam(c2)]))
    JKaok = all(dp(L.join[c][c2]) for c, c2 in bad if h[L.join[c][c2]] == 2 and L.join[c][c2] in Zs and (lam(c) == c2 or lam(c2) == c))
    JKjok = all(dp(L.join[c][c2]) for c, c2 in bad if h[L.join[c][c2]] == 2 and L.join[c][c2] in Zs and (lam(c) == c2 or lam(c2) == c or lam(c) == L.join[c][c2] or lam(c2) == L.join[c][c2]))
    W0all = Wbase and all(lam(x) is not None for x in Z) and all(tb(x) for x in Z if x != bot)
    CGall = all(cg(x) for x in Z)
    col.update(KS=Wp and st['hintfail'] and JKok2 and STok, KAS=Wp and st['hintfail'] and JKaok and STok,
               KJS=Wp and st['hintfail'] and JKjok and STok, SL=Wp and st['hintfail'] and STok,
               STX=Wp and any(dp(m) for m in stars), VW=W0all and CGall, HW=W0all and CGall and st['hintfail'],
               HWc=W0all and st['hintfail'])
    _fixed = [q for q in Z if h[q] == 1 and lam(q) is not None and lam(q) not in Zs and phi[lam(q)] == q]
    _Kc = {c: {d for d in cols if le[d][lam(c)]} for c in cols}
    _ke = [(c, c2) for c, c2 in bad if c2 in _Kc[c] or c in _Kc[c2]]
    col.update(KE=Wp and st['hintfail'] and not stars and not _ke, KEm=Wp and st['hintfail'] and not stars and len(_ke) < len(bad))
    def _clos(X):
        X = set(X); ch = True
        while ch:
            ch = False
            for c_ in list(X):
                if not _Kc[c_] <= X: X |= _Kc[c_]; ch = True
        return X
    col.update(FH=W0all and any(not any(le[q][lam(c)] or le[q][lam(c2)] for q in _fixed) for c, c2 in bad),
               FHp=W0all and any(c not in _fixed and c2 not in _fixed for c, c2 in bad))
    col.update(FR=W0all and any(not any(q in _clos({c, c2}) for q in _fixed) for c, c2 in bad))
    viol = [m for m in Z if h[m] == 2 and lam(m) is not None and le[lam(m)][m]]
    tb_ = desc(bot)''')
rep('''    info = dict(st=st, cols=cols,''', '''    info = dict(stars=stars, nofix=_nofix, st=st, cols=cols,''')
rep('''COLS_ALL = ('V0',''', '''COLS_ALL = ('FR', 'KE', 'KEm', 'FH', 'FHp', 'KS', 'KAS', 'KJS', 'SL', 'STX', 'VW', 'HW', 'HWc', 'V0',''')
rep('''GUARDS = dict(DDL=''', '''GUARDS = dict(FR={'w0', 'fr'}, KE={'H', 'X', 'nS', 'nK', 'sS'}, KEm={'H', 'X', 'nS', 'yK', 'sS'}, FH={'w0', 'fh'}, FHp={'w0', 'fhp'}, KS={'H', 'X', 'jK2', 'sS'}, KAS={'H', 'X', 'jKa', 'sS'}, KJS={'H', 'X', 'jKj', 'sS'}, SL={'H', 'X', 'sS'},
              STX={'X', 'stx'}, VW={'w0', 'cgA'}, HW={'H', 'w0', 'cgA'}, HWc={'H', 'w0'}, DDL=''')
rep('''def encode(L, need, nge=None, drop=frozenset()):''', '''for _c in list(GUARDS):
    if _c not in ('VW', 'HW', 'HWc', 'FH', 'FHp'): GUARDS[_c] = GUARDS[_c] | {'NF'}

def encode(L, need, nge=None, drop=frozenset()):''')
rep('''    for k_ in ('jK', 'j2', 'jA', 'jL'): g[k_] = v('guard', k_)''',
'''    for k_ in ('jK', 'j2', 'jA', 'jL', 'jK2', 'jKa', 'jKj', 'sS', 'stx', 'w0', 'cgA', 'NF', 'fh', 'fhp', 'nS', 'nK', 'yK', 'fr'): g[k_] = v('guard', k_)''')
rep('''            if h[p] <= 2: add([-Z(q), -lam(q, p), Z(p), -eqv(bot, p, q)])''',
'''            if h[p] <= 2: add([-g['NF'], -Z(q), -lam(q, p), Z(p), -eqv(bot, p, q)])''')
rep('''    if 'J' in need:
        for e_ in range(n):''',
'''    if need & {'jK2', 'jKa', 'jKj'}:                             # KS / KAS / KJS join halves
        for c, c2 in itertools.combinations(atoms, 2):
            z = L.join[c][c2]
            if h[z] != 2: continue
            dp(z, [-g['jK2'], -v('bad', c, c2), -Z(z), -KK(c, c2)]); dp(z, [-g['jK2'], -v('bad', c, c2), -Z(z), -KK(c2, c)])
            for g_ in ('jKa', 'jKj'):
                dp(z, [-g[g_], -v('bad', c, c2), -Z(z), -lam(c, c2)]); dp(z, [-g[g_], -v('bad', c, c2), -Z(z), -lam(c2, c)])
            dp(z, [-g['jKj'], -v('bad', c, c2), -Z(z), -lam(c, z)]); dp(z, [-g['jKj'], -v('bad', c, c2), -Z(z), -lam(c2, z)])
    if need & {'sS', 'stx'}:                                     # star configurations
        hcs = {}
        for t in atoms:                                          # hcs(t) <-> t = phi(X) for some high X (two-sided)
            hcs[t] = v('hcs', t); es = [eqv(bot, X_, t) for X_ in hi]; add([-hcs[t]] + es); [add([hcs[t], -e_]) for e_ in es]
        for m_ in two:
            am = [q for q in atoms if le[q][m_]]
            sw = []
            for t in am:                                         # sound witness that m_ is not a star: t outside S, no q of S below lambda(t)
                w = v('sw', m_, t); sw.append(w); add([-w, hcs[t]]); add([-w, -lam(t, m_)])
                for q in am: add([-w, -lam(q, m_), -LD(t, q)])
            for q0 in am: add([v('starF', m_), -Z(m_), -lam(q0, m_)] + sw)    # forced: star(m_) -> starF
            dp(m_, [-g['sS'], -v('starF', m_)])
            ss_ = v('ssel', m_); add([-ss_, Z(m_)]); add([-ss_] + [lam(q, m_) for q in am])    # selected exact star (STX)
            for t in am:
                ys = []
                for q in am:
                    y_ = v('sy', m_, t, q); ys.append(y_); add([-y_, lam(q, m_)]); add([-y_, LD(t, q)])
                add([-ss_, -hcs[t], lam(t, m_)] + ys)
            dp(m_, [-ss_])
        add([-g['stx']] + [v('ssel', m_) for m_ in two])
    for x in low:                                                # W0 (lands + Tb at every row of Z) and CG everywhere
        add([-g['w0'], -Z(x), lands(x)])
        if x != bot:
            for y in hi: add([-g['w0'], -Z(x)] + notle(x, y, x))
        add([-g['cgA'], -Z(x)] + [KK(x, d) for d in atoms if not le[d][x]])
    if need & {'fh', 'fhp', 'fr'}:                                     # FixHint: mu-fixed atoms (two-sided) and a selected bad pair
        fx = {}
        for q in atoms:
            fx[q] = v('fx', q); ps = []
            for p_ in low:
                w = v('fxp', q, p_); ps.append(w); add([-w, lam(q, p_)]); add([-w, -Z(p_)]); add([-w, eqv(bot, p_, q)])
                add([fx[q], -Z(q), -lam(q, p_), Z(p_), -eqv(bot, p_, q)])
            add([-fx[q], Z(q)]); add([-fx[q]] + ps)
        fs = []; fps = []
        for c, c2 in itertools.combinations(atoms, 2):
            w = v('fhsel', c, c2); fs.append(w); wp = v('fhpsel', c, c2); fps.append(wp)
            for w_ in (w, wp):
                add([-w_, col[c]]); add([-w_, col[c2]])
                for d in atoms: add([-w_, -KK(c, d), -KK(c2, d)])
            for q in atoms: add([-w, -fx[q], -LD(c, q)]); add([-w, -fx[q], -LD(c2, q)])
            add([-wp, -fx[c]]); add([-wp, -fx[c2]])
        add([-g['fh']] + fs); add([-g['fhp']] + fps)
        if 'fr' in need:                                         # FixReach: selected bad pair, forced K-closure of {c, c'} free of fixed atoms
            frs = []
            for c, c2 in itertools.combinations(atoms, 2):
                w = v('frsel', c, c2); frs.append(w); add([-w, col[c]]); add([-w, col[c2]])
                for d in atoms: add([-w, -KK(c, d), -KK(c2, d)])
                cl = {e: v('frcl', c, c2, e) for e in atoms}
                add([-w, cl[c]]); add([-w, cl[c2]])
                for e in atoms:
                    add([-cl[e], -fx[e]])
                    for e2 in atoms: add([-cl[e], -KK(e, e2), cl[e2]])
            add([-g['fr']] + frs)
    if 'J' in need:
        for e_ in range(n):''')
rep('''    DROPS = ('noNF',''', '''    DROPS = ('noStar', 'noNF',''')
# noStar world flag (encoding + checker)
rep('''        add([-g['stx']] + [v('ssel', m_) for m_ in two])''',
'''        add([-g['stx']] + [v('ssel', m_) for m_ in two])
        if 'noStar' in drop: [add([-v('starF', m_)]) for m_ in two]
        for m_ in two: add([-g['nS'], -v('starF', m_)])               # guard nS: no star configuration (witness required)
    if need & {'nK', 'yK'}:                                      # nK: no K-edge bad pair; yK: some bad pair that is not a K-edge
        nk = []
        for c, c2 in itertools.combinations(atoms, 2):
            add([-g['nK'], -v('bad', c, c2), -KK(c, c2)]); add([-g['nK'], -v('bad', c, c2), -KK(c2, c)])
            w = v('nksel', c, c2); nk.append(w); add([-w, col[c]]); add([-w, col[c2]]); add([-w, -KK(c, c2)]); add([-w, -KK(c2, c)])
            for d in atoms: add([-w, -KK(c, d), -KK(c2, d)])
        add([-g['yK']] + nk)''')
rep('''    Wbase = W; W = Wbase and ('noNF' in drop or _nofix)''', '''    Wbase = W; W = Wbase and ('noNF' in drop or _nofix)
    _hcs0 = {t for t in atoms if any(phi[X_] == t for X_ in hi)}
    def _star0(m):
        if not (m in Zs and h[m] == 2): return False
        S_ = [q for q in atoms if le[q][m] and lam(q) == m]
        return bool(S_) and all(lam(t) is not None and any(le[q][lam(t)] for q in S_) for t in _hcs0 if le[t][m] and t not in S_)
    if 'noStar' in drop: W = W and not any(_star0(m) for m in Z); Wbase = Wbase and not any(_star0(m) for m in Z)''')
# need must include star machinery when noStar is requested
rep('''        need = set().union(*(GUARDS[c] for c in COLS)); t0 = time.time()''',
'''        need = set().union(*(GUARDS[c] for c in COLS)) | ({'sS'} if 'noStar' in drop else set()); t0 = time.time()''')
rep('''    if not all(lam(c) is not None for c in cols):
        return {c: False for c in COLS_ALL}, dict(note='a colour row does not land')''',
'''    if not all(lam(c) is not None for c in cols):
        return {c: False for c in COLS_ALL}, dict(note='a colour row does not land', N=None, hd=None, Cm=0, viol=[], violIn={})''')
rep('''    col = dict(V0=W and st['hintfail'],''', '''    col = dict(V0=W and st['hintfail'],''')
# dump names: prefix ks_
rep('''        json.dump(ms, open(f'uc_{c}_''', '''        json.dump(ms, open(f'ks_{c}_''')
rep('''    print(f'uc_probe {COLS}''', '''    print(f'ks_probe (uc_probe @ ec35dbc + brief run 28 patch) {COLS}''')
s = s.replace('r"""', 'r"""BRIEF RUN 28 PATCH:\n' + __doc__ + '\n', 1)
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ks_probe.py'), 'w').write(s)
print('ks_probe.py written')
