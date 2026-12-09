# Brief run 34: build probes/ks_probe34.py = ks_probe.py @ c69f0c4 + columns RFX RFXn RFnP RDX RDXa.
# Every anchor is asserted to match exactly once.
import sys
SRC = '/home/user/mordor/experiments/amalgamation/ks_probe.py'
DST = '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes/ks_probe34.py'
s = open(SRC).read()

def sub(anchor, new):
    global s
    k = s.count(anchor); assert k == 1, (k, anchor[:80]); s = s.replace(anchor, new)

# ---- 1. definitional semantics in check() -------------------------------------------------
CHECK = r'''
    # ---- brief 34: ReflectPhi (RFX*) and ReducePhi (RDX*) -----------------------------------
    def _rmeet(a_, b_): return L.meet[a_][b_]
    def _rland(q_, w_):                                          # lambda of row q in F_w = F meet w on [bot, w]
        z_ = w_; seen = []
        while z_ not in seen:
            if h[z_] <= 2: return z_
            seen.append(z_); z_ = _rmeet(F[q_][z_], w_)
        return None
    def _muF(q_): return lam(q_) is not None and lam(q_) not in Zs and phi[lam(q_)] == q_
    def _rf(needP, needT):                                       # some (w, q): q mu-fixed in F_w, not mu-fixed in F
        for w_ in hi:
            if w_ == top or (needP and not le[phi[top]][w_]): continue
            for q_ in atoms:
                if q_ not in Zs or not le[q_][w_] or _muF(q_): continue
                if needT and not all(not le[_rmeet(F[q_][y_], w_)][q_] for y_ in hi if le[y_][w_]): continue
                p_ = _rland(q_, w_)
                if p_ is not None and _rmeet(phi[p_], w_) == q_: return True
        return False
    def _cut(w_, atomcut):                                       # phi(top) <= w and Tb_w at every row x of Z, bot < x <= w
        if not le[phi[top]][w_]: return False
        if atomcut and not all(le[F[q_][top]][w_] for q_ in Z if h[q_] == 1 and le[q_][w_]): return False
        return all(not le[_rmeet(F[x_][y_], w_)][x_] for x_ in Z if x_ != bot and le[x_][w_] for y_ in hi if le[y_][w_])
    _tbd = desc(bot); _nzb = [t_ for t_ in _tbd if t_ != bot]; _Nb = _tbd.index(_nzb[-1]) if _nzb else 0
    _nonbase = (_Nb >= 2 and len(cols) >= 3 and bool(bad) and bool(PJ)
                and not any(all(le[c_][x_] for c_ in cols) for x_ in Z))       # not N1, C>=3, hint fails, not Thin, not Bounded
    _his = [w_ for w_ in hi if w_ != top]
    col.update(RFX=W0all and _rf(True, True), RFXn=W0all and _rf(True, False), RFnP=W0all and _rf(False, True),
               RDX=W0all and _nonbase and bool(_his) and not any(_cut(w_, False) for w_ in _his),
               RDXa=W0all and _nonbase and bool(_his) and not any(_cut(w_, True) for w_ in _his))
    def _cutA(w_):                                               # atom cut: phi(top) <= w and Tb_w at every ATOM row of Z below w
        return le[phi[top]][w_] and all(not le[_rmeet(F[x_][y_], w_)][x_] for x_ in Z if h[x_] == 1 and le[x_][w_] for y_ in hi if le[y_][w_])
    col.update(NFN=_W0N and _nofix, NFA=_W0A and _nofix,
               RDA=_W0N and _nonbase and bool(_his) and not any(_cutA(w_) for w_ in _his),
               RDXN=_W0N and _nonbase and bool(_his) and not any(_cut(w_, False) for w_ in _his))
    def _cutF(w_):                                               # FixCut (atom part): every atom-row Tb_w violator is mu-fixed
        return le[phi[top]][w_] and all(x_ in _fxw or not le[_rmeet(F[x_][y_], w_)][x_] for x_ in Z if h[x_] == 1 and le[x_][w_] for y_ in hi if le[y_][w_])
    col.update(FXA=_W0N and _nonbase and bool(_his) and not any(_cutF(w_) for w_ in _his))
'''
sub("    viol = [m for m in Z if h[m] == 2 and lam(m) is not None and le[lam(m)][m]]\n",
    CHECK + "    viol = [m for m in Z if h[m] == 2 and lam(m) is not None and le[lam(m)][m]]\n")

# ---- 2. column names and guards -------------------------------------------------------------
sub("COLS_ALL = ('UFX', ", "COLS_ALL = ('RFX', 'RFXn', 'RFnP', 'RDX', 'RDXa', 'NFN', 'NFA', 'RDA', 'RDXN', 'FXA', 'UFX', ")
sub("def encode(L, need, nge=None, drop=frozenset()):\n",
    "GUARDS.update(RFX={'w0', 'rfx', 'rfP', 'rfT'}, RFXn={'w0', 'rfx', 'rfP'}, RFnP={'w0', 'rfx', 'rfT'},\n"
    "              RDX={'w0', 'H', 'rd3', 'rdn', 'rdx'}, RDXa={'w0', 'H', 'rd3', 'rdn', 'rda'},\n"
    "              NFN={'w0L', 'w0A', 'nsl', 'NF'}, NFA={'w0L', 'w0A', 'NF'}, RDA={'w0L', 'w0A', 'nsl', 'H', 'rd3', 'rdn', 'rdA'},\n"
    "              RDXN={'w0L', 'w0A', 'nsl', 'H', 'rd3', 'rdn', 'rdx'}, FXA={'w0L', 'w0A', 'nsl', 'H', 'rd3', 'rdn', 'rdF'})\n\n"
    "def encode(L, need, nge=None, drop=frozenset()):\n")
sub("'wsc', 'ke2', 'ufx', 'ufm'): g[k_] = v('guard', k_)\n",
    "'wsc', 'ke2', 'ufx', 'ufm', 'rfx', 'rfP', 'rfT', 'rd3', 'rdn', 'rdx', 'rda', 'rdA', 'rdF'): g[k_] = v('guard', k_)\n")

# ---- 3. encoding ----------------------------------------------------------------------------
ENC = r'''
    hiW = [w_ for w_ in hi if w_ != top]
    if need & {'rfx', 'rfP', 'rfT'}:                             # brief 34 ReflectPhi: selected high w < top, selected atom q of Z
        ws = {w_: v('rws', w_) for w_ in hiW}; qs = {q_: v('rqs', q_) for q_ in atoms}
        add([-g['rfx']] + list(ws.values())); add([-g['rfx']] + list(qs.values()))
        for a_, b_ in itertools.combinations(hiW, 2): add([-ws[a_], -ws[b_]])
        for a_, b_ in itertools.combinations(atoms, 2): add([-qs[a_], -qs[b_]])
        for q_ in atoms:
            add([-qs[q_], Z(q_)])
            for w_ in hiW:
                if not le[q_][w_]: add([-qs[q_], -ws[w_]])
        def mw(u):                                               # u <= selected w
            if u == bot: return T
            k = ('rmw', u)
            if k not in V:
                x_ = v(*k)
                for w_ in hiW: add([-ws[w_], x_ if le[u][w_] else -x_])
            return V[k]
        def rr(y, u):                                            # u <= F(q_sel, y)
            if u == bot: return T
            k = ('rr', y, u)
            if k not in V:
                x_ = v(*k)
                for q_ in atoms: add([-qs[q_], -b(q_, y, u), x_]); add([-qs[q_], b(q_, y, u), -x_])
            return V[k]
        def Dw(j, u):                                            # u <= j-th element of the descent of row q in F_w, from w
            if u == bot: return T
            if j == 0: return mw(u)
            return v('rDw', j, u)
        def ew(j, z):                                            # that element is z
            k = ('rew', j, z)
            if k not in V:
                x_ = v(*k); ups = [Dw(j, z2) for z2 in L.covers_up[z]]
                add([-x_, Dw(j, z)]); [add([-x_, -q]) for q in ups]; add([x_, -Dw(j, z)] + ups)
            return V[k]
        for j in range(NJ):
            for u in range(n):
                if u == bot: continue
                add([-Dw(j + 1, u), mw(u)])
                for z in range(n):
                    ez = ew(j, z); add([-ez, -rr(z, u), -mw(u), Dw(j + 1, u)]); add([-ez, -Dw(j + 1, u), rr(z, u)])
        def loww(j):
            k = ('rlow', j)
            if k not in V:
                x_ = v(*k); ds = [Dw(j, u) for u in h3]; [add([-x_, -q]) for q in ds]; add([x_] + ds)
            return V[k]
        add([-g['rfx'], loww(NJ)])                               # the restricted row lands
        fw = {p_: v('rfw', p_) for p_ in low}                    # phi(p) meet w = q_sel
        for j in range(1, NJ + 1):
            for p_ in low:
                add([-g['rfx'], loww(j - 1), -loww(j), -ew(j, p_), fw[p_]])
        for p_ in low:
            for u in range(n):
                if u == bot: continue
                if h[u] >= 2: add([-fw[p_], -mw(u), -b(bot, p_, u)])
                else: add([-fw[p_], -mw(u), qs[u], -b(bot, p_, u)])
            for q_ in atoms: add([-fw[p_], -qs[q_], b(bot, p_, q_)])
        for q_ in atoms:                                         # q_sel is not mu-fixed in F
            for p_ in low: add([-g['rfx'], -qs[q_], -lam(q_, p_), Z(p_), -eqv(bot, p_, q_)])
        for u in range(n):                                       # rfP: phi(top) <= w
            if u != bot: add([-g['rfP'], -b(bot, top, u), mw(u)])
        for w_ in hiW:                                           # rfT: Tb_w at q_sel
            for y in hi:
                if not le[y][w_]: continue
                for q_ in atoms:
                    if le[q_][w_]: add([-g['rfT'], -ws[w_], -qs[q_]] + [b(q_, y, u) for u in range(n) if le[u][w_] and h[u] <= 2 and u not in (bot, q_)])
    if need & {'rd3', 'rdn', 'rdx', 'rda', 'rdA', 'rdF'}:
        nf = {}
        for x_ in atoms:                                         # nf(x): row x is not mu-fixed (sound direction)
            nf[x_] = v('rnf', x_)
            for p_ in low: add([-nf[x_], -lam(x_, p_), Z(p_), -eqv(bot, p_, x_)])                     # brief 34 ReducePhi: non-base and no Tb-clean cut
        for c, c2 in itertools.combinations(atoms, 2):           # rd3: >= 3 colours (beside the selected bad pair)
            add([-g['rd3'], -v('sel', c, c2)] + [col[e_] for e_ in atoms if e_ not in (c, c2)])
        add([-g['rdn']] + ([D(bot, 2, a_) for a_ in atoms] if NJ >= 2 else []))   # rdn: N >= 2 (t_2 != bot)
        if not hiW: add([-g['rdx']]); add([-g['rda']]); add([-g['rdA']]); add([-g['rdF']])
        for w_ in hiW:
            notP = [b(bot, top, u) for u in range(n) if not le[u][w_]]
            tvs = []
            for x_ in low:
                if x_ == bot or not le[x_][w_]: continue
                for y in hi:
                    if not le[y][w_]: continue
                    t_ = v('rtv', w_, x_, y); tvs.append(t_); add([-t_, Z(x_)])
                    for u in range(n):
                        if le[u][w_] and h[u] <= 3 and not le[u][x_]: add([-t_, -b(x_, y, u)])
            acs = []
            for q_ in atoms:
                if not le[q_][w_]: continue
                a_ = v('rac', w_, q_); acs.append(a_); add([-a_, Z(q_)]); add([-a_] + [b(q_, top, u) for u in range(n) if not le[u][w_]])
            add([-g['rdx']] + notP + tvs); add([-g['rda']] + notP + tvs + acs)
            tva = []; tvf = []                                   # rdA: some ATOM row of Z below w fails Tb_w
            for x_ in atoms:
                if not le[x_][w_]: continue
                for y in hi:
                    if not le[y][w_]: continue
                    t_ = v('rta', w_, x_, y); tva.append(t_); add([-t_, Z(x_)]); tvf.append(v('rtf', w_, x_, y)); add([-tvf[-1], t_]); add([-tvf[-1], nf[x_]])
                    for u in range(n):
                        if le[u][w_] and h[u] <= 2 and u not in (bot, x_): add([-t_, -b(x_, y, u)])
            add([-g['rdA']] + notP + tva); add([-g['rdF']] + notP + tvf)
'''
sub("    if nge is not None: add(", ENC + "    if nge is not None: add(")
s = s.replace("print(f'ks_probe (uc_probe @ ec35dbc + brief run 28 patch)", "print(f'ks_probe34 (ks_probe @ c69f0c4 + brief run 34 patch: RFX RFXn RFnP RDX RDXa NFN NFA RDA RDXN FXA)")
assert 'ks_probe34 (' in s
open(DST, 'w').write(s); print('wrote', DST)
