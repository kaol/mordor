# brief run 36: build evf36.py from ks35.py (brief run 35's tester, copied unchanged into this directory).
# Every anchor must match exactly once (asserted).
#
# NEW COLUMNS (world W0 = guard w0: every row of Z lands, Tb at every row of Z; run with noCG noPJ noUnb to drop the
# tester's standing W extras; NoFix is NOT imposed by any new column):
#   an envN violator at w is (c, y): w a candidate cut (w high, w != top, phi(top) <= w), c an atom of Z below w, y high
#   <= w, envN(c, y) meet w <= c, where envN(c, y) = meet of the descent envelopes E_m(y) of the lines m of Z above c,
#   or E_c(y) if there is none; E_x(y) = meet{u_{j+1}(x) : y <= u_j(x)}.
#   EVv   SAT = some envN violator (c, y) with >= 2 lines of Z above c          (hypothesis models of the open case)
#   EVR   SAT = some envN violator (c, y) with lines of Z above c, such that NO line m of Z above c has
#         lambda(m) meet w <= c with lambda(m) not a line of Z above c           (the residual case EnvViolFix2's hypothesis:
#         SAT = LineDip fails)
#   EVF   SAT = some envN violator (c, y) with c NOT mu-fixed                    (SAT = EnvViolFix fails; LEAD)
#   EVT   SAT = some F^T violator (c, y) (F^T(c, y) = meet of F(m, y) over the lines m of Z above c, F(c, y) if none)
#         with >= 2 lines of Z above c and c NOT mu-fixed                        (calibrated mutant: F^T in place of envN)
#   EVM   SAT = some F violator (c, y) with c NOT mu-fixed  (= §339 VFc, refuted s339_violator_notfixed_width_h8; calibration)
#   EVF2  SAT = some envN violator (c, y) with >= 2 lines of Z above c, in the residual case (EVR's condition), c NOT
#         mu-fixed.  EVF SAT <=> EVF2 SAT by the Lean lemmas envViol_fixed_lineFree / envViol_fixed_viaLine (implied guards);
#         per-cut selectors evf2w(w) for a split run (evfsplit.py)
#   MXC   RN4 world (W0 + NSL, non-base, a candidate cut; NoFix dropped) and EVERY maximal candidate cut (= high coatom
#         above phi(top)) has an envN violator                                   (SAT = MaxCut fails; programme 2)
#   AMX   RN4 world and SOME maximal candidate cut has an envN violator          (SAT = AllMax fails; mutant of MXC)
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, 'ks35.py')).read()

def rep(a, b):
    global src
    assert src.count(a) == 1, ('anchor count', src.count(a), a[:80])
    src = src.replace(a, b)

hdr = open(__file__).read().split('import sys, os')[0]
src = hdr.replace('# brief run 36: build evf36.py from ks35.py', '# brief run 36: evf36.py, built by patch36.py from ks35.py') + src

# 1. guards
rep("'rdc', 'rdT', 'rN5', 'rN4'): g[k_] = v('guard', k_)",
    "'rdc', 'rdT', 'rN5', 'rN4', 'evv', 'evr', 'evf', 'evt', 'evm', 'evf2', 'mxc', 'amx'): g[k_] = v('guard', k_)")

# 2. SAT encoding, inserted before the N >= nge line
rep("    if nge is not None: add([D(bot, nge, a) for a in atoms] if nge <= NJ else [-T])   # N >= nge: t_nge != bot",
r'''    if need & {'evv', 'evr', 'evf', 'evt', 'evm', 'evf2', 'mxc', 'amx'}:          # brief run 36
        hiW_ = [w_ for w_ in hi if w_ != top]
        _q = {}
        def nenv_(x_, y, u):                                     # some j: y <= u_j(x) and u not <= u_{j+1}(x)  (=> u not <= E_x(y))
            qs_ = []
            for j in range(NJ):
                q_ = v('evq', x_, j, y, u); qs_.append(q_); add([-q_, D(x_, j, y)]); add([-q_, -D(x_, j + 1, u)])
            return qs_
        _nl2 = {}
        def nl_(c_):                                             # no line of Z above c
            if c_ not in _nl2:
                _nl2[c_] = v('evnl', c_)
                for m_ in two:
                    if le[c_][m_]: add([-_nl2[c_], -Z(m_)])
            return _nl2[c_]
        _c = {}
        def cache(k, mk):
            if k not in _c: _c[k] = mk()
            return _c[k]
        def eN(m_, y, u):                                        # line m of Z, u not <= E_m(y)
            def mk():
                x_ = v('eve', m_, y, u); add([-x_, Z(m_)]); add([-x_] + nenv_(m_, y, u)); return x_
            return cache(('eN', m_, y, u), mk)
        def sN(c_, y, u):                                        # c line-free, u not <= E_c(y)
            def mk():
                x_ = v('evs', c_, y, u); add([-x_, nl_(c_)]); add([-x_] + nenv_(c_, y, u)); return x_
            return cache(('sN', c_, y, u), mk)
        def eT(m_, y, u):                                        # line m of Z, u not <= F(m, y)
            def mk():
                x_ = v('evet', m_, y, u); add([-x_, Z(m_)]); add([-x_, -b(m_, y, u)]); return x_
            return cache(('eT', m_, y, u), mk)
        def sT(c_, y, u):                                        # c line-free, u not <= F(c, y)
            def mk():
                x_ = v('evst', c_, y, u); add([-x_, nl_(c_)]); add([-x_, -b(c_, y, u)]); return x_
            return cache(('sT', c_, y, u), mk)
        def pc_(w_):                                             # phi(top) <= w
            def mk():
                x_ = v('evpc', w_)
                for u in range(n):
                    if not le[u][w_]: add([-x_, -b(bot, top, u)])
                return x_
            return cache(('pc', w_), mk)
        def viol_(kind, w_, c_, y):                              # (c, y) is a violator of kind N / T / F at the cut w
            def mk():
                x_ = v('evt', kind, w_, c_, y); add([-x_, Z(c_)]); add([-x_, pc_(w_)])
                lines_ = [m_ for m_ in two if le[c_][m_]]
                for u in range(n):
                    if le[u][w_] and h[u] <= 2 and u not in (bot, c_):
                        if kind == 'N': add([-x_] + [eN(m_, y, u) for m_ in lines_] + [sN(c_, y, u)])
                        elif kind == 'T': add([-x_] + [eT(m_, y, u) for m_ in lines_] + [sT(c_, y, u)])
                        else: add([-x_, -b(c_, y, u)])
                return x_
            return cache(('viol', kind, w_, c_, y), mk)
        def two_(c_):                                            # >= 2 lines of Z above c
            def mk():
                x_ = v('ev2', c_); ps = []
                for m1, m2 in itertools.combinations([m_ for m_ in two if le[c_][m_]], 2):
                    p_ = v('ev2p', c_, m1, m2); ps.append(p_); add([-p_, Z(m1)]); add([-p_, Z(m2)])
                add([-x_] + ps); return x_
            return cache(('two', c_), mk)
        def nfix_(c_):                                           # c not mu-fixed (sound direction)
            def mk():
                x_ = v('evnf', c_)
                for p_ in low: add([-x_, -lam(c_, p_), Z(p_), -eqv(bot, p_, c_)])
                return x_
            return cache(('nf', c_), mk)
        def resid_(w_, c_):                                      # c has a line of Z above; no line m of Z above c dips:
            def mk():                                            # lambda(m) meet w <= c with lambda(m) not a line of Z above c
                x_ = v('evr', w_, c_); lines_ = [m_ for m_ in two if le[c_][m_]]
                add([-x_] + [Z(m_) for m_ in lines_])
                for m_ in lines_:
                    nd = [LD(m_, u) for u in range(n) if le[u][w_] and h[u] <= 2 and u not in (bot, c_)]
                    ql = []
                    for m2 in lines_:
                        if m2 != m_:
                            q_ = v('evrl', m_, m2); ql.append(q_); add([-q_, lam(m_, m2)]); add([-q_, Z(m2)])
                    add([-x_, -Z(m_)] + nd + ql)
                return x_
            return cache(('resid', w_, c_), mk)
        sels = {k: [] for k in ('evv', 'evr', 'evf', 'evt', 'evm', 'evf2')}; selw = {}
        for w_ in hiW_:
            for c_ in atoms:
                if not le[c_][w_]: continue
                for y in hi:
                    if not le[y][w_]: continue
                    if 'evv' in need:
                        s_ = v('evsel', 'evv', w_, c_, y); sels['evv'].append(s_); add([-s_, viol_('N', w_, c_, y)]); add([-s_, two_(c_)])
                    if 'evr' in need:
                        s_ = v('evsel', 'evr', w_, c_, y); sels['evr'].append(s_); add([-s_, viol_('N', w_, c_, y)]); add([-s_, resid_(w_, c_)])
                    if 'evf' in need:
                        s_ = v('evsel', 'evf', w_, c_, y); sels['evf'].append(s_); add([-s_, viol_('N', w_, c_, y)]); add([-s_, nfix_(c_)])
                    if 'evt' in need:
                        s_ = v('evsel', 'evt', w_, c_, y); sels['evt'].append(s_); add([-s_, viol_('T', w_, c_, y)]); add([-s_, two_(c_)]); add([-s_, nfix_(c_)])
                    if 'evf2' in need:
                        s_ = v('evsel', 'evf2', w_, c_, y); sels['evf2'].append(s_); selw.setdefault(w_, []).append(s_)
                        add([-s_, viol_('N', w_, c_, y)]); add([-s_, two_(c_)]); add([-s_, resid_(w_, c_)]); add([-s_, nfix_(c_)])
                    if 'evm' in need:
                        s_ = v('evsel', 'evm', w_, c_, y); sels['evm'].append(s_); add([-s_, viol_('F', w_, c_, y)]); add([-s_, nfix_(c_)])
        for k, l_ in sels.items():
            if k in need: add([-g[k]] + l_)
        for w_ in hiW_:                                          # per-cut selectors (split runs)
            if 'evf2' in need: add([-v('evf2w', w_)] + selw.get(w_, []))
        if need & {'mxc', 'amx'}:                                 # maximal candidate cuts = high coatoms above phi(top)
            coat = [w_ for w_ in hiW_ if not any(w2 != w_ and w2 != top and le[w_][w2] for w2 in range(n))]
            am = []
            for w_ in coat:
                vs = [viol_('N', w_, c_, y) for c_ in atoms if le[c_][w_] for y in hi if le[y][w_]]
                notP = [b(bot, top, u) for u in range(n) if not le[u][w_]]
                add([-g['mxc']] + notP + vs)                      # every maximal cut (above phi(top)) has a violator
                a_ = v('evam', w_); am.append(a_); add([-a_] + vs)
            add([-g['amx']] + am)
    if nge is not None: add([D(bot, nge, a) for a in atoms] if nge <= NJ else [-T])   # N >= nge: t_nge != bot''')

# 3. definitional replay (check), inserted after the RN4 column block
rep("    col.update(RTC=W0all and _nonbase and _hasc and not any(_cutT(w_) for w_ in _his),",
r'''    # ---- brief run 36: EnvViolFix columns (definitions, no SAT) ----
    def _evlines(c_): return [m_ for m_ in Z if h[m_] == 2 and le[c_][m_]]
    def _evviol(kind):
        out = []
        for w_ in _his:
            if not le[phi[top]][w_]: continue
            for c_ in atoms:
                if c_ not in Zs or not le[c_][w_]: continue
                for y_ in hi:
                    if not le[y_][w_]: continue
                    val = _FN(c_, y_, True) if kind == 'N' else (_FT(c_, y_) if kind == 'T' else F[c_][y_])
                    if le[_rmeet(val, w_)][c_]: out.append((w_, c_, y_))
        return out
    _vN = _evviol('N'); _vT = _evviol('T'); _vF = _evviol('F')
    def _resid(w_, c_):
        ls_ = _evlines(c_)
        return bool(ls_) and not any(lam(m_) is not None and le[_rmeet(lam(m_), w_)][c_] and lam(m_) not in ls_ for m_ in ls_)
    _maxc = [w_ for w_ in _his if not any(w2 != w_ and w2 != top and le[w_][w2] for w2 in range(n)) and le[phi[top]][w_]]
    _vNw = {w_ for w_, _, _ in _vN}
    col.update(EVv=W0all and any(len(_evlines(c_)) >= 2 for w_, c_, y_ in _vN),
               EVR=W0all and any(_resid(w_, c_) for w_, c_, y_ in _vN),
               EVF=W0all and any(not _muF(c_) for w_, c_, y_ in _vN),
               EVT=W0all and any(len(_evlines(c_)) >= 2 and not _muF(c_) for w_, c_, y_ in _vT),
               EVM=W0all and any(not _muF(c_) for w_, c_, y_ in _vF),
               EVF2=W0all and any(len(_evlines(c_)) >= 2 and _resid(w_, c_) and not _muF(c_) for w_, c_, y_ in _vN),
               MXC=W0all and _nslA and _nonbase and _hasc and all(w_ in _vNw for w_ in _maxc),
               AMX=W0all and _nslA and _nonbase and _hasc and any(w_ in _vNw for w_ in _maxc))
    col.update(RTC=W0all and _nonbase and _hasc and not any(_cutT(w_) for w_ in _his),''')

# 4. column registry and guards
rep("COLS_ALL = ('RN5',", "COLS_ALL = ('EVv', 'EVR', 'EVF', 'EVT', 'EVM', 'EVF2', 'MXC', 'AMX', 'RN5',")
rep("GUARDS.update(RTC={'w0', 'H', 'rd3', 'rdn', 'rdc', 'rdT'}, RDAc={'w0', 'H', 'rd3', 'rdn', 'rdc', 'rdA'})",
    "GUARDS.update(RTC={'w0', 'H', 'rd3', 'rdn', 'rdc', 'rdT'}, RDAc={'w0', 'H', 'rd3', 'rdn', 'rdc', 'rdA'})\n"
    "GUARDS.update(EVv={'w0', 'evv'}, EVR={'w0', 'evr'}, EVF={'w0', 'evf'}, EVT={'w0', 'evt'}, EVM={'w0', 'evm'}, EVF2={'w0', 'evf2'},\n"
    "              MXC={'w0', 'nsl', 'H', 'rd3', 'rdn', 'rdc', 'mxc'}, AMX={'w0', 'nsl', 'H', 'rd3', 'rdn', 'rdc', 'amx'})")

# 5. banner
rep("print(f'ks35 (ks_probe34 + brief run 35 patches:",
    "print(f'evf36 (brief run 36: EVv SAT = W0 + some envN violator at a candidate cut under >= 2 lines of Z; EVR SAT = some envN violator under lines of Z none of whose landings dips (lambda(m) ^ w <= c, lambda(m) not a line above c) [LineDip fails]; EVF SAT = some envN violator NOT mu-fixed [EnvViolFix fails]; EVT SAT = some F^T violator under >= 2 lines NOT mu-fixed [mutant]; EVM SAT = some F violator NOT mu-fixed [VFc, calibration]; MXC SAT = RN4 world and every maximal candidate cut has an envN violator [MaxCut fails]; AMX SAT = RN4 world and some maximal candidate cut has one [AllMax fails, mutant]) + ks35 (ks_probe34 + brief run 35 patches:")

open(os.path.join(HERE, 'evf36.py'), 'w').write(src)
print('wrote evf36.py', len(src))
