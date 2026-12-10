# brief run 35: patch probes/ks35.py (a verbatim copy of brief335/probes/ks_probe34.py) with columns RTC (lead) and
# RDAc (calibrated mutant).  Every anchor must match exactly once.  Run:  python3 patch35.py ks35.py
import sys
P = sys.argv[1]; s = open(P).read()
def rep(old, new):
    global s
    k = s.count(old); assert k == 1, (k, old[:80]); s = s.replace(old, new)

# 1. guard literals
rep("'rd3', 'rdn', 'rdx', 'rda', 'rdA', 'rdF'): g[k_] = v('guard', k_)",
    "'rd3', 'rdn', 'rdx', 'rda', 'rdA', 'rdF', 'rdc', 'rdT'): g[k_] = v('guard', k_)")
rep("    if need & {'rd3', 'rdn', 'rdx', 'rda', 'rdA', 'rdF'}:\n",
    "    if need & {'rd3', 'rdn', 'rdx', 'rda', 'rdA', 'rdF', 'rdc', 'rdT'}:\n"
    "        pcs = []; _t2 = {}; _s2 = {}; _nl = {}\n"
    "        def nl(c_):                                              # brief 35: no line of Z above atom c\n"
    "            if c_ not in _nl:\n"
    "                _nl[c_] = v('rnl', c_)\n"
    "                for m_ in two:\n"
    "                    if le[c_][m_]: add([-_nl[c_], -Z(m_)])\n"
    "            return _nl[c_]\n"
    "        def t2(m_, y, u):                                        # line m of Z with u not <= F(m, y)\n"
    "            if (m_, y, u) not in _t2:\n"
    "                _t2[m_, y, u] = x_ = v('rt2', m_, y, u); add([-x_, Z(m_)]); add([-x_, -b(m_, y, u)])\n"
    "            return _t2[m_, y, u]\n"
    "        def s2(c_, y, u):                                        # c has no line of Z above and u not <= F(c, y)\n"
    "            if (c_, y, u) not in _s2:\n"
    "                _s2[c_, y, u] = x_ = v('rs2', c_, y, u); add([-x_, nl(c_)]); add([-x_, -b(c_, y, u)])\n"
    "            return _s2[c_, y, u]\n")
rep("        if not hiW: add([-g['rdx']]); add([-g['rda']]); add([-g['rdA']]); add([-g['rdF']])\n",
    "        if not hiW: add([-g['rdx']]); add([-g['rda']]); add([-g['rdA']]); add([-g['rdF']]); add([-g['rdc']]); add([-g['rdT']])\n")
# 2. per-w clauses: rdc (some candidate cut) and rdT (no candidate cut is an atom cut of F^T)
rep("            add([-g['rdA']] + notP + tva); add([-g['rdF']] + notP + tvf)\n",
    "            add([-g['rdA']] + notP + tva); add([-g['rdF']] + notP + tvf)\n"
    "            pcw = v('rpc', w_); pcs.append(pcw)                     # rdc: phi(top) <= w\n"
    "            for u in range(n):\n"
    "                if not le[u][w_]: add([-pcw, -b(bot, top, u)])\n"
    "            tts = []                                              # rdT: some atom c of Z below w, high y <= w, F^T(c,y) ^ w <= c\n"
    "            for c_ in atoms:\n"
    "                if not le[c_][w_]: continue\n"
    "                lines_ = [m_ for m_ in two if le[c_][m_]]\n"
    "                for y in hi:\n"
    "                    if not le[y][w_]: continue\n"
    "                    t_ = v('rtt', w_, c_, y); tts.append(t_); add([-t_, Z(c_)])\n"
    "                    for u in range(n):\n"
    "                        if le[u][w_] and h[u] <= 2 and u not in (bot, c_): add([-t_] + [t2(m_, y, u) for m_ in lines_] + [s2(c_, y, u)])\n"
    "            add([-g['rdT']] + notP + tts)\n"
    "        add([-g['rdc']] + pcs)\n")
# 3. definitional semantics in check()
rep("    col.update(FXA=_W0N and _nonbase and bool(_his) and not any(_cutF(w_) for w_ in _his))\n",
    "    col.update(FXA=_W0N and _nonbase and bool(_his) and not any(_cutF(w_) for w_ in _his))\n"
    "    def _FT(c_, y_):                                             # brief 35: top normal form row of atom c of Z\n"
    "        ls_ = [m_ for m_ in Z if h[m_] == 2 and le[c_][m_]]\n"
    "        if not ls_: return F[c_][y_]\n"
    "        r_ = top\n"
    "        for m_ in ls_: r_ = L.meet[r_][F[m_][y_]]\n"
    "        return r_\n"
    "    def _cutT(w_):                                               # atom cut of F^T: phi(top) <= w, Tb_w for F^T at atoms of Z below w\n"
    "        return le[phi[top]][w_] and all(not le[_rmeet(_FT(x_, y_), w_)][x_] for x_ in Z if h[x_] == 1 and le[x_][w_] for y_ in hi if le[y_][w_])\n"
    "    _hasc = any(le[phi[top]][w_] for w_ in _his)\n"
    "    col.update(RTC=W0all and _nonbase and _hasc and not any(_cutT(w_) for w_ in _his),\n"
    "               RDAc=W0all and _nonbase and _hasc and not any(_cutA(w_) for w_ in _his))\n")
rep("COLS_ALL = ('RFX', ", "COLS_ALL = ('RTC', 'RDAc', 'RFX', ")
rep("RDXN={'w0L', 'w0A', 'nsl', 'H', 'rd3', 'rdn', 'rdx'}, FXA={'w0L', 'w0A', 'nsl', 'H', 'rd3', 'rdn', 'rdF'})\n",
    "RDXN={'w0L', 'w0A', 'nsl', 'H', 'rd3', 'rdn', 'rdx'}, FXA={'w0L', 'w0A', 'nsl', 'H', 'rd3', 'rdn', 'rdF'})\n"
    "GUARDS.update(RTC={'w0', 'H', 'rd3', 'rdn', 'rdc', 'rdT'}, RDAc={'w0', 'H', 'rd3', 'rdn', 'rdc', 'rdA'})\n")
rep("print(f'ks_probe34 (ks_probe @ c69f0c4 + brief run 34 patch: RFX RFXn RFnP RDX RDXa NFN NFA RDA RDXN FXA) {COLS}",
    "print(f'ks35 (ks_probe34 + brief run 35 patch: RTC RDAc; RTC SAT = W0 non-base model with a candidate cut and NO candidate cut that is an atom cut of F^T; RDAc SAT = same with F in place of F^T) {COLS}")
open(P, 'w').write(s); print('patched', P)
