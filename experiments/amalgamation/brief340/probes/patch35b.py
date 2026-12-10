# brief run 35, second patch of probes/ks35.py (after patch35.py): columns RN5 (lead after RTC fell), RN4, and the
# calibrated mutant RTCn (= RTC + NSL guard; RTC is refuted on H12, run 1).  Every anchor must match exactly once.
#   env(x, y) = meet { u_{j+1}(x) : y <= u_j(x) }   (u_j(x) = row-x descent from top: the Normalize.lean envelope sInf succSet)
#   N5 = T o nrm : line rows of Z -> env (nrm);  atom c of Z with a line of Z above -> meet of those lines' env rows;
#                  line-free atom rows unchanged.            RN5 SAT = no candidate cut is an atom cut of N5.
#   N4 : as N5, and line-free atom rows -> env as well.     RN4 SAT = no candidate cut is an atom cut of N4.
import sys
P = sys.argv[1]; s = open(P).read()
def rep(old, new):
    global s
    k = s.count(old); assert k == 1, (k, old[:80]); s = s.replace(old, new)
rep("'rdA', 'rdF', 'rdc', 'rdT'): g[k_] = v('guard', k_)", "'rdA', 'rdF', 'rdc', 'rdT', 'rN5', 'rN4'): g[k_] = v('guard', k_)")
rep("    if need & {'rd3', 'rdn', 'rdx', 'rda', 'rdA', 'rdF', 'rdc', 'rdT'}:\n",
    "    if need & {'rd3', 'rdn', 'rdx', 'rda', 'rdA', 'rdF', 'rdc', 'rdT', 'rN5', 'rN4'}:\n"
    "        _e2 = {}; _s4 = {}\n"
    "        def nenv(x_, y, u):                                      # u not <= env(x, y): some j < NJ, y <= u_j(x), u not <= u_{j+1}(x)\n"
    "            qs_ = []\n"
    "            for j in range(NJ):\n"
    "                q_ = v('rq', x_, j, y, u); qs_.append(q_); add([-q_, D(x_, j, y)]); add([-q_, -D(x_, j + 1, u)])\n"
    "            return qs_\n"
    "        def e2(m_, y, u):                                        # line m of Z with u not <= env(m, y)\n"
    "            if (m_, y, u) not in _e2:\n"
    "                _e2[m_, y, u] = x_ = v('re2', m_, y, u); add([-x_, Z(m_)]); add([-x_] + nenv(m_, y, u))\n"
    "            return _e2[m_, y, u]\n"
    "        def s4(c_, y, u):                                        # c has no line of Z above and u not <= env(c, y)\n"
    "            if (c_, y, u) not in _s4:\n"
    "                _s4[c_, y, u] = x_ = v('rs4', c_, y, u); add([-x_, nl(c_)]); add([-x_] + nenv(c_, y, u))\n"
    "            return _s4[c_, y, u]\n")
rep("        if not hiW: add([-g['rdx']]); add([-g['rda']]); add([-g['rdA']]); add([-g['rdF']]); add([-g['rdc']]); add([-g['rdT']])\n",
    "        if not hiW: add([-g['rdx']]); add([-g['rda']]); add([-g['rdA']]); add([-g['rdF']]); add([-g['rdc']]); add([-g['rdT']]); add([-g['rN5']]); add([-g['rN4']])\n")
rep("            add([-g['rdT']] + notP + tts)\n",
    "            add([-g['rdT']] + notP + tts)\n"
    "            t5s = []; t4s = []                                    # rN5 / rN4: some atom c of Z below w, high y <= w, N(c,y) ^ w <= c\n"
    "            for c_ in atoms:\n"
    "                if not le[c_][w_]: continue\n"
    "                lines_ = [m_ for m_ in two if le[c_][m_]]\n"
    "                for y in hi:\n"
    "                    if not le[y][w_]: continue\n"
    "                    if 'rN5' in need:\n"
    "                        t_ = v('rt5', w_, c_, y); t5s.append(t_); add([-t_, Z(c_)])\n"
    "                        for u in range(n):\n"
    "                            if le[u][w_] and h[u] <= 2 and u not in (bot, c_): add([-t_] + [e2(m_, y, u) for m_ in lines_] + [s2(c_, y, u)])\n"
    "                    if 'rN4' in need:\n"
    "                        t_ = v('rt4', w_, c_, y); t4s.append(t_); add([-t_, Z(c_)])\n"
    "                        for u in range(n):\n"
    "                            if le[u][w_] and h[u] <= 2 and u not in (bot, c_): add([-t_] + [e2(m_, y, u) for m_ in lines_] + [s4(c_, y, u)])\n"
    "            add([-g['rN5']] + notP + t5s); add([-g['rN4']] + notP + t4s)\n")
rep("    _hasc = any(le[phi[top]][w_] for w_ in _his)\n",
    "    _hasc = any(le[phi[top]][w_] for w_ in _his)\n"
    "    def _env(x_, y_):                                            # sInf succSet F x y\n"
    "        d_ = desc(x_); r_ = top\n"
    "        for t_ in d_:\n"
    "            if le[y_][t_]: r_ = L.meet[r_][F[x_][t_]]\n"
    "        return r_\n"
    "    def _FN(c_, y_, own):\n"
    "        ls_ = [m_ for m_ in Z if h[m_] == 2 and le[c_][m_]]\n"
    "        if not ls_: return _env(c_, y_) if own else F[c_][y_]\n"
    "        r_ = top\n"
    "        for m_ in ls_: r_ = L.meet[r_][_env(m_, y_)]\n"
    "        return r_\n"
    "    def _cutN(w_, own):\n"
    "        return le[phi[top]][w_] and all(not le[_rmeet(_FN(x_, y_, own), w_)][x_] for x_ in Z if h[x_] == 1 and le[x_][w_] for y_ in hi if le[y_][w_])\n"
    "    _nslA = all(dp(m_) for m_ in Z if h[m_] == 2)\n"
    "    col.update(RN5=W0all and _nslA and _nonbase and _hasc and not any(_cutN(w_, False) for w_ in _his),\n"
    "               RN4=W0all and _nslA and _nonbase and _hasc and not any(_cutN(w_, True) for w_ in _his),\n"
    "               RTCn=W0all and _nslA and _nonbase and _hasc and not any(_cutT(w_) for w_ in _his))\n")
rep("COLS_ALL = ('RTC', 'RDAc', ", "COLS_ALL = ('RN5', 'RN4', 'RTCn', 'RTC', 'RDAc', ")
rep("GUARDS.update(RTC={'w0', 'H', 'rd3', 'rdn', 'rdc', 'rdT'}, RDAc={'w0', 'H', 'rd3', 'rdn', 'rdc', 'rdA'})\n",
    "GUARDS.update(RTC={'w0', 'H', 'rd3', 'rdn', 'rdc', 'rdT'}, RDAc={'w0', 'H', 'rd3', 'rdn', 'rdc', 'rdA'})\n"
    "GUARDS.update(RN5={'w0', 'nsl', 'H', 'rd3', 'rdn', 'rdc', 'rN5'}, RN4={'w0', 'nsl', 'H', 'rd3', 'rdn', 'rdc', 'rN4'}, RTCn={'w0', 'nsl', 'H', 'rd3', 'rdn', 'rdc', 'rdT'})\n")
rep("print(f'ks35 (ks_probe34 + brief run 35 patch: RTC RDAc; ",
    "print(f'ks35 (ks_probe34 + brief run 35 patches: RN5 RN4 RTCn RTC RDAc; RN5 SAT = W0+NSL non-base model with a candidate cut and NO candidate cut that is an atom cut of N5 = T o nrm (RN4: of N4, line-free atoms enveloped too; RTCn: of F^T); ")
open(P, 'w').write(s); print('patched', P)
