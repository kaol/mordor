# Briefer run 33: build b33_probe.py from ks_probe.py @ 42c3e67 (md5 a2b31c83...).  Every anchor must match exactly once.
# NEW COLUMNS (world W0 = guard w0 + base; run with noCG noUnb noPJ for pure W0; NoFix never imposed):
#   LPC  SAT = some 2-cycle (c, d) of atom landings whose T = lpp_phi(c v d) (least phi-prefixed element above c v d) is
#        NEITHER (in Z and a Cert1 row) NOR has phi(T) a mu-fixed atom                       (LppCert fails; LEAD)
#   LPZ  SAT = some 2-cycle whose T is not (in Z and Cert1)              (mutant: the first alternative alone; false on R2)
#   LPP  SAT = some 2-cycle whose phi(T) is not a mu-fixed atom          (mutant: the second alternative alone; false on R1)
#   LPB  SAT = some 2-cycle with B = u_{i(c)-1} ^ v_{i(d)-1} not in {T, phi(T)}                (LppB fails: bridge to BCert)
#   JZ   SAT = some 2-cycle with c v d in Z and c v d not <= B             (JZR1 fails: 'c v d in Z => regime R1')
#   NAC  SAT = some nonempty set C of atoms of Z, each landing at an atom of C, with no 2-cycle inside C
#        (an atom-landing cycle of length >= 3 exists)                    (NoAtomCycle3 fails)
#   AAS  SAT = some fix-free forward-closed colour set S that is K-strongly connected (a fix-free sink) with a member
#        whose landing has height 2                                       (AllAtomSink fails)
#   AAC  AAS without strong connectivity (any fix-free closed S)          (mutant: AllAtomClosed)
#   LFX  SAT = some fix-free forward-closed colour set S (any, not only a sink) such that NO mu-fixed atom lies below
#        T_S = lpp_phi(J_S), J_S = join of the landings of S; encoded as: every mu-fixed atom q has a phi-prefixed
#        t >= J_S with q not <= t                                         (LppFix fails; LEAD, set form)
#   LFJ  the same with t not required prefixed, i.e. no mu-fixed atom below J_S itself   (mutant: FixBelowJoin)
import sys, os
src = open('/home/user/mordor/experiments/amalgamation/ks_probe.py').read()

def rep(old, new):
    global src
    assert src.count(old) == 1, ('anchor count', src.count(old), old[:60])
    src = src.replace(old, new)

HDR = '''# BRIEF RUN 33 (briefer, scratchpad amr_run56/brief/probes/make_b33.py): columns LPC LPZ LPP LPB JZ NAC AAS AAC, see there.
'''
src = HDR + src

# 1. guards
rep("'w0L', 'w0A', 'w0B', 'bwS'): g[k_] = v('guard', k_)",
    "'w0L', 'w0A', 'w0B', 'bwS', 'lpz', 'lpp', 'lpb', 'jz', 'nac', 'aah', 'scc', 'lfx', 'lfj'): g[k_] = v('guard', k_)")

# 2. columns + guards (after the NF loop, before encode)
rep("def encode(L, need, nge=None, drop=frozenset()):",
    """COLS_ALL = COLS_ALL + ('LPC', 'LPZ', 'LPP', 'LPB', 'JZ', 'NAC', 'AAS', 'AAC', 'LFX', 'LFJ')
GUARDS.update(LPC={'w0', 'bwv', 'lpz', 'lpp'}, LPZ={'w0', 'bwv', 'lpz'}, LPP={'w0', 'bwv', 'lpp'}, LPB={'w0', 'bwv', 'lpb'},
              JZ={'w0', 'bwv', 'jz'}, NAC={'w0', 'nac'}, AAS={'w0', 'stw', 'stf', 'aah', 'scc'}, AAC={'w0', 'stw', 'stf', 'aah'},
              LFX={'w0', 'stw', 'stf', 'lfx'}, LFJ={'w0', 'stw', 'stf', 'lfj'})

def encode(L, need, nge=None, drop=frozenset()):""")

# 3. encoding block (after the §329 bwv/stw block, before kE)
rep("    if 'kE' in need:                                             # §326: some K-edge bad pair",
    """    if need & {'lpz', 'lpp', 'lpb', 'jz'}:                       # brief run 33: T = lpp_phi(c v d) of the selected 2-cycle
        pf = {}
        for t in range(n):                                       # pf(t) <-> phi(t) <= t   (two-sided)
            w = v('pf', t); pf[t] = w; outs = [b(bot, t, u) for u in range(n) if not le[u][t]]
            for o in outs: add([-w, -o])
            add([w] + outs)
        def inT(J, u):                                           # u <= lpp(J) <-> every prefixed t >= J is >= u
            kk = ('inT', J, u)
            if kk not in V:
                w = v(*kk); ts = [pf[t] for t in range(n) if le[J][t] and not le[u][t]]
                for x in ts: add([-w, -x])
                add([w] + ts)
            return V[kk]
        def isT(J, z):                                           # z = lpp(J)
            kk = ('isT', J, z)
            if kk not in V:
                w = v(*kk); ups = [inT(J, z2) for z2 in L.covers_up[z]]
                add([-w, inT(J, z)]); [add([-w, -x]) for x in ups]; add([w, -inT(J, z)] + ups)
            return V[kk]
        def notfixatom(q, cond):                                 # cond -> q is not a mu-fixed atom
            for p_ in low: add(cond + [-Z(q), -lam(q, p_), Z(p_), -eqv(bot, p_, q)])
        for c, d in itertools.combinations(atoms, 2):
            s_ = v('bws', c, d); J_ = L.join[c][d]
            for z in range(n):
                if not le[J_][z]: add([-s_, -isT(J_, z)]); continue
                if z != bot:                                     # lpz: T not (in Z and Cert1); T != bot since T >= J
                    for p_ in low: add([-g['lpz'], -s_, -isT(J_, z), -Z(z), -lam(z, p_), Z(p_)] + [b(bot, p_, u) for u in range(n) if not le[u][z]])
                for q in atoms:                                  # lpp: phi(T) not a mu-fixed atom
                    notfixatom(q, [-g['lpp'], -s_, -isT(J_, z), -eqv(bot, z, q)])
            if h[J_] <= 2: add([-g['jz'], -s_, Z(J_)])
            else: add([-g['jz'], -s_])
            for j in range(NJ):
                for k in range(NJ):
                    pre_ = [-s_, -first(c, j + 1), -first(d, k + 1)]
                    add(pre_ + [-g['jz'], -Mv(c, d, j, k, J_)])  # c v d not <= B
                    for z in low:                                # lpb: B = z  =>  z != T and z != phi(T)  (B in Z is low)
                        if z == bot: continue
                        isB = [-Mv(c, d, j, k, z)] + [Mv(c, d, j, k, z2) for z2 in L.covers_up[z]]
                        add(pre_ + [-g['lpb']] + isB + [-isT(J_, z)])
                        for t in range(n):
                            if le[J_][t] and le[z][t]: add(pre_ + [-g['lpb']] + isB + [-isT(J_, t), -eqv(bot, t, z)])
    if 'nac' in need:                                            # brief run 33: an atom-landing cycle of length >= 3
        tC = {a_: v('tC', a_) for a_ in atoms}
        add([-g['nac']] + list(tC.values()))
        for a_ in atoms:
            add([-tC[a_], Z(a_)]); add([-tC[a_]] + [lam(a_, e_) for e_ in atoms if e_ != a_])
            for e_ in atoms:
                if e_ != a_: add([-tC[a_], -lam(a_, e_), tC[e_]])
        for a_, e_ in itertools.combinations(atoms, 2): add([-g['nac'], -tC[a_], -tC[e_], -lam(a_, e_), -lam(e_, a_)])
    if need & {'aah', 'scc'}:                                    # brief run 33: AllAtomSink on the S of the stw block
        tS_ = {c: V[('tS', c)] for c in atoms}
        ah = []
        for c in atoms:
            w = v('aahw', c); ah.append(w); add([-w, tS_[c]]); add([-w] + [lam(c, p_) for p_ in two])
        add([-g['aah']] + ah)
        TT2 = len(atoms)
        def RR(a_, b_, t):                                       # RR true -> b_ reachable from a_ in <= t K-steps
            kk = ('RR', a_, b_, t)
            if kk not in V:
                w = v(*kk)
                if t == 0: add([w] if a_ == b_ else [-w])
                else:
                    aux = [RR(a_, b_, t - 1)]
                    for e_ in atoms:
                        x_ = v('RRx', a_, b_, t, e_); aux.append(x_); add([-x_, RR(a_, e_, t - 1)]); add([-x_, KK(e_, b_)])
                    add([-w] + aux)
            return V[kk]
        for a_ in atoms:
            for b_ in atoms:
                if a_ != b_: add([-g['scc'], -tS_[a_], -tS_[b_], RR(a_, b_, TT2)])
    if need & {'lfx', 'lfj'}:                                    # brief run 33: LppFix on the S of the stw block
        tS_ = {c: V[('tS', c)] for c in atoms}
        def ab(t):                                               # ab(t) -> lambda(c) <= t for every c in S
            kk = ('ab', t)
            if kk not in V:
                w = v(*kk)
                for c in atoms:
                    for u in range(n):
                        if u != bot and not le[u][t]: add([-w, -tS_[c], -LD(c, u)])
            return V[kk]
        def pf2(t):                                              # pf2(t) -> phi(t) <= t
            kk = ('pf2', t)
            if kk not in V:
                w = v(*kk)
                for u in range(n):
                    if not le[u][t]: add([-w, -b(bot, t, u)])
            return V[kk]
        for q in atoms:
            ws = []
            for t in range(n):
                if le[q][t]: continue
                w = v('lfw', q, t); ws.append(w); add([-w, ab(t)]); add([-g['lfx'], -w, pf2(t)])
            for p_ in low:
                for gk in ('lfx', 'lfj'): add([-g[gk], -Z(q), -lam(q, p_), Z(p_), -eqv(bot, p_, q)] + ws)
    if 'kE' in need:                                             # §326: some K-edge bad pair""")

# 4. definitional check
rep("    viol = [m for m in Z if h[m] == 2 and lam(m) is not None and le[lam(m)][m]]",
    """    # brief run 33 (definitions)
    def _lpp(J_):
        T_ = top
        for t_ in range(n):
            if le[J_][t_] and le[phi[t_]][t_]: T_ = L.meet[T_][t_]
        return T_
    def _lpc(c_, d_, z_alt=True, p_alt=True):
        T_ = _lpp(L.join[c_][d_]); okZ = T_ in Zs and _c1w(T_); okP = phi[T_] in _fxw
        return not ((z_alt and okZ) or (p_alt and okP))
    def _lpb(c_, d_):
        T_ = _lpp(L.join[c_][d_]); B_ = _Bw(c_, d_); return B_ != T_ and B_ != phi[T_]
    def _jz(c_, d_):
        J_ = L.join[c_][d_]; return J_ in Zs and not le[J_][_Bw(c_, d_)]
    _Za = [a_ for a_ in atoms if a_ in Zs]
    def _nac():
        for a_ in _Za:
            x_ = a_; seen_ = []
            while x_ in _Za and x_ not in seen_ and lam(x_) is not None and h[lam(x_)] == 1:
                seen_.append(x_); x_ = lam(x_)
            if x_ in seen_ and len(seen_) - seen_.index(x_) >= 3: return True
        return False
    _ffcl = [S_ for S_ in {frozenset(_clw(c_)) for c_ in cols} if not (S_ & _fxw)]
    _scc = [S_ for S_ in _ffcl if all(set(_clw(e_)) == set(S_) for e_ in S_)]
    col.update(LPC=W0all and any(_lpc(c_, d_) for c_, d_ in _cyw), LPZ=W0all and any(_lpc(c_, d_, True, False) for c_, d_ in _cyw),
               LPP=W0all and any(_lpc(c_, d_, False, True) for c_, d_ in _cyw), LPB=W0all and any(_lpb(c_, d_) for c_, d_ in _cyw),
               JZ=W0all and any(_jz(c_, d_) for c_, d_ in _cyw), NAC=W0all and _nac(),
               AAS=W0all and any(any(h[lam(c_)] == 2 for c_ in S_) for S_ in _scc),
               AAC=W0all and any(any(h[lam(c_)] == 2 for c_ in S_) for S_ in _ffcl))
    def _JS(S_):
        J_ = bot
        for c_ in S_: J_ = L.join[J_][lam(c_)]
        return J_
    col.update(LFX=W0all and any(not any(le[q][_lpp(_JS(S_))] for q in _fxw) for S_ in _ffcl),
               LFJ=W0all and any(not any(le[q][_JS(S_)] for q in _fxw) for S_ in _ffcl))
    viol = [m for m in Z if h[m] == 2 and lam(m) is not None and le[lam(m)][m]]""")

out = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'b33_probe.py')
open(out, 'w').write(src)
print('wrote', out)
