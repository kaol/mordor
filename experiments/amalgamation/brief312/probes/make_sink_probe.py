"""brief run 26: build probes/sink_probe.py from a COPY of experiments/amalgamation/uc_probe.py (c1f9281).
Every replacement anchor is asserted to occur exactly once (a silent patch failure aborts)."""
import os
SRC = '/home/user/mordor/experiments/amalgamation/uc_probe.py'
DST = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sink_probe.py')
s = open(SRC).read()

def rep(old, new):
    global s
    assert s.count(old) == 1, ('anchor count', s.count(old), old[:80])
    s = s.replace(old, new)

# 0. docstring: the new columns, their quantifiers and SAT meanings
rep('''Every definition variable that a hypothesis consumes''', '''BRIEF RUN 26 COLUMNS (colour digraph K: c -> e iff colour e <= lambda(c); a SINK is a strongly connected component of K
  with no edge leaving it; the encoding selects a root r and S = forward closure of r, every member reaching r):
  SB  W, a sink S containing a bad pair                       (hypothesis models of SK)
  SK  SB + D_p at every frontier pair-join of every bad pair INSIDE S   (SAT = SinkClose fails for that sink)
  SK1 W, a sink S and ONE selected bad pair P inside S, D_p at P's frontier pair-joins only (mutant: per-pair closure
      inside a sink; nearest refuted relative of SK, s311_cyc3_perpair_h8 is a model)  (SAT = per-pair-in-sink fails)
  C3  SB + every colour of S lands at an atom + |S| >= 3      (the pure-atom cycle branch, cycle length >= 3)
  M3  SK1 + every colour of S lands at an atom + |S| >= 3     (mutant on the C3 branch)
  NB  SK1's selection, D_p at the frontier pair-joins of every bad pair inside N(P) = P's colours + K(c) + K(c')
      (SAT = NStep fails: the one-step K-neighbourhood of a bad pair inside a sink is clean)
  N3  NB + every colour of S lands at an atom + |S| >= 3      (NStep on the C3 branch; mutant M3)
  SUm W, hint fails, a sink S with NO bad pair inside          (hypothesis models of SU)
  SU  SUm + a colour e in S below every landing of S (Helly) + D_p at lambda(e) when lambda(e) is a pair-join
      (SAT = the W-form of certAtom_of_closedHint fails; expected UNSAT everywhere: a theorem check, not a conjecture)
Every definition variable that a hypothesis consumes''')

# 1. columns and guards
rep("""COLS_ALL = ('V0', 'M1', 'M2', 'UC', 'PS', 'JD', 'PH', 'PC', 'UH', 'UHH', 'UHL', 'UHB', 'UHO', 'UP')""",
    """COLS_ALL = ('V0', 'M1', 'M2', 'UC', 'PS', 'JD', 'PH', 'PC', 'UH', 'UHH', 'UHL', 'UHB', 'UHO', 'UP', 'SB', 'SK', 'SK1', 'C3', 'M3', 'SUm', 'SU', 'NB', 'N3')""")
rep("""PC={'H', 'C', 'X'})""", """PC={'H', 'C', 'X'},
              SB={'H', 'k', 'b'}, SK={'H', 'k', 'b', 's'}, SK1={'H', 'k', 'm'}, C3={'H', 'k', 'b', 't'}, M3={'H', 'k', 'm', 't'},
              SUm={'H', 'k', 'n'}, SU={'H', 'k', 'n', 'e'}, NB={'H', 'k', 'm', 'w'}, N3={'H', 'k', 'm', 'w', 't'})""")
rep("""g = {k: v('guard', k) for k in 'HLUCPJXQRSBOY'}""", """g = {k: v('guard', k) for k in 'HLUCPJXQRSBOYkbsmtnew'}""")

# 2. encoding of the sink columns
rep("""    if nge is not None: add([D(bot, nge, a)""", """    if need & set('kbsmtnew'):                                    # brief run 26: sink of the colour digraph
        A = len(atoms)
        inS = {c: v('inS', c) for c in atoms}; rs = {c: v('rs', c) for c in atoms}
        add([-g['k']] + [rs[c] for c in atoms])
        for c, c2 in itertools.combinations(atoms, 2): add([-rs[c], -rs[c2]])   # exactly one root (bug fix: two roots let S exceed a sink)
        for c in atoms:
            add([-inS[c], col[c]]); add([-rs[c], inS[c]])
            for e_ in atoms:
                if e_ != c: add([-inS[c], -KK(c, e_), inS[e_]])          # forward-closed
            for t in range(A + 1):                                   # bk(c,t): c reaches the root within t steps in S
                if t == 0: add([-v('bk', c, 0), rs[c]]); add([-v('fw', c, 0), rs[c]]); continue
                axs = []; ays = []
                for e_ in atoms:
                    if e_ == c: continue
                    ax = v('ax', c, e_, t); axs.append(ax); add([-ax, KK(c, e_)]); add([-ax, inS[e_]]); add([-ax, v('bk', e_, t - 1)])
                    ay = v('ay', e_, c, t); ays.append(ay); add([-ay, KK(e_, c)]); add([-ay, inS[e_]]); add([-ay, v('fw', e_, t - 1)])
                add([-v('bk', c, t), v('bk', c, t - 1)] + axs); add([-v('fw', c, t), v('fw', c, t - 1)] + ays)
            add([-inS[c], v('bk', c, A)]); add([-inS[c], v('fw', c, A)])
        def actbad(w, c, c2):                                        # w -> (c, c2) is a bad pair inside S
            add([-w, inS[c]]); add([-w, inS[c2]]); add([-w, col[c]]); add([-w, col[c2]])
            for d_ in atoms: add([-w, -KK(c, d_), -KK(c2, d_)])
        def hv5(c, c2, j, k):
            kk = ('hv', c, c2, j, k)
            if kk not in V:
                w = v(*kk); ms = [Mv(c, c2, j, k, u) for u in h3]; add([-w] + ms); [add([w, -m_]) for m_ in ms]
            return V[kk]
        def frforce(tagv, cond, c, c2):                              # cond -> tagv(z) for every frontier pair-join z
            for j in range(NJ):
                for k in range(NJ):
                    if j >= 1 and k >= 1:
                        for z in two:
                            isz = [-Mv(c, c2, j, k, z)] + [Mv(c, c2, j, k, z2) for z2 in L.covers_up[z]]
                            add([v(tagv, z), -cond, -pre(c, j + 1), -pre(c2, k + 1), -hv5(c, c2, j - 1, k), -hv5(c, c2, j, k - 1)] + isz)
            for z in two:
                for x in (c, c2): add([v(tagv, z), -cond, -lam(x, z)])
        sbs = []; sss = []
        for c, c2 in itertools.combinations(atoms, 2):
            w = v('sb', c, c2); sbs.append(w); actbad(w, c, c2)
            w2 = v('ssel', c, c2); sss.append(w2); actbad(w2, c, c2)
            bS = v('bS', c, c2); add([bS, -inS[c], -inS[c2], -bad[c, c2]])   # forced when (c, c2) bad inside S
            if 's' in need: frforce('skd', bS, c, c2)
            if 'm' in need: frforce('sk1d', w2, c, c2)
            add([-g['n'], -inS[c], -inS[c2]] + [v('both', c, c2, d_) for d_ in atoms])   # no bad pair inside S
        add([-g['b']] + sbs); add([-g['m']] + sss)
        if 'w' in need:
            for c, c2 in itertools.combinations(atoms, 2):
                w2 = v('ssel', c, c2)
                for x in atoms:
                    if x in (c, c2): add([v('inN', x), -w2])
                    else: add([v('inN', x), -w2, -KK(c, x)]); add([v('inN', x), -w2, -KK(c2, x)])
            for c, c2 in itertools.combinations(atoms, 2):
                bN = v('bN', c, c2); add([bN, -v('inN', c), -v('inN', c2), -bad[c, c2], -col[c], -col[c2]])
                frforce('nbd', bN, c, c2)
            for z in two: dp(z, [-g['w'], -v('nbd', z), -pj[z]])
        for z in two:
            if 's' in need: dp(z, [-g['s'], -v('skd', z), -pj[z]])
            if 'm' in need: dp(z, [-g['m'], -v('sk1d', z), -pj[z]])
        tri = []
        for a1, a2, a3 in itertools.combinations(atoms, 3):
            w = v('tri', a1, a2, a3); tri.append(w); [add([-w, inS[x]]) for x in (a1, a2, a3)]
        add([-g['t']] + tri)
        for c in atoms: add([-g['t'], -inS[c]] + [lam(c, t_) for t_ in atoms])
        ues = []
        for e_ in atoms:
            u_ = v('ue', e_); ues.append(u_); add([-u_, inS[e_]])
            for c in atoms: add([-u_, -inS[c], KK(c, e_)])
            for m in two: dp(m, [-g['e'], -u_, -lam(e_, m), -pj[m]])
        add([-g['e']] + ues)
    if nge is not None: add([D(bot, nge, a)""")

# 3. definitional replay of the sink columns
rep("""    viol = [m for m in Z if h[m] == 2 and lam(m) is not None and le[lam(m)][m]]""",
    """    reach = {}
    for c in cols:
        seen = set(); stk = [c]
        while stk:
            x = stk.pop()
            for e_ in K[x]:
                if e_ != x and e_ not in seen: seen.add(e_); stk.append(e_)
        reach[c] = seen
    sinks = []
    for c in cols:
        Sc = frozenset({c} | reach[c])
        if all(x == c or c in reach[x] for x in Sc) and Sc not in sinks: sinks.append(Sc)
    sinkBad = {S_: [P for P in bad if set(P) <= S_] for S_ in sinks}
    clean = lambda P: all(dp(m) for m in PJ if m in perfrd[P])
    C3s = [S_ for S_ in sinks if len(S_) >= 3 and all(h[lam(c)] == 1 for c in S_) and sinkBad[S_]]
    nob = [S_ for S_ in sinks if not sinkBad[S_]]
    hf = W and st['hintfail']
    col.update(SB=hf and any(sinkBad[S_] for S_ in sinks),
               SK=hf and any(sinkBad[S_] and all(clean(P) for P in sinkBad[S_]) for S_ in sinks),
               SK1=hf and any(clean(P) for S_ in sinks for P in sinkBad[S_]),
               C3=hf and bool(C3s), M3=hf and any(clean(P) for S_ in C3s for P in sinkBad[S_]),
               NB=hf and any(all(clean(Q) for Q in bad if set(Q) <= ({P[0], P[1]} | K[P[0]] | K[P[1]])) for S_ in sinks for P in sinkBad[S_]),
               N3=hf and any(all(clean(Q) for Q in bad if set(Q) <= ({P[0], P[1]} | K[P[0]] | K[P[1]])) for S_ in C3s for P in sinkBad[S_]),
               SUm=hf and bool(nob),
               SU=hf and any(any(lam(e_) not in PJ or dp(lam(e_)) for e_ in S_ if all(e_ in K[c] for c in S_)) for S_ in nob))
    viol = [m for m in Z if h[m] == 2 and lam(m) is not None and le[lam(m)][m]]""")
rep("""                Cm=max((sum(le[c][m] for c in cols) for m in PJ), default=0))""",
    """                Cm=max((sum(le[c][m] for c in cols) for m in PJ), default=0),
                sinks=[sorted(S_) for S_ in sinks], sinkBad={tuple(sorted(S_)): sinkBad[S_] for S_ in sinks}, K={c: sorted(K[c]) for c in cols})""")

# 4. main: meanings printed, |L| H width k per lattice, cross-check against stored models (xfile), dump prefix
rep("""    for c in COLS: print(f'  {c}: guards {sorted(GUARDS[c])}', flush=True)""",
    """    for c in COLS: print(f'  {c}: guards {sorted(GUARDS[c])}  meaning: SAT = exists F with the column hypotheses (see docstring)', flush=True)
    xstore = collections.defaultdict(list)
    for xf in XF:
        for m in json.load(open(xf)):
            if 'lattice' in m: xstore[m['lattice']].append(m)
    print(f'  cross-check: {sum(len(x) for x in xstore.values())} stored models from {XF}', flush=True)""")
rep("""    DROPS = ('noNF',""", """    XF = []
    while 'xfile' in args: i = args.index('xfile'); XF.append(args[i + 1]); args = args[:i] + args[i + 2:]
    DROPS = ('noNF',""")
rep("""        S.delete()
        print(f'  #{li} n={L.n} H={L.height} enc {te:.0f}s ' + ' '.join(row), flush=True)""",
    """        S.delete()
        for xm in xstore.get(li, []):                             # stored model of this lattice: its true columns must be SAT
            assert xm['sets'] == L.S, ('stored lattice mismatch', li)
            xv, _ = check(L, json.loads(xm['F']) if isinstance(xm['F'], str) else xm['F'], drop)
            for c in COLS:
                assert not xv[c] or tot[c]['SAT'] and row[COLS.index(c)].startswith(c + ':SAT'), ('encode stronger than check', li, c)
        wdt = max(sum(1 for j in range(L.n) if L.rank[j] == r_) for r_ in range(L.height + 1))
        kk_ = max((sum(1 for a_ in range(L.n) if L.rank[a_] == 1 and L.le[a_][z_]) for z_ in range(L.n) if L.rank[z_] == 2), default=0)
        print(f'  #{li} |L|={L.n} H={L.height} width={wdt} k={kk_} enc {te:.0f}s xchk {len(xstore.get(li, []))} ' + ' '.join(row), flush=True)""")
rep("""json.dump(ms, open(f'uc_{c}_""", """json.dump(ms, open(f'sk_{c}_""")
open(DST, 'w').write(s)
print('wrote', DST)
