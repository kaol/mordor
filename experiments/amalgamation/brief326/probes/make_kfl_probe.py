"""brief run 31: build kfl_probe.py from a copy of uhb_probe.py (§313/§325, at dd30027).  Every anchor is asserted
to match exactly once.  Added columns (SAT = the column has a model; each SAT model is replayed by check31.py-style
definitional code inside the probe, written from the statement, not from the clauses):

 World selectors (all gated, so one invocation serves several worlds; run with `noNF noCG` so the default NoFix and
 colour-row ColourGain are OFF unless a column switches them on):
   w0  : every row of Z lands and has Tb (F(x,y) not <= x at every high y, x in Z, x != bot)   [= W0 + W extras]
   cg  : ColourGain at every colour row (a colour d != c below lambda(c))
   nf  : NoFix (no atom q of Z with lambda(q) not in Z and phi(lambda(q)) = q)
   wp  : W+ (every Z row lands; Tb and ColourGain at every non-PJ row of Z)
   nst : NoStar (no star configuration at any height-2 element of Z)

 Columns (pair = two distinct colours c, c'; bad = no colour below both landings; K-edge pair = c' <= lambda(c) or
 c <= lambda(c'); frontier link of (c, c') = phi(Y) for a HIGH meet Y = u_j ^ v_k of the two descents whose index
 successors u_{j+1} ^ v_k and u_j ^ v_{k+1} are both low; frontier PJs = PJs among {lambda(c), lambda(c')} and the
 low meets u_j ^ v_k (j, k >= 1, u_j, v_k high, both index parents high), as in uhb_probe UHB):
   V0K  [w0]            some K-edge bad pair                                  (hypothesis models of the lead)
   KFL  [w0]            some K-edge bad pair none of whose frontier links is a mu-fixed atom   (SAT = KFL fails)
   KFLc [w0, cg]        the same with ColourGain at the colour rows                           (SAT = KFLc fails)
   FLA  [w0]            MUTANT: some bad pair (any) none of whose links is mu-fixed (refuted relative; bank s318_fixhint_k4)
   KFH  [w0]            MUTANT: some K-edge bad pair with no mu-fixed atom below lambda(c) or lambda(c') (K-FixHint;
                        refuted relative, bank s318_reachfix_w0_s281)
   V0P  [wp, nf, nst, cg]  some K-edge bad pair                               (hypothesis models of programme B)
   KUP  [wp, nf, nst, cg]  some K-edge bad pair with D_p at every PJ of ITS OWN frontier  (SAT = per-pair KUP fails)
   UP   [wp, nf, nst, cg]  MUTANT: the same for any bad pair (per-pair UHB, refuted §311 19/30)
   SKC  [wp, nf, nst, cg]  LEAD SinkKClose fails: some nonempty forward-closed colour set S (c in S, colour e <= lambda(c)
                        => e in S) such that D_p holds at the join (height 2, in Z) of EVERY K-edge bad pair inside S
   SKU  [wp, nf, nst, cg]  SinkKUHB fails: some such S with D_p at every frontier PJ of every K-edge bad pair inside S
   KP   [wp, nf, nst, cg]  MUTANT (refuted relative, bank s325_kclose_perpair_h6): a K-edge bad pair with D_p at its own join
   KJ   [wp, nf, nst, cg]  reference: KClose fails (D_p at the joins of all K-edge bad pairs; §324 0/30)
   SKUL [wp, nf, nst, cg]  repaired lead fails: some such S with D_p at every frontier PJ z of every K-edge bad pair inside S
                        AND at lambda(z) whenever lambda(z) is a PJ                     (SAT = SinkKUHB+Landing fails)
   V2S  [wp, nf, nst, cg]  room: two disjoint nonempty forward-closed colour sets (>= 2 sinks of K)
   V2C  [w0]            some 2-cycle of atom landings (colours c != d, lambda(c) = d, lambda(d) = c); NoFix dropped
   TCF  [w0]            TwoCycleFC fails: a 2-cycle none of whose interior frontier corners z (z in Z) is a Cert1 row
                        (lambda(z) not in Z with exit colour phi(lambda(z)) <= z)
   TCJ  [w0]            MUTANT (refuted relative, s281: join of height 4): a 2-cycle whose join c v d is not a Cert1 row
                        (a high join counts as failing)
"""
import re, sys, os
SRC = '/home/user/mordor/experiments/amalgamation/uhb_probe.py'
DST = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'kfl_probe.py')
s = open(SRC).read()
def sub(old, new):
    global s
    assert s.count(old) == 1, ('anchor count', s.count(old), old[:80])
    s = s.replace(old, new)

NEWCOLS = ('V0K', 'KFL', 'KFLc', 'FLA', 'KFH', 'V0P', 'KUP', 'UP')
sub("""    assert all(c in ('V0', 'UHB', 'UHH', 'UHL', 'SCL', 'DD', 'DJ', 'DPL', 'KS', 'KJ', 'SL', 'K123', 'KX', 'KP', 'KJs', 'KJn') for c in COLS)""",
    """    assert all(c in ('V0K', 'KFL', 'KFLc', 'FLA', 'KFH', 'V0P', 'KUP', 'UP', 'SKC', 'SKU', 'KP', 'KJ', 'V2S', 'V2C', 'TCF', 'TCJ', 'SKUL') for c in COLS), COLS
    assert 'noNF' in DROP and 'noCG' in DROP, 'run kfl_probe with noNF noCG (worlds are switched on per column)'""")
BLOCK = r'''
        # ---------------- brief run 31 (kfl_probe) ----------------
        X = {k: v('x31', k) for k in ('cg', 'nf', 'w0', 'wp', 'nst')}
        for c in atoms: add([-X['cg'], -col[c]] + [RB(c, d) for d in atoms if d != c])
        for q in atoms:
            for p in low: add([-X['nf'], -Z(q), -lam(q, p), Z(p), -f(bot, p, q)])
        for x in low:
            if x == bot: continue
            add([-X['w0'], -Z(x)] + lands(x))
            for y in hi:
                for u in range(n):
                    if le[u][x]: add([-X['w0'], -Z(x), -f(x, y, u)])
        for x in low:
            add([-X['wp'], -Z(x)] + lands(x))
            if x != bot:
                for y in hi:
                    for u in range(n):
                        if le[u][x]: add([-X['wp'], -Z(x)] + ([pj[x]] if x in pj else []) + [-f(x, y, u)])
            add([-X['wp'], -Z(x)] + ([pj[x]] if x in pj else []) + [RB(x, d) for d in atoms if not le[d][x]])
        for m in two: add([-X['nst'], -v('stF', m)])
        fx = {}
        for q in atoms:                                      # fx[q] forced TRUE whenever q is mu-fixed
            fx[q] = v('fx31', q)
            for p in low: add([fx[q], -Z(q), -lam(q, p), Z(p), -f(bot, p, q)])
        SELS = {k: [] for k in ('V0K', 'KFL', 'FLA', 'KFH', 'KUP', 'UP')}
        for c, c2 in itertools.combinations(atoms, 2):
            build(c); build(c2)
            nl = v('nl31', c, c2)                            # no frontier link of (c, c2) is mu-fixed
            for j in (range(NJ) if set(COLS) & {'KFL', 'KFLc', 'FLA'} else []):   # clauses only when a column uses them
                for k in range(NJ):
                    lk = [-hmeet(c, c2, j, k), hmeet(c, c2, j + 1, k), hmeet(c, c2, j, k + 1)]
                    for Y in hi:
                        ym = [-mm(c, c2, j, k, Y)] + [mm(c, c2, j, k, Y2) for Y2 in L.covers_up[Y]]
                        for q in atoms: add([-nl] + lk + ym + [-f(bot, Y, q), -fx[q]])
            dpf = v('dpf31', c, c2)                          # D_p at every PJ of the frontier of (c, c2)
            for j in range(1, NJ):
                for k in range(1, NJ):
                    for z in two:
                        cond = [-dpf, -highat(c, j), -highat(c2, k), -mm(c, c2, j, k, z)] + [mm(c, c2, j, k, z2) for z2 in L.covers_up[z]] + \
                               [-hmeet(c, c2, j - 1, k), -hmeet(c, c2, j, k - 1), -pj[z]]
                        dp(z, cond)
            for z in two:
                for x in (c, c2): dp(z, [-dpf, -lam(x, z), -pj[z]])
            if 'SKUL' in COLS:                               # SKUL: also D_p at lambda(z) (a PJ) for every frontier PJ z
                dpl = v('dpl31', c, c2)
                for j in range(1, NJ):
                    for k in range(1, NJ):
                        for z in two:
                            cond = [-dpl, -highat(c, j), -highat(c2, k), -mm(c, c2, j, k, z)] + [mm(c, c2, j, k, z2) for z2 in L.covers_up[z]] + \
                                   [-hmeet(c, c2, j - 1, k), -hmeet(c, c2, j, k - 1), -pj[z]]
                            dp(z, cond)
                            for p in two:
                                if p != z: dp(p, cond + [-lam(z, p), -pj[p]])
                for z in two:
                    for x in (c, c2):
                        dp(z, [-dpl, -lam(x, z), -pj[z]])
                        for p in two:
                            if p != z: dp(p, [-dpl, -lam(x, z), -pj[z], -lam(z, p), -pj[p]])
            kedge = v('ke31', c, c2); add([-kedge, RB(c, c2), RB(c2, c)])
            nfe = v('nfe31', c, c2)                          # no mu-fixed atom below lambda(c) or lambda(c2)
            for x in ((c, c2) if 'KFH' in COLS else ()):
                for p in low:
                    for q in atoms:
                        if le[q][p]: add([-nfe, -lam(x, p), -fx[q]])
            for key, extra in (('V0K', [kedge]), ('KFL', [kedge, nl]), ('FLA', [nl]), ('KFH', [kedge, nfe]), ('KUP', [kedge, dpf]), ('UP', [dpf])):
                t = v('t31', key, c, c2); SELS[key].append(t)
                add([-t, col[c]]); add([-t, col[c2]])
                for d in atoms: add([-t, -RB(c, d), -RB(c2, d)])
                for e in extra: add([-t, e])
        # SinkKClose / SinkKUHB (brief run 31, lead): a nonempty forward-closed colour set S (closed under K)
        X.update({k: v('x31', k) for k in ('sne', 'skc', 'sku', 'skul')})
        sS = {c: v('s31', c) for c in atoms}
        for c in atoms:
            add([-sS[c], col[c]])
            for d in atoms:
                if d != c: add([-sS[c], -RB(c, d), sS[d]])
        add([-X['sne']] + [sS[c] for c in atoms])
        for c, c2 in itertools.combinations(atoms, 2):
            z = L.join[c][c2]
            for a_, b_ in ((c, c2), (c2, c)):
                if h[z] == 2: dp(z, [-X['skc'], -sS[c], -sS[c2], -bad[c, c2], -Z(z), -RB(a_, b_)])
                add([-X['sku'], -sS[c], -sS[c2], -bad[c, c2], -RB(a_, b_), v('dpf31', c, c2)])
                if 'SKUL' in COLS: add([-X['skul'], -sS[c], -sS[c2], -bad[c, c2], -RB(a_, b_), v('dpl31', c, c2)])
        X['two'] = v('x31', 'two'); tS = {c: v('t31s', c) for c in atoms}   # room: a second closed set, disjoint from S
        for c in atoms:
            add([-tS[c], col[c]]); add([-X['two'], -tS[c], -sS[c]])
            for d in atoms:
                if d != c: add([-tS[c], -RB(c, d), tS[d]])
        add([-X['two']] + [tS[c] for c in atoms])
        # TwoCycle (brief run 31, programme B): a 2-cycle of atom landings (colours c != d, lambda(c) = d, lambda(d) = c) in W0
        tc = {k: [] for k in ('V2C', 'TCF', 'TCJ')}
        for c, c2 in (itertools.combinations(atoms, 2) if set(COLS) & {'V2C', 'TCF', 'TCJ'} else []):
            base_ = [col[c], col[c2], lam(c, c2), lam(c2, c)]
            for key in tc:
                t = v('tc31', key, c, c2); tc[key].append(t)
                for b_ in base_: add([-t, b_])
            tF, tJ = v('tc31', 'TCF', c, c2), v('tc31', 'TCJ', c, c2)
            def nocert(z, cond):                             # row z (if in Z) is not a Cert1 row: no exit with exit colour <= z
                for p in low:
                    for q in atoms:
                        if le[q][z]: add(cond + [-Z(z), -lam(z, p), Z(p), -f(bot, p, q)])
            for j in range(1, NJ):                           # interior frontier corners (as in UHB), any low height
                for k in range(1, NJ):
                    for z in low:
                        if z == bot: continue
                        nocert(z, [-tF, -highat(c, j), -highat(c2, k), -mm(c, c2, j, k, z)] + [mm(c, c2, j, k, z2) for z2 in L.covers_up[z]] +
                               [-hmeet(c, c2, j - 1, k), -hmeet(c, c2, j, k - 1)])
            z = L.join[c][c2]
            if h[z] == 2: nocert(z, [-tJ])                   # mutant TCJ: a high join is never a Cert1 row (no clause)
        S31 = {k: v('S31', k) for k in SELS}
        for key, ts in tc.items(): S31[key] = v('S31', key); add([-S31[key]] + ts)
        for k_, ts in SELS.items(): add([-S31[k_]] + ts)
        GX = dict(V0K=[X['w0'], S31['V0K']], KFL=[X['w0'], S31['KFL']], KFLc=[X['w0'], X['cg'], S31['KFL']],
                  FLA=[X['w0'], S31['FLA']], KFH=[X['w0'], S31['KFH']],
                  V0P=[X['wp'], X['nf'], X['nst'], X['cg'], S31['V0K']], KUP=[X['wp'], X['nf'], X['nst'], X['cg'], S31['KUP']],
                  UP=[X['wp'], X['nf'], X['nst'], X['cg'], S31['UP']],
                  SKC=[X['wp'], X['nf'], X['nst'], X['cg'], X['sne'], X['skc']], SKU=[X['wp'], X['nf'], X['nst'], X['cg'], X['sne'], X['sku']],
                  V2S=[X['wp'], X['nf'], X['nst'], X['cg'], X['sne'], X['two']],
                  SKUL=[X['wp'], X['nf'], X['nst'], X['cg'], X['sne'], X['skul']],
                  V2C=[X['w0'], S31['V2C']] if 'V2C' in S31 else [], TCF=[X['w0'], S31['TCF']] if 'TCF' in S31 else [],
                  TCJ=[X['w0'], S31['TCJ']] if 'TCJ' in S31 else [],
                  KP=[G['H'], G['Kp'], X['wp'], X['nf'], X['nst'], X['cg']], KJ=[G['H'], G['Kj'], X['wp'], X['nf'], X['nst'], X['cg']])
'''
sub("""        GU = dict(V0=['H'],""", BLOCK + """        GU = dict(V0=['H'],""")
sub("""            t1 = time.time(); r = S.solve(assumptions=[G[k] for k in GU[cname]]); dt = time.time() - t1""",
    """            t1 = time.time(); r = S.solve(assumptions=GX[cname]); dt = time.time() - t1""")
sub("""                rp = replay(L, F, NSB, SB, WP, NST, NKE, NSF, NSS); assert rp['W'] and rp[cname], ('SAT/replay mismatch', cname, rp)""",
    """                rp = check31(L, F, cname); assert rp['ok'], ('SAT/replay mismatch', cname, rp)""")
sub("""                tot[cname]['SAT'] += 1; dump[cname].append(dict(sets=L.S, F=F, viol=rp['viol'], bad=rp['bad']))
                row.append(f'{cname}:SAT({dt:.0f}s viol {rp["viol"]})')""",
    """                tot[cname]['SAT'] += 1; dump[cname].append(dict(sets=L.S, F=F, wit=rp['wit']))
                row.append(f'{cname}:SAT({dt:.0f}s wit {rp["wit"]})')""")
sub("""    for c, ms in dump.items(): json.dump(ms, open(f'uhb_{c}_""", """    for c, ms in dump.items(): json.dump(ms, open(f'kfl_{c}{"_" + os.environ["ONLY"] if os.environ.get("ONLY") else ""}_""")
sub("""from planted_lat import lattices""", """from planted_lat import lattices
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check31 import check31""")
sub('''r"""§34.3z³¹³ (worker)''', '''r"""brief run 31: kfl_probe.py = uhb_probe.py (dd30027) + the columns documented in make_kfl_probe.py; only the
new columns are accepted.  Original docstring follows.
§34.3z³¹³ (worker)''')
sub("""    for li_, L in enumerate(lattices(args)):
""", """    ONLY = os.environ.get('ONLY')                         # brief run 31: ONLY=lo-hi processes lattice indices lo..hi-1 (split corpora)
    for li_, L in enumerate(lattices(args)):
        if ONLY and not (int(ONLY.split('-')[0]) <= li_ < int(ONLY.split('-')[1])): continue
""")
open(DST, 'w').write(s); print('wrote', DST)
