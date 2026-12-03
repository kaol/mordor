r"""Brief run 27 (briefer): builds pin_probe.py from experiments/amalgamation/uc_probe.py @ 5494f31 by anchored patches.
Every anchor must match exactly once (asserted).  Run:  python3 make_pin_probe.py  (writes pin_probe.py next to this file).

NEW WORLD (the one-defect world, guard 'pin1'): W+ (guard X of uc_probe: every row of Z lands, Tb at every row of Z other
  than bot and the pair-joins, ColourGain at every non-PJ row of Z) + Tb AND ColourGain at every pair-join row of Z except
  at most one row m* (the pinned row; pin(m) variables, pairwise exclusive).  So the world is W0 + NoFix + W's extras with
  Tb/CG dropped at <= 1 height-2 row; it contains W0 + NoFix (+ unboundedness, + a PJ, both forced there by
  certAtom_of_boundedAtoms / certAtom_of_thin).  Guard 'pin0': no pin at all (= W0 + NoFix + extras; must be UNSAT).
NEW COLUMNS (per lattice: exists F; SAT = the column has a model):
  V2   W + some 2-cycle of colour rows at atoms (lambda(c) = d, lambda(d) = c)            [reference: W-models]
  PV2  one-defect world + some 2-cycle                                                    [hypothesis models of Pin2]
  P2   one-defect world + some 2-cycle (c, d) whose join c v d is NOT the pinned row      [SAT = Pin2 fails]
  MJ   W + some 2-cycle (c, d) with c v d a pair-join and D_p at c v d                   [mutant: TwoCycle-at-the-join,
       W form; nearest refuted relative (s311_twocycle_join_h8, cyc_probe world)]        [SAT = mutant fails]
  PV3  one-defect world + some 3-cycle c1 -> c2 -> c3 -> c1 of colour rows at atoms        [hypothesis models of P3]
  P3   PV3 + the pinned row is none of c1 v c2, c2 v c3, c3 v c1                         [SAT = CycJoin3 fails]
  M3   PV3 + the pinned row is not c1 v c2 (one named join; rotation makes it fail on any PV3 model) [mutant of P3]
  P0   W+ + Tb and CG at every pair-join (no pin)                                         [SAT = CertAtom fails: sanity]
  SB1  one-defect world + a sink S of K containing a bad pair (uc_probe guards G, I)       [hypothesis models of PinSink]
  PS1  SB1 + the pinned row is on no frontier (landings + interior corners) of a bad pair inside S  [SAT = PinSink fails]
  MUP  one-defect world + hint fails + the pinned row is off the frontier of a selected bad pair (uc_probe guard Y)
       [mutant: per-pair closure in the one-defect world; nearest refuted relative, bank s309_breakland_h6 is one-defect]
  P2F  one-defect world + a 2-cycle (c, d), selected, with the pinned row off its frontier [SAT = Pin2F fails]
  VH   W+ + hint fails                                       [hypothesis models of DD; = uc_probe PH]
  DD   VH + D_p at every bad-pair join in Z and at the landing of every PLS-configured colour   [SAT = DD fails]
  DDJ  VH + D_p at the bad-pair joins only (mutant: half family)   DDP  VH + D_p at the PLS landings only (mutant)
Every SAT model of a new column is replayed by pin_check.profile (definitional, independent of uc_probe.check) plus
uc_probe.check's W / W+ flags; a mismatch aborts."""
import os, re
SRC = '/home/user/mordor/experiments/amalgamation/uc_probe.py'
DST = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pin_probe.py')
s = open(SRC).read()

def sub(old, new):
    global s
    assert s.count(old) == 1, ('anchor count', s.count(old), old[:80])
    s = s.replace(old, new)

NEW = ('V2', 'PV2', 'P2', 'MJ', 'PV3', 'P3', 'M3', 'P0', 'SB1', 'PS1', 'MUP', 'P2F', 'VH', 'DD', 'DDJ', 'DDP')
sub("COLS_ALL = ('V0', 'M1', 'M2', 'UC', 'PS', 'JD', 'PH', 'PC', 'UH', 'UHH', 'UHL', 'UHB', 'UHO', 'UP', 'SB0', 'SC', 'SC1', 'FB0', 'FC', 'SA', 'UBS', 'UBN', 'UBSS', 'USL', 'SP', 'SP2', 'SP3', 'SP4', 'SP5')",
    "COLS_ALL = ('V0', 'M1', 'M2', 'UC', 'PS', 'JD', 'PH', 'PC', 'UH', 'UHH', 'UHL', 'UHB', 'UHO', 'UP', 'SB0', 'SC', 'SC1', 'FB0', 'FC', 'SA', 'UBS', 'UBN', 'UBSS', 'USL', 'SP', 'SP2', 'SP3', 'SP4', 'SP5') + " + repr(NEW))
sub("GUARDS = dict(SP5={'H', 'Ttt'},",
    "GUARDS = dict(V2={'cy2'}, PV2={'X', 'pin1', 'cy2'}, P2={'X', 'pin1', 'cy2', 'nj2'}, MJ={'cy2', 'dpj'}, "
    "PV3={'X', 'pin1', 'cy3'}, P3={'X', 'pin1', 'cy3', 'nj3all'}, M3={'X', 'pin1', 'cy3', 'nj3'}, P0={'X', 'pin1', 'pin0'}, SB1={'X', 'pin1', 'G', 'I'}, PS1={'X', 'pin1', 'G', 'I', 'psk'}, MUP={'X', 'pin1', 'H', 'Y', 'pup'}, P2F={'X', 'pin1', 'H', 'Y', 'cy2', 'cyl', 'pup'}, VH={'X', 'H'}, DD={'X', 'H', 'ddj', 'ddp'}, DDJ={'X', 'H', 'ddj'}, DDP={'X', 'H', 'ddp'}, SP5={'H', 'Ttt'},")
sub("g = {k: v('guard', k) for k in 'HLUCPJXQRSBOYGIKMNVWZAFEDT'}; g['Ttt'] = v('guard', 'Ttt')",
    "g = {k: v('guard', k) for k in 'HLUCPJXQRSBOYGIKMNVWZAFEDT'}; g['Ttt'] = v('guard', 'Ttt')\n"
    "    for k_ in ('pin1', 'pin0', 'cy2', 'nj2', 'dpj', 'cy3', 'nj3', 'nj3all', 'psk', 'pup', 'cyl', 'ddj', 'ddp'): g[k_] = v('guard', k_)")
sub("    if nge is not None: add([D(bot, nge, a) for a in atoms] if nge <= NJ else [-T])   # N >= nge: t_nge != bot",
    """    # ---- brief run 27: the one-defect world and the cycle columns
    pinv = {m: v('pin', m) for m in two}
    for a_, b_ in itertools.combinations(two, 2): add([-pinv[a_], -pinv[b_]])          # at most one pinned row
    for x in two:
        if x not in pj: continue
        for y in hi: add([-g['pin1'], -Z(x), -pj[x], pinv[x]] + notle(x, y, x))      # Tb at every unpinned pair-join
        add([-g['pin1'], -Z(x), -pj[x], pinv[x]] + [KK(x, d) for d in atoms if not le[d][x]])   # ColourGain there
        add([-g['pin0'], -pinv[x]])
    c2s = []
    for c, c2 in itertools.combinations(atoms, 2):
        w = v('cy2sel', c, c2); c2s.append(w)
        add([-w, col[c]]); add([-w, col[c2]]); add([-w, lam(c, c2)]); add([-w, lam(c2, c)])
        J = L.join[c][c2]
        if h[J] == 2:
            add([-g['nj2'], -w, -pinv[J]])
            add([-g['dpj'], -w, pj[J]]); dp(J, [-g['dpj'], -w, -pj[J]])
        else: add([-g['dpj'], -w])
        add([-g['cyl'], -w, v('sel', c, c2)])                                    # the 2-cycle is a selected bad pair (UP frontier)
    add([-g['cy2']] + c2s)
    for z in two:
        add([-g['psk'], -v('frS', z), -pinv[z]])          # PinSink: the pin avoids the frontiers of the bad pairs inside S
        add([-g['pup'], -v('upd', z), -pinv[z]])          # per-pair: the pin avoids the frontier of the selected pair(s)
    # DD (defect dichotomy, W+ form): D_p at every bad-pair join in Z (ddj) and at the landing of every colour in PLS
    # configuration (ddp): c0 <= lambda(c0) = m in Z and c0 <= lambda(t) for every high-column phi-atom t <= m, t != c0.
    for c, c2 in itertools.combinations(atoms, 2):
        J = L.join[c][c2]
        if h[J] == 2: dp(J, [-g['ddj'], -bad[c, c2], -Z(J)])
    for c0 in atoms:
        for m in two:
            if not le[c0][m]: continue
            pv = v('plsv', c0, m); auxs = []
            for X in hi:
                for t in atoms:
                    if t != c0 and le[t][m]:
                        ax = v('plsx', c0, m, X, t); auxs.append(ax)
                        add([-ax, eqv(bot, X, t)]); add([-ax, -LD(t, c0)])
            add([pv, -col[c0], -lam(c0, m), -Z(m)] + auxs)          # PLS configuration -> pv (forced)
            dp(m, [-g['ddp'], -pv])
    c3s = []
    for c1, c2, c3 in itertools.permutations(atoms, 3):
        w = v('cy3sel', c1, c2, c3); c3s.append(w)
        for x_ in (c1, c2, c3): add([-w, col[x_]])
        add([-w, lam(c1, c2)]); add([-w, lam(c2, c3)]); add([-w, lam(c3, c1)])
        J12 = L.join[c1][c2]
        if h[J12] == 2: add([-g['nj3'], -w, -pinv[J12]])
        for a_, b_ in ((c1, c2), (c2, c3), (c3, c1)):
            Jx = L.join[a_][b_]
            if h[Jx] == 2: add([-g['nj3all'], -w, -pinv[Jx]])
    add([-g['cy3']] + c3s)
    if nge is not None: add([D(bot, nge, a) for a in atoms] if nge <= NJ else [-T])   # N >= nge: t_nge != bot""")
sub("                assert colv[c] and (nge is None or info['N'] >= nge), ('SAT/replay mismatch', c, colv, info)",
    "                ok = pin_replay(L, F, c, info) if c in NEWCOLS else colv[c]\n"
    "                assert ok and (nge is None or info['N'] >= nge), ('SAT/replay mismatch', c, colv, info)")
sub("        json.dump(ms, open(f'uc_{c}_", "        json.dump(ms, open(f'pin_{c}_")
sub("    print(f'uc_probe {COLS} corpus", "    print(f'pin_probe (uc_probe + brief run 27 columns) {COLS} corpus")
sub("def main():", '''NEWCOLS = ''' + repr(NEW) + '''
def pin_replay(L, F, c, info):
    """Definitional replay of the brief-run-27 columns (pin_check.profile + uc_probe.check's W / W+ flags)."""
    import itertools as it_
    from pin_check import profile
    st = info.get('st') or {}
    W, Wp = st.get('W', False), st.get('Wp', False)
    p = profile(L.S, F, L); le, h = L.le, L.rank
    if p.get('lam') is None: return False
    lam = p['lam']; cols = p['cols']
    D = sorted({x for x in p['PJ'] if x in p['TbDef'] or x in p['CGDef']})        # defective pair-join rows
    one = Wp and p['base'] and p['nofix'] and len(D) <= 1
    cyc2 = [(a, b) for a, b in it_.combinations(cols, 2) if lam[a] == b and lam[b] == a]
    cyc3 = [(a, b, d) for a, b, d in it_.permutations(cols, 3) if lam[a] == b and lam[b] == d and lam[d] == a]
    J = lambda a, b: L.join[a][b]
    dp = lambda m: p['lamZ'].get(m) is not None and not le[p['lamZ'][m]][m]
    if c == 'V2': return W and bool(cyc2)
    if c == 'PV2': return one and bool(cyc2)
    if c == 'P2': return one and any(J(a, b) not in D for a, b in cyc2)
    if c == 'MJ': return W and any(J(a, b) in p['PJ'] and dp(J(a, b)) for a, b in cyc2)
    if c == 'PV3': return one and bool(cyc3)
    if c == 'P3': return one and any(all(J(x, y) not in D for x, y in ((a, b), (b, d), (d, a))) for a, b, d in cyc3)
    if c == 'M3': return one and any(J(a, b) not in D for a, b, d in cyc3)
    if c == 'P0': return Wp and p['base'] and p['nofix'] and not D
    from pin_check import frontier
    fr = {P: frontier(L, F, P[0], P[1], lam) for P in p['bad']}
    if c == 'SB1': return one and any(any(a in S and b in S for a, b in p['bad']) for S in map(set, p['sinks']))
    if c == 'PS1': return one and any(any(a in S and b in S for a, b in p['bad']) and not any(set(D) & fr[P] for P in p['bad'] if P[0] in S and P[1] in S) for S in map(set, p['sinks']))
    if c == 'MUP': return one and any(not (set(D) & fr[P]) for P in p['bad'])
    if c == 'P2F': return one and any(not (set(D) & fr[(a, b)]) for a, b in cyc2 if (a, b) in fr)
    Zs = {x for x in range(L.n) if F[L.bot][x] == L.bot}; hi = [y for y in range(L.n) if h[y] > 2]
    def lamx(x): return p['lamZ'].get(x)
    def Cp(m): return {F[L.bot][X] for X in hi if h[F[L.bot][X]] == 1 and le[F[L.bot][X]][m]}
    PLSL = {lam[c0] for c0 in cols if lam[c0] in Zs and h[lam[c0]] == 2 and le[c0][lam[c0]] and all(lamx(t) is not None and le[c0][lamx(t)] for t in Cp(lam[c0]) if t != c0)}
    BJ = {L.join[a][b2] for a, b2 in p['bad'] if h[L.join[a][b2]] == 2 and L.join[a][b2] in Zs}
    fam = {'DD': PLSL | BJ, 'DDJ': BJ, 'DDP': PLSL, 'VH': set()}[c]
    return Wp and bool(p['bad']) and all(dp(m) for m in fam)
    return False

def main():''')
s = s.replace('r"""§34.3z³⁰⁹ (worker)', 'r"""pin_probe.py = uc_probe.py @ 5494f31 + brief run 27 columns (see make_pin_probe.py).  Original docstring follows.\n§34.3z³⁰⁹ (worker)', 1)
# the copied tester lives outside the repo: point its imports at the repo and at this directory
sub("HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'separation'))",
    "HERE = '/home/user/mordor/experiments/amalgamation'; sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'separation')); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))")
open(DST, 'w').write(s)
print('wrote', DST)
