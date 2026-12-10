# brief run 36: split driver for slow corpora (H12/H13).  One lattice per invocation (`only K`).
# Encodes evf36's columns EVv, EVT, EVF2 once, then
#   EVv  (SAT = W0 + some envN violator at a candidate cut under >= 2 lines of Z: hypothesis models)
#   EVT  (SAT = some F^T violator under >= 2 lines NOT mu-fixed: calibrated mutant)
#   EVF2 per cut w (assumption evf2w(w)): SAT = some envN violator at w under >= 2 lines, residual, NOT mu-fixed
#        (EVF fails at w).  Lattice EVF2 UNSAT iff every cut UNSAT.
# each solve time-limited (Timer + interrupt); every SAT model is replayed by evf36.check (definitions) and dumped.
#   KS_SOLVER=g4 python3 evfsplit.py CORPUS... only K cutlim S collim S budget S  [noCG noPJ noUnb]
import sys, os, time, json, threading
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import evf36 as K
from planted_lat import lattices
from bank import width
a = sys.argv[1:]
def opt(name, conv=float):
    global a
    i = a.index(name); val = conv(a[i + 1]); a = a[:i] + a[i + 2:]; return val
only = opt('only', int); cutlim = opt('cutlim'); collim = opt('collim'); budget = opt('budget')
CUTS = opt('cuts', lambda s_: [int(t) for t in s_.split(',')]) if 'cuts' in a else None   # optional: only these w (re-runs)
DROPS = ('noCG', 'noPJ', 'noUnb'); drop = frozenset(x for x in a if x in DROPS); a = [x for x in a if x not in DROPS]
print(f'evfsplit {a} lattice #{only} drop {sorted(drop)} cutlim {cutlim}s collim {collim}s budget {budget}s | EVv SAT = W0 + envN violator under >= 2 lines (hypothesis); EVT SAT = F^T violator under >= 2 lines not mu-fixed (mutant); EVF2(w) SAT = envN violator at w, >= 2 lines, residual, not mu-fixed (EnvViolFix fails)', flush=True)
T0 = time.time()
for li, L in enumerate(lattices(a)):
    if li != only: continue
    need = {'w0', 'evv', 'evt', 'evf2'}
    S, g, readF = K.encode(L, need, None, drop)
    V = dict(zip(readF.__code__.co_freevars, [c.cell_contents for c in readF.__closure__]))['V']
    print(f'  #{li} n={L.n} H={L.rank[L.top]} width={width(L)} enc {time.time() - T0:.0f}s', flush=True)
    def solve(assume, lim):
        tm = threading.Timer(lim, S.interrupt); tm.start(); t1 = time.time()
        r = S.solve_limited(assumptions=assume, expect_interrupt=True)
        tm.cancel(); S.clear_interrupt(); return r, time.time() - t1
    dumps = []
    for col, gk in (('EVv', 'evv'), ('EVT', 'evt')):
        r, dt = solve([g['w0'], g[gk]], collim)
        if r:
            F = readF(S.get_model()); colv, info = K.check(L, F, drop); assert colv[col], ('replay mismatch', col)
            dumps.append(dict(sets=L.S, F=F, lattice=li, col=col))
        print(f'    {col}: {"SAT" if r else ("unsat" if r is False else "TIMEOUT")} ({dt:.0f}s)', flush=True)
    hiW = [w for w in range(L.n) if L.rank[w] > 2 and w != L.top]
    if CUTS is not None: assert set(CUTS) <= set(hiW), 'cuts must be high non-top elements'; hiW = list(CUTS)
    res = {'UNSAT': [], 'SAT': [], 'TO': [], 'notReached': []}
    for w in sorted(hiW, key=lambda w_: L.rank[w_]):
        if time.time() - T0 > budget: res['notReached'].append(w); continue
        r, dt = solve([g['w0'], V[('evf2w', w)]], min(cutlim, max(1.0, budget - (time.time() - T0))))
        if r is None: res['TO'].append(w)
        elif r:
            F = readF(S.get_model()); colv, info = K.check(L, F, drop); assert colv['EVF2'], 'replay mismatch EVF2'
            res['SAT'].append(w); dumps.append(dict(sets=L.S, F=F, lattice=li, col='EVF2', w=w))
        else: res['UNSAT'].append(w)
    S.delete()
    verdict = 'UNSAT' if not res['SAT'] and not res['TO'] and not res['notReached'] else ('SAT' if res['SAT'] else 'PARTIAL')
    print(f'    EVF2 per cut: {len(hiW)} cuts, UNSAT {len(res["UNSAT"])}, SAT {res["SAT"]}, timed out {res["TO"]}, not reached {res["notReached"]} -> {verdict} ({time.time() - T0:.0f}s)', flush=True)
    if dumps: json.dump(dumps, open(f'evfsplit_SAT_{li}.json', 'w'))
