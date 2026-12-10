# §341: LC split by cut. For each lattice in the corpus and each high w != top, solve LC with the cut selector lcw(w)
# assumed. SAT = W0 + NSL model in which w is a landing-closed candidate cut and not an envN atom cut (EnvLand pruning).
# Prints per lattice: UNSAT cuts, SAT cuts (replayed by check()), timed-out cuts. Lattice UNSAT iff every cut UNSAT.
import sys, time, json, threading
sys.path.insert(0, '..'); import ks_probe as K
from planted_lat import lattices
args = sys.argv[1:]; lim = float(args[args.index('lim') + 1]); args = args[:args.index('lim')]
part = None
if 'part' in args: i = args.index('part'); part = (int(args[i + 1]), int(args[i + 2])); args = args[:i] + args[i + 3:]
drop = frozenset(['noCG', 'noNF', 'noPJ', 'noUnb'])
print('lcsplit', args, part, 'per-cut limit', lim, 's | SAT = w is a landing-closed candidate cut, not an envN atom cut', flush=True)
for li, L in enumerate(lattices(args)):
    if part and li % part[1] != part[0]: continue
    if L.rank[L.top] < 3: continue
    S, g, readF = K.encode(L, set(K.GUARDS['LC']), None, drop)
    V = dict(zip(readF.__code__.co_freevars, [c.cell_contents for c in readF.__closure__]))['V']
    hiW = [w for w in range(L.n) if L.rank[w] > 2 and w != L.top]
    res = {'UNSAT': [], 'SAT': [], 'TO': []}; t0 = time.time()
    for w in hiW:
        a = V[('lcw', 'lc', w)]
        tm = threading.Timer(lim, S.interrupt); tm.start()
        r = S.solve_limited(assumptions=[g[k] for k in K.GUARDS['LC']] + [a], expect_interrupt=True)
        tm.cancel(); S.clear_interrupt()
        if r is None: res['TO'].append(w)
        elif r:
            F = readF(S.get_model()); colv, info = K.check(L, F, drop); assert colv['LC'], 'replay mismatch'
            res['SAT'].append(w); json.dump(dict(sets=L.S, F=F, lattice=li, w=w), open(f'lcsplit_SAT_{li}_{w}.json', 'w'))
        else: res['UNSAT'].append(w)
    S.delete()
    print(f'  #{li} n={L.n} H={L.height} cuts {len(hiW)} UNSAT {len(res["UNSAT"])} SAT {res["SAT"]} TO {res["TO"]} ({time.time() - t0:.0f}s)', flush=True)
