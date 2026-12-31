"""Independent brute-force check (lib420 only; no SAT code) of the brief420 refutations.
Reads a model JSON (sets, F, k, S, sigma) and recomputes from the statement: monotone F, HU_1, lines, rows, that sigma
is ONE simple directed cycle of real edges covering S, edge atoms, s_C, J_C, R_1, R_2, a(.), and prints
  AJS  (s_C in R_2)                      CGS  (some y in R_2 with J_C <= a(y))
  AJ1  (s_C in R_1)                      CGS1 (some y in R_1 with J_C <= a(y))
  CAG  (J_C <= a(s_C))                   plus every simple cycle of S (whether S has another cycle)."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief420/probes')
from lib420 import M
for p in sys.argv[1:]:
    d = json.load(open(p)); L = M(d); le = L.le
    sig = {int(a): b for a, b in d['sigma'].items()}
    C = [min(sig)]
    while sig[C[-1]] != C[0]: C.append(sig[C[-1]])
    assert sorted(C) == sorted(d['S']) == sorted(sig), 'sigma is not one cycle on S'
    assert all(sig[c] in L.edges_from(c) for c in C), 'non-edge in sigma'
    assert all(L.h[c] == 2 for c in C)
    R = L.stages(2); A = [L.a(y) for y in range(L.n)]
    ms = [L.meet(c, sig[c]) for c in C]
    s = L.bot
    for x in ms: s = L.join(s, x)
    J = L.bot
    for c in C: J = L.join(J, L.lam(c))
    out = {'HU1': L.HU(1), 'cycle set': L.is_cycle_set(), 'cycle': C, 'atoms': ms, 'atoms h1': all(L.h[x] == 1 for x in ms),
           's_C': s, 'h(s_C)': L.h[s], 'J_C': J, 'h(J_C)': L.h[J],
           'AJS s_C in R2': s in R[2], 'AJ1 s_C in R1': s in R[1], 'CAG J_C<=a(s_C)': le[J][A[s]],
           'CGS witnesses in R2': [y for y in R[2] if le[J][A[y]]][:8], 'CGS1 witnesses in R1': [y for y in R[1] if le[J][A[y]]],
           'top in R2': L.top in R[2], 'a(bot)': A[L.bot]}
    print(p.split('/')[-1]); [print('   ', k, '=', v) for k, v in out.items()]
